import fs from 'node:fs'
import path from 'node:path'
import { fileURLToPath } from 'node:url'

const __dirname = path.dirname(fileURLToPath(import.meta.url))
const WEB_ROOT = path.resolve(__dirname, '..')
const DIST_DIR = path.join(WEB_ROOT, 'dist')
const DATA_PATH = path.join(WEB_ROOT, 'public', 'data', 'blueprint.json')
const SITE_ORIGIN = 'https://geo.omath.fun'
const SITE_NAME = 'OMathGeo Blueprint'
const OG_IMAGE = `${SITE_ORIGIN}/og-cover.png`

function escHtml(str = '') {
  return String(str)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;')
    .replace(/'/g, '&#39;')
}

function escXml(str = '') {
  return escHtml(str)
}

function truncateDesc(str = '', maxLen = 158) {
  const clean = String(str).replace(/\s+/g, ' ').trim()
  if (clean.length <= maxLen) return clean
  return `${clean.slice(0, maxLen - 1).trimEnd()}…`
}

function safeJsonLd(obj) {
  return JSON.stringify(obj).replace(/</g, '\\u003c')
}

function renderHtml(template, { title, description, canonicalPath, ogType = 'website', jsonLd, bodyHtml }) {
  const canonicalUrl = `${SITE_ORIGIN}${canonicalPath}`
  let html = template

  html = html.replace(/<title>[\s\S]*?<\/title>/, `<title>${escHtml(title)}</title>`)
  html = html.replace(
    /<meta\s+name="description"[\s\S]*?\/>/,
    `<meta name="description" content="${escHtml(description)}" />`,
  )
  html = html.replace(
    /<link\s+rel="canonical"[\s\S]*?\/>/,
    `<link rel="canonical" href="${escHtml(canonicalUrl)}" />`,
  )
  html = html.replace(
    /<meta\s+property="og:type"[\s\S]*?\/>/,
    `<meta property="og:type" content="${escHtml(ogType)}" />`,
  )
  html = html.replace(
    /<meta\s+property="og:title"[\s\S]*?\/>/,
    `<meta property="og:title" content="${escHtml(title)}" />`,
  )
  html = html.replace(
    /<meta\s+property="og:description"[\s\S]*?\/>/,
    `<meta property="og:description" content="${escHtml(description)}" />`,
  )
  html = html.replace(
    /<meta\s+property="og:url"[\s\S]*?\/>/,
    `<meta property="og:url" content="${escHtml(canonicalUrl)}" />`,
  )
  html = html.replace(
    /<meta\s+name="twitter:title"[\s\S]*?\/>/,
    `<meta name="twitter:title" content="${escHtml(title)}" />`,
  )
  html = html.replace(
    /<meta\s+name="twitter:description"[\s\S]*?\/>/,
    `<meta name="twitter:description" content="${escHtml(description)}" />`,
  )
  html = html.replace(
    /<script\s+type="application\/ld\+json"\s+id="omathgeo-jsonld">[\s\S]*?<\/script>/,
    `<script type="application/ld+json" id="omathgeo-jsonld">${safeJsonLd(jsonLd)}</script>`,
  )

  if (bodyHtml) {
    html = html.replace(
      '<div id="root"></div>',
      `<div id="root"><div class="seo-prerender" style="max-width:960px;margin:0 auto;padding:24px;font-family:system-ui,sans-serif;line-height:1.6">${bodyHtml}</div></div>`,
    )
  }

  return html
}

function main() {
  const indexPath = path.join(DIST_DIR, 'index.html')
  if (!fs.existsSync(indexPath)) {
    console.error('[generate_seo] dist/index.html not found; run vite build first.')
    process.exit(1)
  }

  const template = fs.readFileSync(indexPath, 'utf8')
  const today = new Date().toISOString().slice(0, 10)

  let data = null
  if (fs.existsSync(DATA_PATH)) {
    data = JSON.parse(fs.readFileSync(DATA_PATH, 'utf8'))
  } else {
    console.warn('[generate_seo] public/data/blueprint.json not found; generating base SEO files only.')
  }

  const summary = data?.summary ?? {}
  const nodes = data?.nodes ?? []
  const nodeById = new Map(nodes.map((n) => [n.id, n]))
  const repoUrl = data?.repoUrl || 'https://github.com/mathedu4all/omath-geo'
  const verifiedCount = summary.mathlib_exported_nodes ?? summary.verified_nodes ?? 183
  const graphNodes = summary.graph_nodes ?? nodes.length
  const graphEdges = summary.graph_edges ?? 0

  // 1. robots.txt
  const robotsTxt = [
    'User-agent: *',
    'Allow: /',
    'Disallow: /api/',
    'Disallow: /mcp',
    'Disallow: /metrics',
    '',
    `Sitemap: ${SITE_ORIGIN}/sitemap.xml`,
    '',
  ].join('\n')
  fs.writeFileSync(path.join(DIST_DIR, 'robots.txt'), robotsTxt, 'utf8')

  // 2. Top-level pages pre-rendered HTML
  const homeTitle = 'OMathGeo Blueprint — Step-Level Geometry Proof Diagnostics · Endorsed by Lean 4'
  const homeDesc = `OMathGeo is a step-level Euclidean geometry proof diagnostics engine backed by a Lean 4-endorsed theorem library (${verifiedCount} zero-sorry, zero-custom-axiom Mathlib4 theorems), offering /api/diagnose, /api/verify, zero-clone remote MCP, and bilingual two-column proofs.`
  const featuredNodes = nodes
    .filter((n) => n.verificationTier === 'mathlib_proved')
    .sort((a, b) => (b.unlocksCount ?? 0) - (a.unlocksCount ?? 0))
    .slice(0, 24)

  const homeHtml = renderHtml(template, {
    title: homeTitle,
    description: homeDesc,
    canonicalPath: '/',
    ogType: 'website',
    jsonLd: {
      '@context': 'https://schema.org',
      '@graph': [
        {
          '@type': 'WebSite',
          name: SITE_NAME,
          url: `${SITE_ORIGIN}/`,
          description: homeDesc,
          inLanguage: ['en', 'zh-CN'],
        },
        {
          '@type': 'SoftwareSourceCode',
          name: 'OMathGeo',
          description: homeDesc,
          url: `${SITE_ORIGIN}/`,
          codeRepository: repoUrl,
          programmingLanguage: ['Lean 4', 'Python', 'TypeScript'],
          license: 'https://opensource.org/licenses/Apache-2.0',
        },
      ],
    },
    bodyHtml: `
      <header>
        <h1>OMathGeo Blueprint — Step-Level Geometry Proof Diagnostics · Endorsed by Lean 4</h1>
        <p>${escHtml(homeDesc)}</p>
        <nav>
          <a href="/playground">Diagnostics Playground, API &amp; Remote MCP</a> ·
          <a href="/tracks">Open Formalization Tracks</a> ·
          <a href="/graph">Dependency Graph (${graphNodes} nodes / ${graphEdges} edges)</a> ·
          <a href="${escHtml(repoUrl)}">GitHub Repository</a>
        </nav>
      </header>
      <main>
        <h2>Featured Zero-Axiom Mathlib4 &amp; Lean 4 Theorems</h2>
        <ul>
          ${featuredNodes
            .map(
              (n) =>
                `<li><a href="/t/${encodeURIComponent(n.id)}">${escHtml(n.en?.name || n.id)} / ${escHtml(n.zh?.name || n.id)}</a> — <code>${escHtml(n.id)}</code></li>`,
            )
            .join('\n          ')}
        </ul>
      </main>`,
  })
  fs.writeFileSync(indexPath, homeHtml, 'utf8')

  const staticPages = [
    {
      file: 'graph.html',
      canonicalPath: '/graph',
      title: 'Euclidean Geometry Dependency Graph (DAG) — OMathGeo Blueprint',
      description: `Interactive concentric dependency DAG of ${graphNodes} Euclidean geometry axioms, definitions, and theorems (${verifiedCount} verified in Lean 4 & Mathlib4).`,
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'CollectionPage',
        name: 'OMathGeo Euclidean Geometry Dependency Graph',
        url: `${SITE_ORIGIN}/graph`,
        description: `Concentric dependency graph of ${graphNodes} axioms, definitions, and theorems in Lean 4 and Mathlib4.`,
      },
      bodyHtml: `
        <h1>Euclidean Geometry Dependency Graph (DAG)</h1>
        <p>Explore ${graphNodes} axioms, definitions, and theorems (${graphEdges} dependency edges; ${verifiedCount} verified in Lean 4 &amp; Mathlib4).</p>
        <p><a href="/">Overview</a> · <a href="/tracks">Open Tracks</a> · <a href="/playground">Playground</a></p>
        <ul>
          ${nodes
            .map(
              (n) =>
                `<li><a href="/t/${encodeURIComponent(n.id)}">${escHtml(n.en?.name || n.id)} (${escHtml(n.zh?.name || n.id)})</a></li>`,
            )
            .join('\n          ')}
        </ul>`,
    },
    {
      file: 'tracks.html',
      canonicalPath: '/tracks',
      title: 'Open Formalization Tracks & Proof Optimization — OMathGeo Blueprint',
      description:
        'Claim open Euclidean geometry theorems with zero Lean barrier: Track 0 beginner starters, Track 1 classical theorems, and Proof Golf canonical proof optimization.',
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'CollectionPage',
        name: 'OMathGeo Open Formalization Tracks',
        url: `${SITE_ORIGIN}/tracks`,
        description: 'Open Euclidean geometry formalization tasks and proof optimization leaderboard.',
      },
      bodyHtml: `
        <h1>Open Formalization Tracks &amp; Proof Optimization</h1>
        <p>Contribute machine-verified Euclidean geometry theorems in Lean 4 &amp; Mathlib4 using .thm synthetic DSL and AI agents (zero Lean barrier, Apache-2.0 output, free contributor API keys).</p>
        <p><a href="/">Overview</a> · <a href="/graph">Dependency Graph</a> · <a href="/playground">Playground</a></p>`,
    },
    {
      file: 'playground.html',
      canonicalPath: '/playground',
      title: 'Online Proof Diagnostics, Lean 4 Playground & Remote MCP — OMathGeo',
      description:
        'Diagnose geometry proofs step-by-step via /api/diagnose, elaborate .thm proofs to zero-SMT Lean 4 via /api/verify, or connect zero-clone remote MCP and omathgeo-proof-check Skill.',
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'WebApplication',
        name: 'OMathGeo Proof Diagnostics & Lean 4 Playground',
        url: `${SITE_ORIGIN}/playground`,
        applicationCategory: 'EducationalApplication',
        operatingSystem: 'Web',
        featureList: [
          'DAG-free step-level proof diagnostics (/api/diagnose)',
          'Deterministic zero-SMT Lean 4 elaboration (/api/verify)',
          'Zero-clone remote HTTP MCP server (https://geo.omath.fun/mcp)',
          'Agent Skill (npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check)',
        ],
        description: 'Online step-level Euclidean geometry proof diagnostics and deterministic .thm to Lean 4 playground.',
      },
      bodyHtml: `
        <h1>Online Proof Diagnostics, Lean 4 Playground &amp; Remote MCP</h1>
        <p>Run DAG-free proof diagnostics (/api/diagnose), compile .thm proofs to zero-SMT Lean 4 (/api/verify), or connect your AI agent directly to https://geo.omath.fun/mcp with the omathgeo-proof-check skill.</p>
        <p><a href="/">Overview</a> · <a href="/graph">Dependency Graph</a> · <a href="/tracks">Open Tracks</a></p>`,
    },
  ]

  for (const page of staticPages) {
    const outHtml = renderHtml(template, page)
    fs.writeFileSync(path.join(DIST_DIR, page.file), outHtml, 'utf8')
  }

  // 3. Pre-render every /t/<id>.html page
  const theoremDir = path.join(DIST_DIR, 't')
  fs.mkdirSync(theoremDir, { recursive: true })

  for (const node of nodes) {
    const enName = node.en?.name || node.id
    const zhName = node.zh?.name || node.id
    const enStmt = (node.en?.statement || '').replace(/\s+/g, ' ').trim()
    const zhStmt = (node.zh?.statement || '').replace(/\s+/g, ' ').trim()
    const kindLabel = node.kind === 'axiom' ? 'Axiom' : node.kind === 'definition' ? 'Definition' : 'Theorem'
    const tierNote =
      node.verificationTier === 'mathlib_proved'
        ? 'Verified in Lean 4 kernel and exported to zero-custom-axiom Mathlib4.'
        : node.verificationTier === 'mathlib_backed'
          ? 'Proved in Mathlib4 Euclidean plane model with zero custom axioms.'
          : 'Open Euclidean geometry formalization entry in OMathGeo Blueprint.'

    const title = `${enName} (${zhName}) — ${kindLabel} | OMathGeo Lean 4`
    const description = truncateDesc(
      `${enName} (${node.id}): ${enStmt ? `${enStmt}. ` : ''}${tierNote} Two-column proof & Lean 4 / Mathlib4 code.`,
      158,
    )
    const canonicalPath = `/t/${encodeURIComponent(node.id)}`
    const fullUrl = `${SITE_ORIGIN}${canonicalPath}`

    const depLinks = (node.deps || [])
      .slice(0, 30)
      .map((depId) => {
        const dn = nodeById.get(depId)
        return `<li><a href="/t/${encodeURIComponent(depId)}">${escHtml(dn?.en?.name || depId)} (${escHtml(dn?.zh?.name || depId)})</a></li>`
      })
      .join('\n')

    const usedByLinks = (node.usedBy || [])
      .slice(0, 30)
      .map((uId) => {
        const un = nodeById.get(uId)
        return `<li><a href="/t/${encodeURIComponent(uId)}">${escHtml(un?.en?.name || uId)} (${escHtml(un?.zh?.name || uId)})</a></li>`
      })
      .join('\n')

    const jsonLd = {
      '@context': 'https://schema.org',
      '@graph': [
        {
          '@type': 'LearningResource',
          name: enName,
          alternateName: [zhName, node.id],
          description,
          url: fullUrl,
          inLanguage: ['en', 'zh-CN'],
          educationalLevel: 'Secondary school & Undergraduate Mathematics',
          learningResourceType: `Formalized Geometry ${node.kind}`,
          keywords: ['Euclidean Geometry', 'Lean 4', 'Mathlib4', ...(node.topics || [])].join(', '),
          isPartOf: {
            '@type': 'WebSite',
            name: SITE_NAME,
            url: `${SITE_ORIGIN}/`,
          },
        },
        {
          '@type': 'BreadcrumbList',
          itemListElement: [
            { '@type': 'ListItem', position: 1, name: SITE_NAME, item: `${SITE_ORIGIN}/` },
            { '@type': 'ListItem', position: 2, name: 'Dependency Graph', item: `${SITE_ORIGIN}/graph` },
            { '@type': 'ListItem', position: 3, name: enName, item: fullUrl },
          ],
        },
      ],
    }

    const bodyHtml = `
      <nav><a href="/">OMathGeo Blueprint</a> / <a href="/graph">Dependency Graph</a></nav>
      <article>
        <h1>${escHtml(enName)} · ${escHtml(zhName)}</h1>
        <p><code>${escHtml(node.id)}</code> · ${escHtml(kindLabel)} · ${escHtml(tierNote)}</p>
        ${enStmt ? `<pre>${escHtml(node.en.statement)}</pre>` : ''}
        ${zhStmt && zhStmt !== enStmt ? `<pre>${escHtml(node.zh.statement)}</pre>` : ''}
        ${depLinks ? `<section><h2>Upstream Dependencies (${node.deps.length})</h2><ul>${depLinks}</ul></section>` : ''}
        ${usedByLinks ? `<section><h2>Used By (${node.usedBy.length})</h2><ul>${usedByLinks}</ul></section>` : ''}
      </article>`

    const html = renderHtml(template, {
      title,
      description,
      canonicalPath,
      ogType: 'article',
      jsonLd,
      bodyHtml,
    })

    fs.writeFileSync(path.join(theoremDir, `${node.id}.html`), html, 'utf8')
  }

  // 4. sitemap.xml
  const urlEntries = [
    { loc: `${SITE_ORIGIN}/`, changefreq: 'weekly', priority: '1.0' },
    { loc: `${SITE_ORIGIN}/graph`, changefreq: 'weekly', priority: '0.9' },
    { loc: `${SITE_ORIGIN}/tracks`, changefreq: 'weekly', priority: '0.9' },
    { loc: `${SITE_ORIGIN}/playground`, changefreq: 'monthly', priority: '0.8' },
    ...nodes.map((n) => ({
      loc: `${SITE_ORIGIN}/t/${encodeURIComponent(n.id)}`,
      changefreq: 'monthly',
      priority: n.verificationTier === 'mathlib_proved' ? '0.8' : n.kind === 'theorem' ? '0.7' : '0.6',
    })),
  ]

  const sitemapXml = [
    '<?xml version="1.0" encoding="UTF-8"?>',
    '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">',
    ...urlEntries.map(
      (u) =>
        `  <url>\n    <loc>${escXml(u.loc)}</loc>\n    <lastmod>${today}</lastmod>\n    <changefreq>${u.changefreq}</changefreq>\n    <priority>${u.priority}</priority>\n  </url>`,
    ),
    '</urlset>',
    '',
  ].join('\n')
  fs.writeFileSync(path.join(DIST_DIR, 'sitemap.xml'), sitemapXml, 'utf8')

  // 5. llms.txt (GEO — AI crawler / LLM discovery file)
  const llmsTxt = [
    '# OMathGeo Blueprint',
    '',
    '> Step-level Euclidean geometry proof diagnostics engine backed by a consistent, zero-custom-axiom Lean 4 & Mathlib4 theorem library—no SMT gap-filling. Supports DAG-free proof diagnostics (/api/diagnose), deterministic Lean 4 elaboration (/api/verify), zero-clone remote HTTP MCP, and an Agent Skill.',
    '',
    '## Key Facts',
    `- Canonical site: ${SITE_ORIGIN}/`,
    `- GitHub repository: ${repoUrl}`,
    `- Graph scale: ${graphNodes} nodes (${graphEdges} dependency edges)`,
    `- Native Mathlib4 zero-custom-axiom theorems: ${verifiedCount} (zero sorry, zero SMT, zero search tactics)`,
    `- Core textbook closure (Larson Ch 1-11): ${summary.core_textbook_verified ?? 137}/${summary.core_textbook_total ?? 143} verified`,
    `- OG Cover: ${OG_IMAGE}`,
    '',
    '## AI Agent Integration (Zero-Clone MCP + Skill)',
    `- Remote HTTP MCP endpoint: ${SITE_ORIGIN}/mcp (tools: lookup_geometry, search_rules, lookup_rules, check_dsl_syntax, diagnose_proof, verify_theorem)`,
    `- Agent Skill install: \`npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check\``,
    `- Skill definition: ${repoUrl}/blob/main/skills/omathgeo-proof-check/SKILL.md`,
    `- Hosted APIs (in-memory only, never stored or used for training): POST ${SITE_ORIGIN}/api/diagnose (DAG-free grading/diagnostics) and POST ${SITE_ORIGIN}/api/verify (strict theorem-library Lean 4 elaboration)`,
    '',
    '## Main Pages',
    `- [Overview](${SITE_ORIGIN}/): Project overview, live stats, and role-based quickstart`,
    `- [Playground & MCP](${SITE_ORIGIN}/playground): Run /api/diagnose & /api/verify live, copy 1-click Agent prompt and MCP config`,
    `- [Open Tracks](${SITE_ORIGIN}/tracks): Track 0 starter theorems (6 trapezoids), Track 1 classical theorems, Proof Golf optimization`,
    `- [Dependency Graph](${SITE_ORIGIN}/graph): Interactive concentric DAG and causal light cones`,
    '',
    '## Featured Verified Theorems',
    ...featuredNodes.slice(0, 20).map(
      (n) => `- [${n.en?.name || n.id} (${n.zh?.name || n.id})](${SITE_ORIGIN}/t/${encodeURIComponent(n.id)}): ${(n.en?.statement || '').replace(/\s+/g, ' ').trim()}`,
    ),
    '',
  ].join('\n')
  fs.writeFileSync(path.join(DIST_DIR, 'llms.txt'), llmsTxt, 'utf8')

  console.log(
    `[generate_seo] Generated robots.txt, sitemap.xml (${urlEntries.length} URLs), llms.txt, 4 core pages, and ${nodes.length} theorem HTML shells.`,
  )
}

main()
