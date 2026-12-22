import { useEffect } from 'react'
import type { BlueprintData, BlueprintNode, Locale } from './types'

export const SITE_ORIGIN = 'https://geo.omath.fun'
export const SITE_NAME = 'OMathGeo Blueprint'
export const OG_IMAGE_URL = `${SITE_ORIGIN}/og-cover.png`

export interface SeoConfig {
  title: string
  description: string
  path: string
  locale: Locale
  ogType?: 'website' | 'article'
  noindex?: boolean
  jsonLd?: Record<string, unknown> | Array<Record<string, unknown>>
}

function truncateDesc(str: string, maxLen = 158): string {
  const clean = str.replace(/\s+/g, ' ').trim()
  if (clean.length <= maxLen) return clean
  return `${clean.slice(0, maxLen - 1).trimEnd()}…`
}

function upsertMeta(attr: 'name' | 'property', key: string, content: string) {
  let el = document.head.querySelector<HTMLMetaElement>(`meta[${attr}="${key}"]`)
  if (!el) {
    el = document.createElement('meta')
    el.setAttribute(attr, key)
    document.head.appendChild(el)
  }
  el.setAttribute('content', content)
}

function upsertCanonical(href: string) {
  let el = document.head.querySelector<HTMLLinkElement>('link[rel="canonical"]')
  if (!el) {
    el = document.createElement('link')
    el.setAttribute('rel', 'canonical')
    document.head.appendChild(el)
  }
  el.setAttribute('href', href)
}

function upsertJsonLd(data: Record<string, unknown> | Array<Record<string, unknown>>) {
  let el = document.getElementById('omathgeo-jsonld') as HTMLScriptElement | null
  if (!el) {
    el = document.createElement('script')
    el.id = 'omathgeo-jsonld'
    el.type = 'application/ld+json'
    document.head.appendChild(el)
  }
  el.textContent = JSON.stringify(data)
}

export function buildRouteSeo(
  pathname: string,
  locale: Locale,
  data: BlueprintData | null,
): SeoConfig {
  const isZh = locale === 'zh'
  const cleanPath = pathname === '/' ? '/' : pathname.replace(/\/+$/, '')
  const s = data?.summary
  const verified = s?.mathlib_exported_nodes ?? s?.verified_nodes ?? 183
  const nodesCount = s?.graph_nodes ?? 430

  if (cleanPath.startsWith('/t/')) {
    const id = decodeURIComponent(cleanPath.slice(3))
    const node: BlueprintNode | undefined = data?.nodes.find((n) => n.id === id)
    if (node) {
      const namePrimary = node[locale].name
      const nameAlt = node[locale === 'zh' ? 'en' : 'zh'].name
      const stmt = (node[locale].statement || '').replace(/\s+/g, ' ').trim()
      const kindLabel = isZh
        ? node.kind === 'axiom'
          ? '公理'
          : node.kind === 'definition'
            ? '定义'
            : '定理'
        : node.kind === 'axiom'
          ? 'Axiom'
          : node.kind === 'definition'
            ? 'Definition'
            : 'Theorem'
      const tierText =
        node.verificationTier === 'mathlib_proved'
          ? isZh
            ? '已通过 Lean 4 内核与 Mathlib4 零自定义公理验证'
            : 'Verified in Lean 4 & exported to zero-axiom Mathlib4'
          : node.verificationTier === 'mathlib_backed'
            ? isZh
              ? '已在 Mathlib4 欧氏平面 E2 上零自定义公理证通'
              : 'Proved in Mathlib4 Euclidean plane model with zero custom axioms'
            : isZh
              ? '开放认领的欧氏几何形式化条目'
              : 'Open Euclidean geometry formalization entry'

      const title = isZh
        ? `${namePrimary}（${nameAlt}）— ${kindLabel} · OMathGeo Lean 4`
        : `${namePrimary} (${node.id}) — ${kindLabel} | OMathGeo Lean 4`
      const description = truncateDesc(
        isZh
          ? `${namePrimary}（${node.id}）：${stmt ? `${stmt}。` : ''}${tierText}，双语两栏证明与 Lean 4 源码。`
          : `${namePrimary} (${node.id}): ${stmt ? `${stmt}. ` : ''}${tierText}. Two-column proof & Lean 4 / Mathlib4 code.`,
        158,
      )

      const url = `${SITE_ORIGIN}/t/${encodeURIComponent(node.id)}`
      const jsonLd: Record<string, unknown> = {
        '@context': 'https://schema.org',
        '@graph': [
          {
            '@type': 'LearningResource',
            name: namePrimary,
            alternateName: [nameAlt, node.id],
            description,
            url,
            inLanguage: isZh ? 'zh-CN' : 'en',
            educationalLevel: 'Secondary school & Undergraduate Mathematics',
            learningResourceType: `Formalized Geometry ${node.kind}`,
            keywords: ['Euclidean Geometry', 'Lean 4', 'Mathlib4', ...node.topics].join(', '),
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
              { '@type': 'ListItem', position: 2, name: isZh ? '公理依赖图' : 'Dependency Graph', item: `${SITE_ORIGIN}/graph` },
              { '@type': 'ListItem', position: 3, name: namePrimary, item: url },
            ],
          },
        ],
      }

      return { title, description, path: `/t/${encodeURIComponent(node.id)}`, locale, ogType: 'article', jsonLd }
    }
    if (data) {
      return {
        title: isZh ? `未找到条目 (${id}) — OMathGeo Blueprint` : `Entry Not Found (${id}) — OMathGeo Blueprint`,
        description: isZh ? `未在 OMathGeo 蓝图中找到条目 ${id}。` : `Theorem entry ${id} was not found in OMathGeo Blueprint.`,
        path: cleanPath,
        locale,
        noindex: true,
      }
    }
  }

  if (cleanPath === '/graph') {
    const title = isZh
      ? '欧氏几何公理依赖图谱（DAG）— OMathGeo Blueprint'
      : 'Euclidean Geometry Dependency Graph (DAG) — OMathGeo Blueprint'
    const description = isZh
      ? `探索 OMathGeo 全库 ${nodesCount} 条公理、定义与定理的同心圆依赖图与因果光锥，高亮前置知识链与下游解锁定理，覆盖 ${verified} 条零公理 Mathlib4 欧氏几何定理。`
      : `Explore the interactive concentric dependency DAG of ${nodesCount} Euclidean geometry axioms, definitions, and theorems (${verified} verified in Lean 4 & Mathlib4).`
    return {
      title,
      description,
      path: '/graph',
      locale,
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'CollectionPage',
        name: title,
        description,
        url: `${SITE_ORIGIN}/graph`,
        inLanguage: isZh ? 'zh-CN' : 'en',
      },
    }
  }

  if (cleanPath === '/tracks') {
    const title = isZh
      ? '开放认领赛道与证明优化榜 — OMathGeo Blueprint'
      : 'Open Formalization Tracks & Proof Optimization — OMathGeo Blueprint'
    const description = isZh
      ? '零 Lean 门槛用 AI 认领欧氏几何形式化定理：Track 0 中学梯形新手首单、Track 1 经典/竞赛定理，以及基于 6 项指标的 Proof Golf 单主证明优化榜。'
      : 'Claim open Euclidean geometry theorems with zero Lean barrier: Track 0 beginner starters, Track 1 classical theorems, and Proof Golf canonical proof optimization.'
    return {
      title,
      description,
      path: '/tracks',
      locale,
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'CollectionPage',
        name: title,
        description,
        url: `${SITE_ORIGIN}/tracks`,
        inLanguage: isZh ? 'zh-CN' : 'en',
      },
    }
  }

  if (cleanPath === '/playground') {
    const title = isZh
      ? '在线 .thm → Lean 4 证明转写 Playground — OMathGeo'
      : 'Online .thm to Lean 4 Proof Playground — OMathGeo Blueprint'
    const description = isZh
      ? '在线编写 OMathGeo .thm 综合几何证明，一键确定性转写为零 sorry、零 SMT、零搜索策略的 Lean 4 代码，并获得结构化缺前提与词表缺口诊断。'
      : 'Write synthetic Euclidean geometry proofs in .thm DSL and deterministically elaborate them into zero-sorry, zero-SMT Lean 4 code with step-level diagnostics.'
    return {
      title,
      description,
      path: '/playground',
      locale,
      jsonLd: {
        '@context': 'https://schema.org',
        '@type': 'WebApplication',
        name: title,
        description,
        url: `${SITE_ORIGIN}/playground`,
        applicationCategory: 'EducationalApplication',
        operatingSystem: 'Web',
        inLanguage: isZh ? 'zh-CN' : 'en',
      },
    }
  }

  const title = isZh
    ? 'OMathGeo Blueprint — 步级几何证明诊断引擎 · Lean 4 内核背书'
    : 'OMathGeo Blueprint — Step-Level Geometry Proof Diagnostics · Endorsed by Lean 4'
  const description = isZh
    ? `OMathGeo 是基于无矛盾几何定理库构建的步级证明诊断引擎（${verified} 条零 sorry、零自定义公理的原生 Mathlib4 / Lean 4 定理背书），提供 API 校验诊断、双语两栏证明、公理依赖图谱与零门槛 AI 共创赛道。`
    : `OMathGeo is a step-level Euclidean geometry proof diagnostics engine backed by a Lean 4-endorsed theorem library (${verified} zero-sorry, zero-custom-axiom Mathlib4 & Lean 4 theorems), offering step-level API diagnostics, bilingual two-column proofs, and AI-assisted formalization tracks.`

  return {
    title,
    description,
    path: '/',
    locale,
    jsonLd: {
      '@context': 'https://schema.org',
      '@graph': [
        {
          '@type': 'WebSite',
          name: SITE_NAME,
          url: `${SITE_ORIGIN}/`,
          description,
          inLanguage: ['en', 'zh-CN'],
        },
        {
          '@type': 'SoftwareSourceCode',
          name: 'OMathGeo',
          description,
          url: `${SITE_ORIGIN}/`,
          codeRepository: data?.repoUrl || 'https://github.com/mathedu4all/omath-geo',
          programmingLanguage: ['Lean 4', 'Python', 'TypeScript'],
          license: 'https://opensource.org/licenses/Apache-2.0',
        },
      ],
    },
  }
}

export function useSeo(pathname: string, locale: Locale, data: BlueprintData | null) {
  useEffect(() => {
    const cfg = buildRouteSeo(pathname, locale, data)
    const canonicalUrl = `${SITE_ORIGIN}${cfg.path}`

    document.documentElement.lang = locale === 'zh' ? 'zh-CN' : 'en'
    document.title = cfg.title

    upsertMeta('name', 'description', cfg.description)
    upsertMeta('name', 'robots', cfg.noindex ? 'noindex, follow' : 'index, follow, max-image-preview:large, max-snippet:-1')
    upsertCanonical(canonicalUrl)

    upsertMeta('property', 'og:type', cfg.ogType ?? 'website')
    upsertMeta('property', 'og:site_name', SITE_NAME)
    upsertMeta('property', 'og:title', cfg.title)
    upsertMeta('property', 'og:description', cfg.description)
    upsertMeta('property', 'og:url', canonicalUrl)
    upsertMeta('property', 'og:image', OG_IMAGE_URL)
    upsertMeta('property', 'og:locale', locale === 'zh' ? 'zh_CN' : 'en_US')
    upsertMeta('property', 'og:locale:alternate', locale === 'zh' ? 'en_US' : 'zh_CN')

    upsertMeta('name', 'twitter:card', 'summary_large_image')
    upsertMeta('name', 'twitter:title', cfg.title)
    upsertMeta('name', 'twitter:description', cfg.description)
    upsertMeta('name', 'twitter:image', OG_IMAGE_URL)

    if (cfg.jsonLd) {
      upsertJsonLd(cfg.jsonLd)
    }
  }, [pathname, locale, data])
}
