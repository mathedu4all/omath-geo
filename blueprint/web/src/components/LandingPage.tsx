import { useState } from 'react'
import { Link } from 'react-router-dom'
import type { BlueprintData, Locale } from '../types'

interface Props {
  data: BlueprintData
  locale: Locale
}

const COPY = {
  zh: {
    badge: 'OMathGeo · 步级几何证明诊断 × Lean 4 内核背书',
    title: '步级几何证明诊断引擎，由 Lean 4 提供数学背书',
    subtitle:
      '基于 381 节点零自定义公理的欧氏几何定理库（Larson / Leonard / Euclid），绝不靠 SMT 暗中补洞——既通过 API 为 LLM 与学生证明精准定位跳步、漏前提与伪命题反例，也让任何人用 AI 零 Lean 门槛参与共建 Apache-2.0 Mathlib4 定理库。',
    ctaPlayground: '在线试玩诊断 / API →',
    ctaTracks: '用 AI 认领首条定理',
    ctaGraph: '探索 430 节点公理图谱',
    videoHint: '33 秒真实页面演示（支持切换中/英文）',
    secTitle: '从“诊断 AI 证明”到“亲手参与共创”',
    secSub: '打开任意模块，近距离观察机器推理如何一步步落到严谨公理之上',
    cards: [
      {
        tag: '01 · 重构公理大厦',
        title: '同心圆依赖图与因果光锥',
        desc: '将 {nodes} 条公理、定义与定理按拓扑深度由内向外铺开。点选任意定理，即可高亮其前置知识锥与下游解锁链，亲眼看见欧氏几何是如何一砖一瓦搭建起来的。',
        link: '/graph',
        cta: '打开公理依赖图 →',
        accent: '#2563eb',
        bg: '#eff6ff',
      },
      {
        tag: '02 · 诊断引擎 + Lean 4 背书',
        title: '双语两栏证明、量化指标与 Lean 4 信任背书',
        desc: '拒绝黑盒放行跳步。每一条过程推理都有精确的规则与前提约束，既用于诊断解题错误，也可 1-to-1 编译到 Lean 4 与原生 Mathlib4 为结果背书；动态画布随步骤联动，配套 6 项 Wolfram 元数学指标。',
        link: '/t/pythagorean_theorem',
        cta: '体验勾股定理证明 →',
        accent: '#0891b2',
        bg: '#ecfeff',
      },
      {
        tag: '03 · 人人可用 AI 参与',
        title: '零 Lean 门槛：新手首单与证明优化',
        desc: '无需掌握 Lean 4 也能参与形式化数学。从 Track 0 新手梯形首单或 Track 1 经典定理起步，或挑战优化已有主证明（单主证明 DAG + Pareto 自动评分），成果永久回馈开源 Mathlib4 生态。',
        link: '/tracks',
        cta: '进入开放认领赛道 →',
        accent: '#16a34a',
        bg: '#f0fdf4',
      },
    ],
    statsTitle: '当前蓝图实时进度',
    stats: [
      { key: 'verified', label: '核心教材已验真' },
      { key: 'mathlib', label: 'Mathlib4 零公理定理' },
      { key: 'nodes', label: '蓝图节点 / 依赖边' },
      { key: 'axioms', label: '底层公理归约（已完成）' },
    ],
    quickTitle: '按角色快速上手',
    quickSub: '无论你是想接入校验诊断 API、零门槛用 AI 贡献定理、导入 Lean 4 定理包，还是跑零 SMT Benchmark，都可以一键开始',
    copyBtn: '复制',
    copiedBtn: '已复制',
    quickCards: [
      {
        id: 'verify-api',
        tag: 'AI / Agent 开发者 · Skill + 远程 MCP + API',
        title: '免克隆接入 Skill / MCP 或调用诊断 API',
        desc: '安装 Skill 并配置远程 MCP（https://geo.omath.fun/mcp），或直接 POST /api/diagnose 与 /api/verify（纯内存运行、不落盘、不用于训练）：',
        code:
          'npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check\n# 远程 MCP: https://geo.omath.fun/mcp\ncurl -s -X POST https://geo.omath.fun/api/diagnose \\\n  -H "Content-Type: application/json" -d \'{"thm": "<your .thm>"}\'',
        cta: '打开 Playground 获取一键 Agent 指令 →',
        href: '/playground',
        internal: true,
      },
      {
        id: 'contribute',
        tag: '开源贡献者 · 零 Lean 门槛',
        title: '用 AI 15 分钟拿下首个 Lean 4 PR',
        desc: '从 Track 0（6 条中学梯形首单）或 Track 1 认领定理，或用 6 项指标优化已有主证明（个人贡献者免费配额）：',
        code:
          'git clone https://github.com/mathedu4all/omath-geo.git\n# 校验语法/DAG 并查看证明指标或 Pareto 对比\npython3 scripts/check_thm.py pythagorean_theorem --metrics\npython3 scripts/check_thm.py <id> --diff-metrics',
        cta: '浏览开放赛道与 AI 认领指南 →',
        href: '/tracks',
        internal: true,
      },
      {
        id: 'lean-pkg',
        tag: 'Lean 4 / Mathlib4 用户 · Apache-2.0',
        title: '在你的 Lean 4 项目中安装使用',
        desc: '将全套 183 条原生 Mathlib4 欧氏几何定理直接引入 Lake 工程（严格仅依赖 Lean 三大标准公理，零 sorry）：',
        code:
          'require GeoLib from git\n  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"\n\n-- 你的 .lean 文件中直接导入：\nimport GeoLib.Mathlib.Theorems\n#check @GeoLib.Mathlib.Theorems.pythagorean_theorem',
        cta: '查看 Mathlib4 定理清单 →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/lean/GeoLib/Mathlib/Theorems.lean',
        internal: false,
      },
      {
        id: 'benchmark',
        tag: 'LLM 研究者 · CC BY 4.0 零 SMT',
        title: '运行 LLM 自动形式化评测',
        desc: '在 132 道 Lean 4 核验几何题上评测任意 OpenAI 兼容模型（支持英文/中文分步大纲与端到端无大纲证明）：',
        code:
          'python3 scripts/run_benchmark_llm.py \\\n  --dataset benchmark/public.jsonl --split test_public \\\n  --track A --locale zh --model deepseek-chat \\\n  --base-url https://api.deepseek.com/v1 --max-turns 1 \\\n  --out results/preds.jsonl',
        cta: '查看 Benchmark 说明与榜单 →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/README.zh-CN.md#omathgeo-自动形式化评测基准benchmark',
        internal: false,
      },
    ],
    sponsorTitle: '支持本项目 · 接受科研算力与企业资助',
    sponsorBody:
      'OMathGeo 是长期维护的开源项目，对学术研究、数学教学与个人开源贡献永久免费。我们欢迎云厂商、AI 实验室、高校及企业的算力额度（LLM API / 云服务器）与资金资助，用于维护面向社区免费的托管 Lean 4 校验 API、扩展公开 Benchmark 多模型评测及推进经典与竞赛几何定理覆盖。',
    sponsorEmailCta: '联系资助与合作（omathfun@gmail.com）',
    sponsorRepoCta: '前往 GitHub 仓库 →',
  },
  en: {
    badge: 'OMathGeo · Step-Level Proof Diagnostics × Lean 4 Endorsement',
    title: 'Step-Level Geometry Proof Diagnostics, Mathematically Endorsed by Lean 4',
    subtitle:
      'Backed by a 381-node, zero-custom-axiom Euclidean theorem library—with zero SMT gap-filling. Pinpoint skipped steps, missing preconditions, and false claims in human or LLM proofs via API, or co-author Apache-2.0 Mathlib4 theorems with zero Lean barrier.',
    ctaPlayground: 'Try Diagnostics / API →',
    ctaTracks: 'Co-Author with AI',
    ctaGraph: 'Explore 430-Node Graph',
    videoHint: '33s live walkthrough (EN / 中文)',
    secTitle: 'From Diagnosing AI Proofs to Co-Authoring Them',
    secSub: 'Open any view to see how machine rigor connects step-by-step to human intuition',
    cards: [
      {
        tag: '01 · Rebuilding the Axioms',
        title: 'Concentric DAG & Causal Light Cone',
        desc: '{nodes} axioms, definitions, and theorems arranged radially by proof depth. Click any theorem to trace its prerequisite cone and downstream unlocks across the entire curriculum.',
        link: '/graph',
        cta: 'Open Dependency Graph →',
        accent: '#2563eb',
        bg: '#eff6ff',
      },
      {
        tag: '02 · Diagnostics + Lean 4 Endorsement',
        title: 'Two-Column Proofs, Metrics & Lean 4 Trust Anchor',
        desc: 'No black-box gap-filling. Step-level rules and preconditions power fine-grained proof diagnostics, while 1-to-1 Lean 4 and native Mathlib4 compilation mathematically endorses every verified proof alongside live diagrams and 6 Wolfram metrics.',
        link: '/t/pythagorean_theorem',
        cta: 'Inspect Pythagorean Proof →',
        accent: '#0891b2',
        bg: '#ecfeff',
      },
      {
        tag: '03 · Open to Everyone + AI',
        title: 'Zero Lean Barrier: Starter PRs & Proof Golf',
        desc: 'Start with a beginner-friendly Track 0 trapezoid theorem, formalize a Track 1 classical theorem, or submit a Pareto-better proof scored on a single canonical DAG—contributing permanently to Apache-2.0 Mathlib4.',
        link: '/tracks',
        cta: 'Browse Open Tracks →',
        accent: '#16a34a',
        bg: '#f0fdf4',
      },
    ],
    statsTitle: 'Live Blueprint Progress',
    stats: [
      { key: 'verified', label: 'Core Textbook Verified' },
      { key: 'mathlib', label: 'Zero-Axiom Mathlib4 Theorems' },
      { key: 'nodes', label: 'Graph Nodes / Edges' },
      { key: 'axioms', label: 'Axiom Discharge (Done)' },
    ],
    quickTitle: 'Quickstart by Role',
    quickSub: 'Verify LLM proofs via API, co-author theorems with AI, import our native Mathlib4 package, or run the zero-SMT benchmark',
    copyBtn: 'Copy',
    copiedBtn: 'Copied',
    quickCards: [
      {
        id: 'verify-api',
        tag: 'AI / Agent Builders · Skill + Remote MCP + API',
        title: 'Zero-Clone Skill, Remote MCP & Diagnostics API',
        desc: 'Install the Skill and connect https://geo.omath.fun/mcp, or POST directly to /api/diagnose & /api/verify (in-memory only, never stored or used for training):',
        code:
          'npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check\n# Remote MCP: https://geo.omath.fun/mcp\ncurl -s -X POST https://geo.omath.fun/api/diagnose \\\n  -H "Content-Type: application/json" -d \'{"thm": "<your .thm>"}\'',
        cta: 'Open Playground for 1-Click Agent Prompt →',
        href: '/playground',
        internal: true,
      },
      {
        id: 'contribute',
        tag: 'Contributors · Zero Lean Barrier',
        title: 'Ship Your First Lean 4 PR in 15 Minutes',
        desc: 'Claim a Track 0 starter or Track 1 classical theorem, or submit a Pareto-better proof scored by 6 Wolfram metrics (free API keys for contributors):',
        code:
          'git clone https://github.com/mathedu4all/omath-geo.git\n# Check syntax/DAG and inspect or diff proof metrics\npython3 scripts/check_thm.py pythagorean_theorem --metrics\npython3 scripts/check_thm.py <id> --diff-metrics',
        cta: 'Open Tracks & AI Guide →',
        href: '/tracks',
        internal: true,
      },
      {
        id: 'lean-pkg',
        tag: 'Lean 4 / Mathlib4 · Apache-2.0',
        title: 'Use in Your Lean 4 Project',
        desc: 'Require GeoLib via Lake to import all 183 native Mathlib4 Euclidean geometry theorems (zero sorry, strictly standard Lean axioms):',
        code:
          'require GeoLib from git\n  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"\n\n-- In your .lean file:\nimport GeoLib.Mathlib.Theorems\n#check @GeoLib.Mathlib.Theorems.pythagorean_theorem',
        cta: 'Browse Mathlib4 Theorems →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/lean/GeoLib/Mathlib/Theorems.lean',
        internal: false,
      },
      {
        id: 'benchmark',
        tag: 'LLM Researchers · CC BY 4.0 Zero-SMT',
        title: 'Run the LLM Autoformalization Benchmark',
        desc: 'Evaluate any OpenAI-compatible model on 132 Lean-verified geometry theorems across bilingual outline (Track A) and outline-free (Track B):',
        code:
          'python3 scripts/run_benchmark_llm.py \\\n  --dataset benchmark/public.jsonl --split test_public \\\n  --track A --locale en --model deepseek-chat \\\n  --base-url https://api.deepseek.com/v1 --max-turns 1 \\\n  --out results/preds.jsonl',
        cta: 'Read Benchmark Guide & Baselines →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/README.md#omathgeo-autoformalization-benchmark',
        internal: false,
      },
    ],
    sponsorTitle: 'Support OMathGeo · Compute Grants & Sponsorship',
    sponsorBody:
      'OMathGeo is an open-source effort, free forever for academic research, teaching, and individual contributors. We welcome compute/API grants, institutional funding, and corporate sponsorships to sustain our free community Lean 4 Verify API, expand multi-model benchmark evaluations, and grow classical & Olympiad geometry coverage.',
    sponsorEmailCta: 'Contact for Sponsorship (omathfun@gmail.com)',
    sponsorRepoCta: 'Visit GitHub Repository →',
  },
} as const

export function LandingPage({ data, locale }: Props) {
  const t = COPY[locale]
  const s = data.summary
  const [copiedId, setCopiedId] = useState<string | null>(null)
  const videoSrc = locale === 'zh' ? '/video/promo-zh.mp4' : '/video/promo-en.mp4'
  const builtinsTotal = s.track3_builtin_axioms_proved + s.track3_builtin_axioms_remaining

  const copySnippet = (id: string, text: string) => {
    navigator.clipboard?.writeText(text).catch(() => {})
    setCopiedId(id)
    window.setTimeout(() => setCopiedId((cur) => (cur === id ? null : cur)), 1500)
  }

  const statValues: Record<string, string> = {
    verified: `${s.core_textbook_verified} / ${s.core_textbook_total}`,
    mathlib: `${s.mathlib_exported_nodes ?? s.closure_theorems_exported}`,
    nodes: `${s.graph_nodes} / ${s.graph_edges}`,
    axioms: `${s.track3_builtin_axioms_proved} / ${builtinsTotal}`,
  }

  return (
    <div className="page-scroll">
      <div className="landing-wrap">
        {/* Hero Section */}
        <section className="landing-hero">
          <div className="landing-hero-copy">
            <span className="landing-badge">{t.badge}</span>
            <h1 className="landing-title">{t.title}</h1>
            <p className="landing-subtitle">{t.subtitle}</p>
            <div className="landing-cta-row">
              <Link to="/playground" className="btn primary landing-btn-lg">
                {t.ctaPlayground}
              </Link>
              <Link to="/tracks" className="btn landing-btn-lg">
                {t.ctaTracks}
              </Link>
              <Link to="/graph" className="btn landing-btn-lg">
                {t.ctaGraph}
              </Link>
            </div>
          </div>

          <div className="landing-video-card">
            <video
              key={videoSrc}
              src={videoSrc}
              controls
              autoPlay
              muted
              loop
              playsInline
              className="landing-video"
            />
            <div className="landing-video-caption">{t.videoHint}</div>
          </div>
        </section>

        {/* Three Visual Experiences */}
        <section className="landing-section">
          <div className="landing-section-head">
            <h2>{t.secTitle}</h2>
            <p>{t.secSub}</p>
          </div>
          <div className="landing-cards">
            {t.cards.map((c) => (
              <div key={c.tag} className="landing-feature-card">
                <div>
                  <span
                    className="landing-card-tag"
                    style={{ color: c.accent, backgroundColor: c.bg }}
                  >
                    {c.tag}
                  </span>
                  <h3>{c.title}</h3>
                  <p>{c.desc.replace('{nodes}', String(s.graph_nodes))}</p>
                </div>
                <Link to={c.link} className="landing-card-link" style={{ color: c.accent }}>
                  {c.cta}
                </Link>
              </div>
            ))}
          </div>
        </section>

        {/* Live Stats Strip */}
        <section className="landing-stats">
          <div className="landing-stats-title">{t.statsTitle}</div>
          <div className="landing-stats-grid">
            {t.stats.map((st) => (
              <div key={st.key} className="landing-stat-item">
                <div className="landing-stat-val">{statValues[st.key]}</div>
                <div className="landing-stat-label">{st.label}</div>
              </div>
            ))}
          </div>
        </section>

        {/* Developer & Researcher Quickstart */}
        <section className="landing-section">
          <div className="landing-section-head">
            <h2>{t.quickTitle}</h2>
            <p>{t.quickSub}</p>
          </div>
          <div className="landing-cards" style={{ gridTemplateColumns: 'repeat(auto-fit, minmax(260px, 1fr))' }}>
            {t.quickCards.map((q) => (
              <div key={q.id} className="landing-feature-card">
                <div>
                  <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', gap: 8 }}>
                    <span className="landing-card-tag" style={{ color: '#0f766e', backgroundColor: '#f0fdfa', marginBottom: 8 }}>
                      {q.tag}
                    </span>
                    <button
                      type="button"
                      className="chip"
                      style={{ fontSize: 11, padding: '2px 8px' }}
                      onClick={() => copySnippet(q.id, q.code)}
                    >
                      {copiedId === q.id ? t.copiedBtn : t.copyBtn}
                    </button>
                  </div>
                  <h3>{q.title}</h3>
                  <p style={{ marginBottom: 10 }}>{q.desc}</p>
                  <pre className="code-block" style={{ margin: '6px 0 0', fontSize: 11, padding: '10px 12px' }}>
                    {q.code}
                  </pre>
                </div>
                {q.internal ? (
                  <Link to={q.href} className="landing-card-link" style={{ color: '#2563eb' }}>
                    {q.cta}
                  </Link>
                ) : (
                  <a
                    href={q.href}
                    target="_blank"
                    rel="noreferrer"
                    className="landing-card-link"
                    style={{ color: '#2563eb' }}
                  >
                    {q.cta}
                  </a>
                )}
              </div>
            ))}
          </div>
        </section>

        {/* Sponsorship & Compute Grants */}
        <section
          className="landing-stats"
          style={{ marginTop: 18, background: '#f8fafc', border: '1px solid #e2e8f0' }}
        >
          <div className="landing-stats-title">{t.sponsorTitle}</div>
          <p style={{ margin: '8px 0 14px', fontSize: 13.5, lineHeight: 1.65, color: '#475569' }}>
            {t.sponsorBody}
          </p>
          <div className="landing-cta-row">
            <a
              className="btn primary"
              href="mailto:omathfun@gmail.com?subject=OMathGeo%20Sponsorship%20%2F%20Compute%20Grant"
            >
              {t.sponsorEmailCta}
            </a>
            <a className="btn" href={data.repoUrl} target="_blank" rel="noreferrer">
              {t.sponsorRepoCta}
            </a>
          </div>
        </section>
      </div>
    </div>
  )
}
