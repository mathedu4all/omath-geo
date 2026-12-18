import { useState } from 'react'
import { Link } from 'react-router-dom'
import type { BlueprintData, Locale } from '../types'

interface Props {
  data: BlueprintData
  locale: Locale
}

const COPY = {
  zh: {
    badge: 'OMathGeo · 几何证明诊断底座 × Lean 4 内核背书',
    title: '基于无矛盾几何定理库的证明诊断底座，由 Lean 4 为诊断结果提供数学背书',
    subtitle:
      'OMathGeo 是面向教育批改、辅助出题解题与 AI 推理评测的平面几何证明诊断产品。我们把人类教材证明（Larson / Leonard / Euclid）规范转写为受控 `.thm` 机器证明并构建 430 节点公理-定理图谱（其中 381 个节点已实现零自定义公理闭环：183 条综合已证定理、21 条公理、136 条谓词定义与 41 条 Mathlib4 图示原语）；在这里，诊断引擎负责精准定位跳步、漏前提与伪命题反例，而 Lean 4 与原生 Mathlib4 导出则作为信任背书，确保通过诊断的证明在数学上绝对无误。',
    ctaGraph: '探索几何公理图谱 →',
    ctaExample: '看懂勾股定理如何机检',
    ctaTracks: '用 AI 认领一条定理',
    videoHint: '33 秒真实页面演示（支持切换中/英文）',
    secTitle: '从“看懂 AI 证明”到“亲手参与共创”',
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
        desc: '无需掌握 Lean 4 也能参与形式化数学。从 Track 0 新手梯形首单或 Track 1 经典定理起步，或挑战优化已有主证明（单主证明 DAG + Pareto 自动评分），让 Lean 4 内核为你的证明背书。',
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
    quickTitle: '开发者与研究者快速上手',
    quickSub: '无论你是想直接导入 Lean 4 定理包、用 AI 参与贡献，还是跑 LLM 自动形式化评测，都可以按需一键开始',
    copyBtn: '复制',
    copiedBtn: '已复制',
    quickCards: [
      {
        id: 'lean-pkg',
        tag: 'Lean 4 定理包 · 零自定义公理',
        title: '在你的 Lean 4 项目中安装使用',
        desc: '将全套 183 条原生 Mathlib4 欧氏几何定理直接引入你的 Lake 工程（严格仅依赖 Lean 三大标准公理，零 sorry）：',
        code:
          'require GeoLib from git\n  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"\n\n-- 你的 .lean 文件中直接导入：\nimport GeoLib.Mathlib.Theorems\n#check @GeoLib.Mathlib.Theorems.pythagorean_theorem',
        cta: '查看 Mathlib4 定理清单 →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/lean/GeoLib/Mathlib/Theorems.lean',
        internal: false,
      },
      {
        id: 'contribute',
        tag: '零 Lean 门槛 · AI Agent 协作',
        title: '参与贡献：新手首单 & 证明优化',
        desc: '从 Track 0（6 条中学梯形首单）或 Track 1 认领新定理，也可基于 6 项 Wolfram 量化指标优化已有主证明（单主证明 DAG）：',
        code:
          'git clone https://github.com/mathedu4all/omath-geo.git\n# 校验语法/DAG 并查看证明指标或 Pareto 对比\npython3 scripts/check_thm.py pythagorean_theorem --metrics\npython3 scripts/check_thm.py <id> --diff-metrics',
        cta: '浏览开放赛道与优化榜 →',
        href: '/tracks',
        internal: true,
      },
      {
        id: 'benchmark',
        tag: '132 题双语评测 · Track A / B',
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
    badge: 'OMathGeo · Geometry Proof Diagnostics × Lean 4 Endorsement',
    title: 'A Theorem-Library-Backed Geometry Proof Diagnostics Product, Endorsed by Lean 4',
    subtitle:
      'OMathGeo is a step-level Euclidean geometry proof diagnostics engine for grading, problem-solving/setting assistance, and LLM evaluation. Built on 430 curriculum nodes transcribed from textbook proofs (Larson, Leonard, Euclid)—with 381 kernel-verified with zero custom axioms (183 synthetic theorems exported to native Mathlib4, 21 axioms, 136 predicate definitions, and 41 Mathlib4 diagrammatic primitives)—our diagnostic layer pinpoints skipped steps, missing preconditions, and false claims, while Lean 4 serves as the mathematical trust anchor certifying that every approved proof is genuinely sound.',
    ctaGraph: 'Explore Geometry Blueprint →',
    ctaExample: 'See Pythagorean Proof Live',
    ctaTracks: 'Co-Author a Theorem with AI',
    videoHint: '33s live walkthrough (EN / 中文)',
    secTitle: 'From Understanding AI Proofs to Co-Authoring Them',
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
        desc: 'Start with a beginner-friendly Track 0 trapezoid theorem, formalize a Track 1 classical theorem, or submit a Pareto-better proof scored on a single canonical DAG—all with step-level AI diagnostics and Lean 4 verification.',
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
    quickTitle: 'Quickstart for Lean Developers, Contributors & Researchers',
    quickSub: 'Install our native Mathlib4 theorem package, co-author or optimize proofs with AI, or benchmark your LLM in minutes',
    copyBtn: 'Copy',
    copiedBtn: 'Copied',
    quickCards: [
      {
        id: 'lean-pkg',
        tag: 'Lean 4 Package · Zero Custom Axioms',
        title: 'Use in Your Lean 4 Project',
        desc: 'Require GeoLib via Lake to import all 183 native Mathlib4 Euclidean geometry theorems (zero sorry, strictly standard Lean axioms):',
        code:
          'require GeoLib from git\n  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"\n\n-- In your .lean file:\nimport GeoLib.Mathlib.Theorems\n#check @GeoLib.Mathlib.Theorems.pythagorean_theorem',
        cta: 'Browse Mathlib4 Theorems →',
        href: 'https://github.com/mathedu4all/omath-geo/blob/main/lean/GeoLib/Mathlib/Theorems.lean',
        internal: false,
      },
      {
        id: 'contribute',
        tag: 'Zero Lean Barrier · AI-Agent Ready',
        title: 'Contribute: Track 0 Starter & Proof Golf',
        desc: 'Claim a Track 0 starter theorem or Track 1 classical theorem, or submit a Pareto-better proof scored by 6 Wolfram metrics (single-DAG):',
        code:
          'git clone https://github.com/mathedu4all/omath-geo.git\n# Check syntax/DAG and inspect or diff proof metrics\npython3 scripts/check_thm.py pythagorean_theorem --metrics\npython3 scripts/check_thm.py <id> --diff-metrics',
        cta: 'Open Tracks & Optimization Board →',
        href: '/tracks',
        internal: true,
      },
      {
        id: 'benchmark',
        tag: '132 Verified Problems · Track A / B',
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
              <Link to="/graph" className="btn primary landing-btn-lg">
                {t.ctaGraph}
              </Link>
              <Link to="/t/pythagorean_theorem" className="btn landing-btn-lg">
                {t.ctaExample}
              </Link>
              <Link to="/tracks" className="btn landing-btn-lg">
                {t.ctaTracks}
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
          <div className="landing-cards">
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
