import { Link } from 'react-router-dom'
import type { BlueprintData, Locale } from '../types'

interface Props {
  data: BlueprintData
  locale: Locale
}

const COPY = {
  zh: {
    badge: 'OMathGeo · AI × Lean 4 开放欧氏几何计划',
    title: '让机器证明，重归人类可读',
    subtitle:
      'AI 正在改写数学证明，但大多数形式化系统仍像难以读懂的黑盒。OMathGeo 用零 SMT、零搜索黑盒的合成语言重构两千多年的欧氏几何：每一步推理既能通过 Lean 4 内核验真，又能直接读成双语两栏证明、证明树与可交互画布——无需懂 Lean，任何爱好者都可以借助 AI 亲手参与这场形式化变革。',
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
        tag: '02 · 告别黑盒证明',
        title: '两栏证明、证明树与动态画布同步',
        desc: '拒绝 SMT 黑盒“猜过去”。每一步人能看懂的推导都 1-to-1 编译到 Lean 4 内核；点击任意步骤，动态画布同步高亮线段与角弧，隐含的“看图说话”前提可一键展开或折叠。',
        link: '/t/pythagorean_theorem',
        cta: '体验勾股定理证明 →',
        accent: '#0891b2',
        bg: '#ecfeff',
      },
      {
        tag: '03 · 人人可用 AI 参与',
        title: '零 Lean 门槛，和 AI 共写严谨证明',
        desc: '无需掌握 Lean 4 也能参与形式化数学。认领一条开放定理，用接近教材的 .thm 语言与 AI 协作写推导，系统会给出精确的步骤级诊断，并由 Lean 4 内核完成最终验真。',
        link: '/tracks',
        cta: '进入开放认领赛道 →',
        accent: '#16a34a',
        bg: '#f0fdf4',
      },
    ],
    statsTitle: '当前蓝图实时进度',
    stats: [
      { key: 'verified', label: '核心教材已验真' },
      { key: 'closure', label: '闭包导出定理' },
      { key: 'nodes', label: '蓝图节点 / 依赖边' },
      { key: 'axioms', label: '内置公理归约' },
    ],
    sponsorTitle: '支持本项目 · 接受科研算力与企业资助',
    sponsorBody:
      'OMathGeo 是长期维护的开源项目，对学术研究、数学教学与个人开源贡献永久免费。我们欢迎云厂商、AI 实验室、高校及企业的算力额度（LLM API / 云服务器）与资金资助，用于维护面向社区免费的托管 Lean 4 校验 API、扩展公开 Benchmark 多模型评测及推进经典与竞赛几何定理覆盖。',
    sponsorEmailCta: '联系资助与合作（omathfun@gmail.com）',
    sponsorRepoCta: '前往 GitHub 仓库 →',
  },
  en: {
    badge: 'OMathGeo · Open AI × Lean 4 Euclidean Geometry',
    title: 'Machine-Verified Proofs, Readable by Humans',
    subtitle:
      'AI is transforming mathematical proof, yet most formal systems remain opaque black boxes. OMathGeo rebuilds Euclidean geometry with zero SMT and zero search tactics: every step is both Lean 4 kernel-verified and human-readable as bilingual two-column proofs, proof trees, and live diagrams—so anyone can see how AI proves theorems and co-author formal math without knowing Lean.',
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
        tag: '02 · Zero Black-Box Rigor',
        title: 'Two-Column, Proof Tree & Live Canvas in Sync',
        desc: 'No SMT solvers guessing behind the scenes. Every human-readable step compiles 1-to-1 to Lean 4; click any step to highlight matching geometry on the interactive canvas, with implicit diagrammatic steps toggleable.',
        link: '/t/pythagorean_theorem',
        cta: 'Inspect Pythagorean Proof →',
        accent: '#0891b2',
        bg: '#ecfeff',
      },
      {
        tag: '03 · Open to Everyone + AI',
        title: 'Zero Lean Barrier: Prove Theorems with AI',
        desc: 'You do not need to know Lean 4 to join formal mathematics. Claim an open theorem, collaborate with AI in readable .thm syntax, get step-level diagnostic feedback, and ship kernel-verified Lean 4 proofs.',
        link: '/tracks',
        cta: 'Browse Open Tracks →',
        accent: '#16a34a',
        bg: '#f0fdf4',
      },
    ],
    statsTitle: 'Live Blueprint Progress',
    stats: [
      { key: 'verified', label: 'Core Textbook Verified' },
      { key: 'closure', label: 'Closure Theorems' },
      { key: 'nodes', label: 'Graph Nodes / Edges' },
      { key: 'axioms', label: 'Builtin Axioms Proved' },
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
  const videoSrc = locale === 'zh' ? '/video/promo-zh.mp4' : '/video/promo-en.mp4'
  const builtinsTotal = s.track3_builtin_axioms_proved + s.track3_builtin_axioms_remaining

  const statValues: Record<string, string> = {
    verified: `${s.core_textbook_verified} / ${s.core_textbook_total}`,
    closure: `${s.closure_theorems_exported}`,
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
            <h2 className="landing-title">{t.title}</h2>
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
            <h3>{t.secTitle}</h3>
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
                  <h4>{c.title}</h4>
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
