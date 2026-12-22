import { Link } from 'react-router-dom'
import { Tooltip } from 'antd'
import { STATUS_META, UI } from '../i18n'
import type { BlueprintData, Locale } from '../types'

interface Props {
  data: BlueprintData
  locale: Locale
}

export function TracksView({ data, locale }: Props) {
  const t = UI[locale]
  const { track0_starter = [], track1_theorems, track3_axioms } = data.tracks
  const implicitTasks = data.tracks.implicit_tasks ?? []
  const optCandidates = data.tracks.optimization_candidates ?? []

  const optReasonLabel = (reason: string) => {
    if (reason === 'high_leverage') return t.optReasonHighLeverage
    if (reason === 'implicit_debt') return t.optReasonImplicitDebt
    if (reason === 'many_aux') return t.optReasonManyAux
    return t.optReasonLongProof
  }

  return (
    <div className="page-scroll">
      <div className="container">
        <header className="tracks-page-head">
          <h1>{locale === 'zh' ? '开放认领赛道与证明优化' : 'Open Formalization Tracks & Proof Optimization'}</h1>
          <p>
            {locale === 'zh'
              ? '无需 Lean 4 基础，挑一条开放定理或高收益优化候选，用 AI 协作提交经过 Lean 4 与 Mathlib4 内核校验的 PR。'
              : 'Pick a starter theorem, classical theorem, or proof-golf candidate and submit a Lean 4 / Mathlib4 kernel-verified PR with AI.'}
          </p>
          <div
            style={{
              marginTop: 12,
              padding: '12px 14px',
              borderRadius: 10,
              background: '#f0fdf4',
              border: '1px solid #bbf7d0',
              display: 'flex',
              justifyContent: 'space-between',
              alignItems: 'center',
              flexWrap: 'wrap',
              gap: 10,
              fontSize: 13,
              color: '#14532d',
            }}
          >
            <div>
              <strong>
                {locale === 'zh'
                  ? '🎁 贡献者权益：'
                  : '🎁 Contributor Perks: '}
              </strong>
              {locale === 'zh'
                ? '合入的定理永久以 Apache-2.0 进入 Mathlib4 生态；PR 自动回复 Lean 4 诊断与 Pareto 指标；合并首条 PR 即赠个人免费高配额 API Key。'
                : 'Merged proofs enter Apache-2.0 Mathlib4 permanently; CI Bot posts step-level Lean 4 & Pareto feedback on every PR; first merged PR unlocks a free high-quota API Key.'}
            </div>
            <div style={{ display: 'flex', gap: 8, flexWrap: 'wrap' }}>
              <a
                className="btn"
                href={`${data.repoUrl}/blob/main/AI_CONTRIBUTE.md`}
                target="_blank"
                rel="noreferrer"
              >
                {locale === 'zh' ? 'AI 零门槛指南' : 'AI Quickstart'}
              </a>
              <a
                className="btn primary"
                href={`${data.repoUrl}/issues/new?template=request_api_key.yml`}
                target="_blank"
                rel="noreferrer"
              >
                {locale === 'zh' ? '申请免费 API Key →' : 'Request Free API Key →'}
              </a>
            </div>
          </div>
        </header>
        {track0_starter.length > 0 && (
          <section className="track-section">
            <h2>{t.track0Title} ({track0_starter.length})</h2>
            <p className="task-meta" style={{ margin: '-6px 0 12px', fontSize: 13 }}>
              {t.track0Subtitle}
            </p>
            <div className="task-grid">
              {track0_starter.map((item) => {
                const url = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-0`
                return (
                  <div key={item.id} className="task-card">
                    <div>
                      <div style={{ display: 'flex', justifyContent: 'space-between', gap: 8, marginBottom: 6 }}>
                        <span className="badge" style={{ color: '#166534', background: '#dcfce7', borderColor: '#86efac' }}>
                          {t.track0StarterBadge}
                        </span>
                        <span className="task-meta">{item.difficulty}</span>
                      </div>
                      <h4>{locale === 'zh' ? item.title_zh : item.title_en}</h4>
                      <div className="task-meta" style={{ marginTop: 4 }}>
                        <code>{item.id}</code> · {item.reference}
                      </div>
                    </div>
                    <div className="btn-row">
                      <Link className="btn" to={`/t/${item.id}`}>
                        {t.openDetail}
                      </Link>
                      <a className="btn primary" href={url} target="_blank" rel="noreferrer">
                        {t.claimIssue}
                      </a>
                    </div>
                  </div>
                )
              })}
            </div>
          </section>
        )}

        <section className="track-section">
          <h2>{t.track1Title} ({track1_theorems.length})</h2>
          <div className="task-grid">
            {track1_theorems.map((item) => {
              const st = item.status === 'planned' ? 'planned' : 'ready'
              const meta = STATUS_META[st]
              const url = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-1`
              return (
                <div key={item.id} className="task-card">
                  <div>
                    <div style={{ display: 'flex', justifyContent: 'space-between', gap: 8, marginBottom: 6 }}>
                      <span className="badge" style={{ color: meta.color, background: meta.bg, borderColor: meta.border }}>
                        {meta[locale]}
                      </span>
                      <span className="task-meta">{item.difficulty}</span>
                    </div>
                    <h4>{locale === 'zh' ? item.title_zh : item.title_en}</h4>
                    <div className="task-meta" style={{ marginTop: 4 }}>
                      <code>{item.id}</code> · {item.reference}
                    </div>
                  </div>
                  <div className="btn-row">
                    <Link className="btn" to={`/t/${item.id}`}>
                      {t.openDetail}
                    </Link>
                    <a className="btn primary" href={url} target="_blank" rel="noreferrer">
                      {t.claimIssue}
                    </a>
                  </div>
                </div>
              )
            })}
          </div>
        </section>

        {optCandidates.length > 0 && (
          <section className="track-section">
            <h2>{t.trackOptTitle} ({optCandidates.length})</h2>
            <p className="task-meta" style={{ margin: '-6px 0 12px', fontSize: 13 }}>
              {t.trackOptSubtitle}
            </p>
            <div className="task-grid">
              {optCandidates.map((item) => {
                const url = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#proof-optimization`
                return (
                  <div key={item.id} className="task-card">
                    <div>
                      <div style={{ display: 'flex', justifyContent: 'space-between', gap: 8, marginBottom: 6 }}>
                        <span className="badge" style={{ color: '#9a3412', background: '#ffedd5', borderColor: '#fdba74' }}>
                          {optReasonLabel(item.reason)}
                        </span>
                        <span className="task-meta">
                          {item.isNeutral ? t.metricNeutralShort : t.metricEuclideanShort}
                        </span>
                      </div>
                      <h4>{locale === 'zh' ? item.title_zh : item.title_en}</h4>
                      <div className="task-meta" style={{ marginTop: 4 }}>
                        <code>{item.id}</code>
                      </div>
                      <div className="opt-metrics-row">
                        <Tooltip
                          title={
                            locale === 'zh'
                              ? `当前证明含 ${item.proofSteps} 条推理步、${item.auxConstructions} 个辅助构造（越少越简洁）`
                              : `${item.proofSteps} DSL steps and ${item.auxConstructions} auxiliary constructions (lower is cleaner)`
                          }
                        >
                          <span className="opt-chip">
                            {t.metricSteps}: <strong>{item.proofSteps}/{item.auxConstructions}</strong>
                          </span>
                        </Tooltip>
                        <Tooltip
                          title={
                            locale === 'zh'
                              ? `从公理到本定理的最长依赖路径长度为 ${item.depth}（越浅越好）`
                              : `Longest dependency chain from axioms is ${item.depth} (shallower is better)`
                          }
                        >
                          <span className="opt-chip">
                            {t.metricDepth}: <strong>{item.depth}</strong>
                          </span>
                        </Tooltip>
                        <Tooltip
                          title={
                            locale === 'zh'
                              ? `全库有 ${item.futureLightCone} 个下游节点依赖本定理（优化收益高）`
                              : `${item.futureLightCone} downstream nodes depend on this theorem (high optimization leverage)`
                          }
                        >
                          <span className="opt-chip" style={{ color: '#0f766e', borderColor: '#99f6e4', background: '#f0fdfa' }}>
                            {t.metricFutureCone}: <strong>{item.futureLightCone}</strong>
                          </span>
                        </Tooltip>
                        <Tooltip
                          title={
                            locale === 'zh'
                              ? `传递依赖 ${item.implicitDeps} 条隐式图示原语（越少综合纯度越高）`
                              : `Transitively uses ${item.implicitDeps} implicit diagrammatic lemmas (lower is purer)`
                          }
                        >
                          <span
                            className="opt-chip"
                            style={
                              item.implicitDeps === 0
                                ? { color: '#15803d', borderColor: '#bbf7d0', background: '#f0fdf4' }
                                : { color: '#b45309', borderColor: '#fde68a', background: '#fffbeb' }
                            }
                          >
                            {t.metricImplicit}: <strong>{item.implicitDeps}</strong>
                          </span>
                        </Tooltip>
                      </div>
                    </div>
                    <div className="btn-row">
                      <Link className="btn" to={`/t/${item.id}`}>
                        {t.openDetail}
                      </Link>
                      <a className="btn primary" href={url} target="_blank" rel="noreferrer">
                        {t.improveProofBtn}
                      </a>
                    </div>
                  </div>
                )
              })}
            </div>
          </section>
        )}

        <section className="track-section">
          <h2>{t.track3Title}</h2>
          <div className="task-grid" style={{ marginBottom: 14 }}>
            {track3_axioms.model_soundness.map((m) => {
              const isDone = m.status === 'done'
              const isMathlib = m.id === 'mathlib4_zero_axiom_bridge'
              const url = isDone
                ? `${data.repoUrl}/blob/main/${isMathlib ? 'lean/GeoLib/Mathlib/Theorems.lean' : 'lean/GeoLib/Model/R2.lean'}`
                : `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-3`
              return (
                <div key={m.id} className="task-card">
                  <div>
                    <span
                      className="badge"
                      style={
                        isDone
                          ? { color: '#15803d', background: '#dcfce7', borderColor: '#16a34a' }
                          : { color: '#6d28d9', background: '#ede9fe', borderColor: '#7c3aed' }
                      }
                    >
                      {isDone ? (isMathlib ? t.mathlibVerifiedBadge : t.modelVerifiedBadge) : 'ℝ×ℝ Model'}
                    </span>
                    <h4 style={{ marginTop: 6 }}>{locale === 'zh' ? m.title_zh : m.title_en}</h4>
                  </div>
                  <div className="btn-row">
                    <a className={isDone ? 'btn' : 'btn primary'} href={url} target="_blank" rel="noreferrer">
                      {isDone ? (isMathlib ? t.viewMathlibSource : t.viewModelSource) : t.claimIssue}
                    </a>
                  </div>
                </div>
              )
            })}
          </div>
          <div className="task-grid">
            {track3_axioms.builtin_batches.length === 0 ? (
              <div className="task-card">
                <div>
                  <span className="badge" style={{ color: '#15803d', background: '#dcfce7', borderColor: '#16a34a' }}>
                    {t.track3ADoneBadge}
                  </span>
                  <h4 style={{ marginTop: 6 }}>{t.track3ADoneTitle}</h4>
                  <div className="task-meta" style={{ marginTop: 4 }}>
                    {t.track3ADoneDesc}
                  </div>
                </div>
                <div className="btn-row">
                  <a
                    className="btn"
                    href={`${data.repoUrl}/blob/main/lean/GeoLib/Builtins.lean`}
                    target="_blank"
                    rel="noreferrer"
                  >
                    {t.viewBuiltinsSource}
                  </a>
                </div>
              </div>
            ) : (
              track3_axioms.builtin_batches.map((b) => {
                const url = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-3`
                return (
                  <div key={b.id} className="task-card">
                    <div>
                      <span className="badge" style={{ color: '#0f766e', background: '#ccfbf1', borderColor: '#0d9488' }}>
                        {b.count} axioms
                      </span>
                      <h4 style={{ marginTop: 6 }}>{b.domain}</h4>
                      <div className="task-meta" style={{ marginTop: 4 }}>
                        {b.axioms.slice(0, 5).join(', ')}{b.axioms.length > 5 ? ` … (+${b.axioms.length - 5})` : ''}
                      </div>
                    </div>
                    <div className="btn-row">
                      <a className="btn" href={url} target="_blank" rel="noreferrer">
                        {t.claimIssue}
                      </a>
                    </div>
                  </div>
                )
              })
            )}
          </div>
        </section>

        {implicitTasks.length > 0 && (
          <section className="track-section">
            <h2>{t.track2Title} ({implicitTasks.length}/{implicitTasks.length})</h2>
            <p className="task-meta" style={{ margin: '-6px 0 12px', fontSize: 13 }}>
              {t.track2Subtitle}
            </p>
            <div className="task-grid">
              {implicitTasks.map((item) => (
                <div key={item.id} className="task-card">
                  <div>
                    <div style={{ display: 'flex', justifyContent: 'space-between', flexWrap: 'wrap', gap: 6, marginBottom: 6 }}>
                      <span className="badge" style={{ color: '#0369a1', background: '#e0f2fe', borderColor: '#0284c7' }}>
                        {t.tierMathlibBacked}
                      </span>
                      <span className="badge" style={{ color: '#92400e', background: '#fef3c7', borderColor: '#fcd34d' }}>
                        {t.implicitRoleBadge}
                      </span>
                    </div>
                    <h4>{locale === 'zh' ? item.title_zh : item.title_en}</h4>
                    <div className="task-meta" style={{ marginTop: 4 }}>
                      <code>{item.id}</code> · {t.unlocksBadge} {item.unlocksCount}
                    </div>
                  </div>
                  <div className="btn-row">
                    <Link className="btn" to={`/t/${item.id}`}>
                      {t.openDetail}
                    </Link>
                  </div>
                </div>
              ))}
            </div>
          </section>
        )}
      </div>
    </div>
  )
}
