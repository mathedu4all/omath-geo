import { Link } from 'react-router-dom'
import { STATUS_META, UI } from '../i18n'
import type { BlueprintData, Locale } from '../types'

interface Props {
  data: BlueprintData
  locale: Locale
}

export function TracksView({ data, locale }: Props) {
  const t = UI[locale]
  const { track1_theorems, track3_axioms } = data.tracks
  const implicitTasks = data.tracks.implicit_tasks ?? []

  return (
    <div className="page-scroll">
      <div className="container">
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

        <section className="track-section">
          <h2>{t.track2Title} ({implicitTasks.length})</h2>
          <div className="task-grid">
            {implicitTasks.map((item) => {
              const url = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-2`
              return (
                <div key={item.id} className="task-card">
                  <div>
                    <div style={{ display: 'flex', justifyContent: 'space-between', gap: 8, marginBottom: 6 }}>
                      <span className="badge" style={{ color: '#0f766e', background: '#ccfbf1', borderColor: '#0d9488' }}>
                        {t.unlocksBadge} {item.unlocksCount}
                      </span>
                      <span className="task-meta">{t.depthBadge} {item.depth}</span>
                    </div>
                    <h4>{locale === 'zh' ? item.title_zh : item.title_en}</h4>
                    <div className="task-meta" style={{ marginTop: 4 }}>
                      <code>{item.id}</code>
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

        <section className="track-section">
          <h2>{t.track3Title}</h2>
          <div className="task-grid" style={{ marginBottom: 14 }}>
            {track3_axioms.model_soundness.map((m) => {
              const isDone = m.status === 'done'
              const url = isDone
                ? `${data.repoUrl}/blob/main/lean/GeoLib/Model/R2.lean`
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
                      {isDone ? t.modelVerifiedBadge : 'ℝ×ℝ Model'}
                    </span>
                    <h4 style={{ marginTop: 6 }}>{locale === 'zh' ? m.title_zh : m.title_en}</h4>
                  </div>
                  <div className="btn-row">
                    <a className={isDone ? 'btn' : 'btn primary'} href={url} target="_blank" rel="noreferrer">
                      {isDone ? t.viewModelSource : t.claimIssue}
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
      </div>
    </div>
  )
}
