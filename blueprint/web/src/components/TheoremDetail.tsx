import { Fragment, useCallback, useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { Link, useParams } from 'react-router-dom'
import { Switch } from 'antd'
import { STATUS_META, UI } from '../i18n'
import type { BlueprintData, FlowData, Locale } from '../types'
import TwoColumnProof from '../detail/TwoColumnProof'
import ProofTree from '../detail/proof-tree/ProofTree'
import { SelectionProvider } from '../detail/selection'
import {
  HIGHLIGHT_CLEAR_DELAY_MS,
  resolveAnchorStepId,
  resolvePartBeats,
  type GeoLinePartMeta,
  type GeoTimelineEntry,
} from '../detail/embedSync'
import { countImplicitSteps, filterFlowImplicit, getImplicitRules } from '../detail/filterImplicit'

const LEAN_REF_RE = /(@?GeoLib\.Proofs\.proof_([A-Za-z0-9_]+)|\bproof_([A-Za-z0-9_]+)\b|GeoLib\.Statements\.([A-Za-z0-9_]+)|\binstCoreAxiomsE2\b|\binstEuclidGeomAxiomsE2\b)/g

function renderLinkedLeanCode(
  code: string,
  knownNodeIds: Set<string>,
  currentId: string,
  repoUrl: string,
  onJumpToProof?: () => void,
): ReactNode[] {
  const out: ReactNode[] = []
  let last = 0
  let match: RegExpExecArray | null
  LEAN_REF_RE.lastIndex = 0
  let keyIdx = 0
  while ((match = LEAN_REF_RE.exec(code)) !== null) {
    if (match.index > last) {
      out.push(<Fragment key={`t-${keyIdx++}`}>{code.slice(last, match.index)}</Fragment>)
    }
    const full = match[0]
    const rawId = match[2] || match[3] || match[4]
    if (full === 'instCoreAxiomsE2' || full === 'instEuclidGeomAxiomsE2') {
      const file = full === 'instCoreAxiomsE2' ? 'lean/GeoLib/Mathlib/CoreAxioms.lean' : 'lean/GeoLib/Mathlib.lean'
      out.push(
        <a
          key={`a-${keyIdx++}`}
          href={`${repoUrl}/blob/main/${file}`}
          target="_blank"
          rel="noreferrer"
          style={{ color: '#2563eb', textDecoration: 'underline', textUnderlineOffset: 2 }}
          title={file}
        >
          {full}
        </a>,
      )
    } else if (rawId) {
      const targetId = knownNodeIds.has(rawId) ? rawId : rawId.replace(/_c\d+$/, '')
      if (targetId === currentId && onJumpToProof) {
        out.push(
          <a
            key={`s-${keyIdx++}`}
            href="#lean-proof-section"
            onClick={(e) => {
              e.preventDefault()
              onJumpToProof()
            }}
            style={{ color: '#0f766e', textDecoration: 'underline', textUnderlineOffset: 2 }}
          >
            {full}
          </a>,
        )
      } else if (targetId !== currentId && knownNodeIds.has(targetId)) {
        out.push(
          <Link
            key={`l-${keyIdx++}`}
            to={`/t/${targetId}`}
            style={{ color: '#2563eb', textDecoration: 'underline', textUnderlineOffset: 2 }}
          >
            {full}
          </Link>,
        )
      } else {
        out.push(<Fragment key={`p-${keyIdx++}`}>{full}</Fragment>)
      }
    } else {
      out.push(<Fragment key={`p-${keyIdx++}`}>{full}</Fragment>)
    }
    last = match.index + full.length
  }
  if (last < code.length) {
    out.push(<Fragment key={`t-${keyIdx++}`}>{code.slice(last)}</Fragment>)
  }
  return out
}

interface Props {
  data: BlueprintData
  locale: Locale
  embedAvailableIds: Set<string>
}

export function TheoremDetail({ data, locale, embedAvailableIds }: Props) {
  const { id = '' } = useParams()
  const t = UI[locale]
  const iframeRef = useRef<HTMLIFrameElement | null>(null)
  const leanProofRef = useRef<HTMLDivElement | null>(null)

  const node = useMemo(() => data.nodes.find((n) => n.id === id), [data.nodes, id])
  const knownNodeIds = useMemo(() => new Set(data.nodes.map((n) => n.id)), [data.nodes])
  const implicitRules = useMemo(() => getImplicitRules(data), [data])

  const [rawFlow, setRawFlow] = useState<FlowData | null>(null)
  const [flowSettled, setFlowSettled] = useState(false)
  const [tab, setTab] = useState<'twoCol' | 'tree' | 'thm' | 'lean' | 'deps'>('twoCol')
  const [hideImplicit, setHideImplicit] = useState(true)
  const [copiedKey, setCopiedKey] = useState<string | null>(null)
  const [embedReady, setEmbedReady] = useState(false)
  const [embedSynced, setEmbedSynced] = useState(false)
  const embedSyncedRef = useRef(false)
  const pendingStepRef = useRef<string | null>(null)
  const [embedStepIds, setEmbedStepIds] = useState<string[]>([])
  const [resolvedStepParts, setResolvedStepParts] = useState<Record<string, GeoLinePartMeta>>({})
  const rawStepPartsRef = useRef<Record<string, GeoLinePartMeta>>({})
  const [stageSync, setStageSync] = useState<{ stepId: string | null; seq: number }>({ stepId: null, seq: 0 })
  const [activeBeat, setActiveBeat] = useState<number | null>(null)
  const [isPlaying, setIsPlaying] = useState(false)
  const beatTimersRef = useRef<number[]>([])
  const beatClearTimerRef = useRef<number | null>(null)

  const clearBeatTimers = useCallback(() => {
    beatTimersRef.current.forEach((t) => window.clearTimeout(t))
    beatTimersRef.current = []
    if (beatClearTimerRef.current !== null) {
      window.clearTimeout(beatClearTimerRef.current)
      beatClearTimerRef.current = null
    }
  }, [])

  useEffect(() => {
    setRawFlow(null)
    setEmbedReady(false)
    setEmbedSynced(false)
    embedSyncedRef.current = false
    pendingStepRef.current = null
    setEmbedStepIds([])
    rawStepPartsRef.current = {}
    setResolvedStepParts({})
    setStageSync({ stepId: null, seq: 0 })
    setActiveBeat(null)
    setIsPlaying(false)
    clearBeatTimers()
    if (!node?.hasProof) {
      setFlowSettled(true)
      setTab(node?.thmSource ? 'thm' : 'lean')
      return
    }
    setFlowSettled(false)
    setTab('twoCol')
    fetch(`/data/flow/${locale}/${node.id}.json`)
      .then((r) => (r.ok ? r.json() : null))
      .then((d) => setRawFlow(d))
      .catch(() => setRawFlow(null))
      .finally(() => setFlowSettled(true))
  }, [locale, node, clearBeatTimers])

  useEffect(() => () => clearBeatTimers(), [clearBeatTimers])

  useEffect(() => {
    let embedOrigin: string | null = null
    try {
      embedOrigin = new URL(data.embedBaseUrl).origin
    } catch {
      embedOrigin = null
    }

    const onMsg = (evt: MessageEvent) => {
      if (embedOrigin && evt.origin !== embedOrigin) return
      const win = iframeRef.current?.contentWindow
      if (win && evt.source !== win) return
      const msg = evt.data as Record<string, unknown> | null
      if (!msg || typeof msg !== 'object') return

      if (msg.type === 'omath-geo:ready') {
        setEmbedReady(true)
        setEmbedSynced(true)
        embedSyncedRef.current = true
        const stepIds = Array.isArray(msg.stepIds)
          ? msg.stepIds.filter((x): x is string => typeof x === 'string')
          : []
        setEmbedStepIds(stepIds)
        const parts =
          msg.stepParts && typeof msg.stepParts === 'object'
            ? (msg.stepParts as Record<string, GeoLinePartMeta>)
            : {}
        rawStepPartsRef.current = parts
        setResolvedStepParts(parts)
        setIsPlaying(Boolean(msg.playing))
        if (pendingStepRef.current) {
          const queued = pendingStepRef.current
          pendingStepRef.current = null
          const targetStepId = resolveAnchorStepId(rawFlow, stepIds, queued)
          if (targetStepId) {
            const caseId = rawFlow?.rows.find((r) => r.id === queued)?.case_id
            iframeRef.current?.contentWindow?.postMessage(
              { type: 'omath-geo:focus-step', stepId: targetStepId, ...(caseId ? { caseId } : {}) },
              embedOrigin ?? '*',
            )
          }
        } else if (typeof msg.stepId === 'string' && msg.stepId) {
          setStageSync((prev) => ({ stepId: msg.stepId as string, seq: prev.seq + 1 }))
        }
        return
      }

      if (msg.type === 'omath-geo:step-change') {
        if (typeof msg.stepId === 'string' && msg.stepId) {
          setStageSync((prev) => ({ stepId: msg.stepId as string, seq: prev.seq + 1 }))
        }
        return
      }

      if (msg.type === 'omath-geo:play-state') {
        setIsPlaying(Boolean(msg.playing))
        if (Array.isArray(msg.stepIds)) {
          setEmbedStepIds(msg.stepIds.filter((x): x is string => typeof x === 'string'))
        }
        if (msg.phase === 'start' && typeof msg.stepId === 'string' && msg.stepId) {
          clearBeatTimers()
          setActiveBeat(null)
          const stepId = msg.stepId
          const meta = rawStepPartsRef.current[stepId]
          if (meta) {
            const timeline = Array.isArray(msg.timeline) ? (msg.timeline as GeoTimelineEntry[]) : []
            const resolved = resolvePartBeats(meta, timeline)
            setResolvedStepParts((prev) => ({ ...prev, [stepId]: { ...meta, ...resolved } }))
            beatTimersRef.current = resolved.beatMs.map((ms, k) =>
              window.setTimeout(() => setActiveBeat(k), ms),
            )
          }
        } else if (msg.phase === 'complete') {
          if (beatClearTimerRef.current !== null) window.clearTimeout(beatClearTimerRef.current)
          beatClearTimerRef.current = window.setTimeout(
            () => setActiveBeat(null),
            HIGHLIGHT_CLEAR_DELAY_MS,
          )
        }
      }
    }
    window.addEventListener('message', onMsg)
    return () => window.removeEventListener('message', onMsg)
  }, [data.embedBaseUrl, rawFlow, clearBeatTimers])

  const initialEmbedStep = useMemo(() => {
    if (!rawFlow?.rows?.length) return undefined
    const setupRows = rawFlow.rows.filter((r) => r.kind === 'construct' || r.kind === 'figure')
    if (setupRows.length > 0) return setupRows[setupRows.length - 1].id
    const firstStep = rawFlow.rows.find((r) => r.kind === 'step')
    return firstStep?.id
  }, [rawFlow])

  const implicitCount = useMemo(() => countImplicitSteps(rawFlow, implicitRules), [rawFlow, implicitRules])
  const flow = useMemo(() => {
    if (!rawFlow) return null
    return hideImplicit ? filterFlowImplicit(rawFlow, implicitRules) : rawFlow
  }, [rawFlow, hideImplicit, implicitRules])

  const hasEmbed = !!node && embedAvailableIds.has(node.id)
  useEffect(() => {
    if (!hasEmbed || !flowSettled || embedReady) return
    const timer = setTimeout(() => setEmbedReady(true), 5000)
    return () => clearTimeout(timer)
  }, [hasEmbed, flowSettled, embedReady])
  const embedTargetOrigin = useMemo(() => {
    try {
      return new URL(data.embedBaseUrl).origin
    } catch {
      return data.embedBaseUrl
    }
  }, [data.embedBaseUrl])

  const handleSelectStep = useCallback(
    (stepId: string | null) => {
      if (!hasEmbed || !stepId) return
      if (!embedSyncedRef.current) {
        pendingStepRef.current = stepId
        return
      }
      const targetStepId = resolveAnchorStepId(flow, embedStepIds, stepId)
      if (!targetStepId) return
      const caseId = flow?.rows.find((r) => r.id === stepId)?.case_id
      iframeRef.current?.contentWindow?.postMessage(
        { type: 'omath-geo:focus-step', stepId: targetStepId, ...(caseId ? { caseId } : {}) },
        embedTargetOrigin,
      )
    },
    [hasEmbed, flow, embedStepIds, embedTargetOrigin],
  )

  const handleHoverObjs = useCallback(
    (objs: string[] | null) => {
      if (!hasEmbed) return
      iframeRef.current?.contentWindow?.postMessage(
        { type: 'omath-geo:highlight', objs },
        embedTargetOrigin,
      )
    },
    [hasEmbed, embedTargetOrigin],
  )

  if (!node) {
    return (
      <div className="page-scroll">
        <div className="container">
          <Link to="/graph">{t.backHome}</Link>
          <h2>Not found: {id}</h2>
        </div>
      </div>
    )
  }

  const meta = STATUS_META[node.status]
  const embedUrl = `${data.embedBaseUrl}/${locale}/geo/${node.id}/embed${initialEmbedStep ? `?step=${encodeURIComponent(initialEmbedStep)}` : ''}`
  const claimUrl = `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md${node.set === 'implicit' ? '#track-2' : '#track-1'}`

  const copyText = (key: string, text: string) => {
    navigator.clipboard.writeText(text).then(() => {
      setCopiedKey(key)
      setTimeout(() => setCopiedKey(null), 1500)
    })
  }

  return (
    <div className="detail-shell">
      {hasEmbed && (
        <div className="detail-embed" style={{ position: 'relative' }}>
          {!embedReady && (
            <div
              style={{
                position: 'absolute',
                inset: 0,
                display: 'flex',
                alignItems: 'center',
                justifyContent: 'center',
                background: '#f8fafc',
                color: '#64748b',
                fontSize: 13,
                pointerEvents: 'none',
                zIndex: 2,
              }}
            >
              {locale === 'zh' ? '正在加载交互几何画布…' : 'Loading interactive geometry canvas…'}
            </div>
          )}
          {embedReady && !embedSynced && (
            <div
              style={{
                position: 'absolute',
                bottom: 10,
                left: 10,
                padding: '3px 8px',
                borderRadius: 999,
                background: 'rgba(15, 23, 42, 0.72)',
                color: '#f8fafc',
                fontSize: 11,
                pointerEvents: 'none',
                zIndex: 3,
              }}
            >
              {locale === 'zh' ? '等待画布就绪联动…' : 'Syncing canvas…'}
            </div>
          )}
          {flowSettled && (
            <iframe
              ref={iframeRef}
              src={embedUrl}
              title={node[locale].name}
              allow="clipboard-write"
              onLoad={() => setTimeout(() => setEmbedReady(true), 1200)}
            />
          )}
        </div>
      )}

      <div className="detail-main">
        <div className="detail-header">
          <div style={{ display: 'flex', alignItems: 'center', gap: 8, flexWrap: 'wrap' }}>
            <Link to="/graph">{t.backHome}</Link>
            <span className="badge" style={{ color: meta.color, background: meta.bg, borderColor: meta.border }}>
              {meta[locale]}
            </span>
            {node.kind === 'theorem' && node.isNeutral !== undefined && (
              <span
                className="badge"
                style={{
                  color: node.isNeutral ? '#0369a1' : '#7c3aed',
                  background: node.isNeutral ? '#e0f2fe' : '#f3e8ff',
                  borderColor: node.isNeutral ? '#38bdf8' : '#c084fc',
                }}
              >
                {node.isNeutral ? t.neutralBadge : t.euclideanBadge}
              </span>
            )}
            {node.depth !== undefined && (
              <span className="badge" style={{ color: '#475569', background: '#f1f5f9', borderColor: '#cbd5e1' }}>
                {t.depthBadge} {node.depth}
              </span>
            )}
            {node.unlocksCount !== undefined && node.unlocksCount > 0 && (
              <span className="badge" style={{ color: '#0f766e', background: '#ccfbf1', borderColor: '#5eead4' }}>
                {t.unlocksBadge} {node.unlocksCount}
              </span>
            )}
            {node.machineCodeSteps !== undefined && node.machineCodeSteps > 0 && (
              <span className="badge" style={{ color: '#92400e', background: '#fef3c7', borderColor: '#fcd34d' }}>
                {t.mcStepsBadge}: {node.machineCodeSteps}
              </span>
            )}
            {node.verificationTier === 'mathlib_proved' && (
              <span className="badge" style={{ color: '#166534', background: '#dcfce7', borderColor: '#86efac' }}>
                {t.tierMathlibProved}
              </span>
            )}
            {node.verificationTier === 'mathlib_backed' && (
              <span className="badge" style={{ color: '#1d4ed8', background: '#dbeafe', borderColor: '#93c5fd' }}>
                {t.tierMathlibBacked}
              </span>
            )}
            {node.verificationTier === 'open_conjecture' && (
              <span className="badge" style={{ color: '#9a3412', background: '#ffedd5', borderColor: '#fdba74' }}>
                {t.tierOpenConjecture}
              </span>
            )}
            {node.modelVerified && node.verificationTier !== 'mathlib_proved' && node.verificationTier !== 'mathlib_backed' && (
              <span className="badge" style={{ color: '#1d4ed8', background: '#dbeafe', borderColor: '#93c5fd' }}>
                {t.modelVerifiedBadge}
              </span>
            )}
            <code style={{ fontSize: 12, color: '#64748b' }}>{node.id}</code>
          </div>
          <h2>{node[locale].name}</h2>
          {node[locale].statement && (
            <pre style={{ whiteSpace: 'pre-wrap', fontFamily: 'inherit', fontSize: 13, margin: '8px 0 0', color: '#334155' }}>
              {node[locale].statement}
            </pre>
          )}
        </div>

        <div className="detail-tabs">
          <div className="tab-group">
            {node.hasProof && (
              <>
                <button className={`chip ${tab === 'twoCol' ? 'active' : ''}`} onClick={() => setTab('twoCol')}>
                  {t.tabTwoCol}
                </button>
                <button className={`chip ${tab === 'tree' ? 'active' : ''}`} onClick={() => setTab('tree')}>
                  {t.tabTree}
                </button>
              </>
            )}
            {node.thmSource && (
              <button className={`chip ${tab === 'thm' ? 'active' : ''}`} onClick={() => setTab('thm')}>
                {t.tabThm}
              </button>
            )}
            <button className={`chip ${tab === 'lean' ? 'active' : ''}`} onClick={() => setTab('lean')}>
              {t.tabLean}
            </button>
            <button className={`chip ${tab === 'deps' ? 'active' : ''}`} onClick={() => setTab('deps')}>
              {t.tabDeps} ({node.deps.length + node.usedBy.length})
            </button>
          </div>
          {node.hasProof && implicitCount > 0 && (tab === 'twoCol' || tab === 'tree') && (
            <label style={{ display: 'inline-flex', alignItems: 'center', gap: 6, fontSize: 12, color: '#475569' }}>
              <Switch size="small" checked={hideImplicit} onChange={setHideImplicit} />
              <span>
                {hideImplicit ? t.hideImplicit : t.showImplicit} ({implicitCount})
              </span>
            </label>
          )}
        </div>

        <div className="detail-body">
          {!node.leanVerified && !node.hasProof && node.kind === 'theorem' && (
            <div className="claim-banner">
              <strong>{t.noProofYet}</strong>
              <p style={{ margin: '6px 0 10px', fontSize: 13 }}>{t.claimBannerBody}</p>
              <a className="btn primary" href={claimUrl} target="_blank" rel="noreferrer">
                {t.claimIssue}
              </a>
            </div>
          )}

          {flow && (tab === 'twoCol' || tab === 'tree') && (
            <SelectionProvider
              key={`${node.id}-${locale}-${hideImplicit}`}
              flow={flow}
              onSelectStep={handleSelectStep}
              stageSync={stageSync}
              stepParts={resolvedStepParts}
              activeBeat={activeBeat}
              isPlaying={isPlaying}
              onHoverObjs={handleHoverObjs}
            >
              {tab === 'twoCol' && (
                <TwoColumnProof flow={flow} locale={locale} knownNodeIds={knownNodeIds} />
              )}
              {tab === 'tree' && <ProofTree flow={flow} locale={locale} />}
            </SelectionProvider>
          )}

          {tab === 'thm' && node.thmSource && (
            <div>
              <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                <strong>{t.thmHeader}</strong>
                <button className="chip" onClick={() => copyText('thm', node.thmSource || '')}>
                  {copiedKey === 'thm' ? t.copied : t.copyCode}
                </button>
              </div>
              <pre className="code-block">{node.thmSource}</pre>
            </div>
          )}

          {tab === 'lean' && (
            <div>
              {node.mathlibTheorem && (
                <>
                  <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                    <strong>{t.mathlibTheoremHeader}</strong>
                    <button className="chip" onClick={() => copyText('mathlib', node.mathlibTheorem || '')}>
                      {copiedKey === 'mathlib' ? t.copied : t.copyCode}
                    </button>
                  </div>
                  <pre className="code-block">
                    {renderLinkedLeanCode(node.mathlibTheorem, knownNodeIds, node.id, data.repoUrl, () =>
                      leanProofRef.current?.scrollIntoView({ behavior: 'smooth', block: 'start' }),
                    )}
                  </pre>
                </>
              )}
              {node.leanStatement && !node.leanProof && (
                <>
                  <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginTop: node.mathlibTheorem ? 12 : 0 }}>
                    <strong>{t.leanStmtHeader}</strong>
                    <button className="chip" onClick={() => copyText('stmt', node.leanStatement)}>
                      {copiedKey === 'stmt' ? t.copied : t.copyCode}
                    </button>
                  </div>
                  <pre className="code-block">{node.leanStatement}</pre>
                </>
              )}
              {node.leanProof && (
                <div id="lean-proof-section" ref={leanProofRef} style={{ marginTop: node.mathlibTheorem ? 12 : 0 }}>
                  <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                    <strong>{t.leanProofHeader}</strong>
                    <button className="chip" onClick={() => copyText('proof', node.leanProof)}>
                      {copiedKey === 'proof' ? t.copied : t.copyCode}
                    </button>
                  </div>
                  <pre className="code-block">
                    {renderLinkedLeanCode(node.leanProof, knownNodeIds, node.id, data.repoUrl)}
                  </pre>
                </div>
              )}
              {(node.mathlibTheorem || node.leanProof) && (() => {
                const targetMod = node.mathlibTheorem ? 'GeoLib.Mathlib.Theorems' : 'GeoLib.Proofs'
                const targetSym = node.mathlibTheorem
                  ? `GeoLib.Mathlib.Theorems.${node.id}`
                  : `GeoLib.Proofs.proof_${node.id}`
                const verifyCmd = [
                  '# 1. Install Lean 4 toolchain manager (elan), if not installed',
                  'curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y',
                  '',
                  '# 2. Clone OMathGeo & download prebuilt Mathlib4 cache',
                  `git clone ${data.repoUrl}.git`,
                  'cd omath-geo/lean',
                  `lake exe cache get && lake build ${targetMod}`,
                  '',
                  `# 3. Independently check ${node.id} and print its axioms in Lean 4 kernel`,
                  "lake env lean --stdin <<'EOF'",
                  `import ${targetMod}`,
                  `#check @${targetSym}`,
                  `#print axioms ${targetSym}`,
                  'EOF',
                ].join('\n')
                const requireSnippet = [
                  'require GeoLib from git',
                  `  "${data.repoUrl}.git" @ "main" / "lean"`,
                ].join('\n')
                return (
                  <div style={{ marginTop: 16, paddingTop: 12, borderTop: '1px solid #e2e8f0' }}>
                    <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center' }}>
                      <strong>{t.verifyLocallyHeader}</strong>
                      <button className="chip" onClick={() => copyText('verify', verifyCmd)}>
                        {copiedKey === 'verify' ? t.copied : t.copyCode}
                      </button>
                    </div>
                    <p style={{ margin: '6px 0 8px', fontSize: 12, color: '#475569' }}>
                      {t.verifyLocallyDesc}
                    </p>
                    <pre className="code-block">{verifyCmd}</pre>
                    <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginTop: 10 }}>
                      <span style={{ fontSize: 12, color: '#475569' }}>{t.requirePkgLabel}</span>
                      <button className="chip" onClick={() => copyText('require', requireSnippet)}>
                        {copiedKey === 'require' ? t.copied : t.copyCode}
                      </button>
                    </div>
                    <pre className="code-block">{requireSnippet}</pre>
                  </div>
                )
              })()}
            </div>
          )}

          {tab === 'deps' && (
            <div>
              <div style={{ marginBottom: 14 }}>
                <strong style={{ fontSize: 13 }}>
                  {t.upstream} ({node.deps.length})
                </strong>
                <div className="dep-pills">
                  {node.deps.map((d) => (
                    <Link key={d} className="chip" to={`/t/${d}`}>
                      {d}
                    </Link>
                  ))}
                </div>
              </div>
              <div>
                <strong style={{ fontSize: 13 }}>
                  {t.downstream} ({node.usedBy.length})
                </strong>
                <div className="dep-pills">
                  {node.usedBy.map((d) => (
                    <Link key={d} className="chip" to={`/t/${d}`}>
                      {d}
                    </Link>
                  ))}
                </div>
              </div>
            </div>
          )}
        </div>
      </div>
    </div>
  )
}
