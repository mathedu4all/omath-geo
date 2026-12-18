import { Fragment, useCallback, useEffect, useMemo, useRef, useState, type ReactNode } from 'react'
import { Link, useParams } from 'react-router-dom'
import { Switch, Tooltip } from 'antd'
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
  const nodeById = useMemo(() => new Map(data.nodes.map((n) => [n.id, n])), [data.nodes])
  const knownNodeIds = useMemo(() => new Set(data.nodes.map((n) => n.id)), [data.nodes])
  const implicitRules = useMemo(() => getImplicitRules(data), [data])

  const [rawFlow, setRawFlow] = useState<FlowData | null>(null)
  const [flowSettled, setFlowSettled] = useState(false)
  const [isNarrow, setIsNarrow] = useState<boolean>(() =>
    typeof window !== 'undefined' ? window.matchMedia('(max-width: 1024px)').matches : false,
  )
  const [tab, setTab] = useState<'canvas' | 'twoCol' | 'tree' | 'thm' | 'lean' | 'deps'>('twoCol')
  const [hideImplicit, setHideImplicit] = useState(true)
  const [copiedKey, setCopiedKey] = useState<string | null>(null)
  const [canvasMounted, setCanvasMounted] = useState(false)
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
    const mq = window.matchMedia('(max-width: 1024px)')
    const onChange = (e: MediaQueryListEvent) => setIsNarrow(e.matches)
    setIsNarrow(mq.matches)
    mq.addEventListener('change', onChange)
    return () => mq.removeEventListener('change', onChange)
  }, [])

  useEffect(() => {
    if (!isNarrow && tab === 'canvas') {
      setTab(node?.hasProof ? 'twoCol' : node?.thmSource ? 'thm' : 'lean')
    }
  }, [isNarrow, tab, node])

  useEffect(() => {
    setRawFlow(null)
    setCanvasMounted(false)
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
    if (hasEmbed && (!isNarrow || tab === 'canvas')) {
      setCanvasMounted(true)
    }
  }, [hasEmbed, isNarrow, tab])

  useEffect(() => {
    if (!hasEmbed || !flowSettled || embedReady || (isNarrow && !canvasMounted)) return
    const timer = setTimeout(() => setEmbedReady(true), 5000)
    return () => clearTimeout(timer)
  }, [hasEmbed, flowSettled, embedReady, isNarrow, canvasMounted])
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

  const embedCanvasEl = (
    <div style={{ position: 'relative', flex: 1, minHeight: 0, display: 'flex' }}>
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
  )

  return (
    <div className="detail-shell">
      {hasEmbed && !isNarrow && (
        <div className="detail-embed">
          {embedCanvasEl}
        </div>
      )}

      <div className="detail-main">
        <div className="detail-header">
          <div style={{ display: 'flex', alignItems: 'center', gap: 8, flexWrap: 'wrap' }}>
            <Link to="/graph">{t.backHome}</Link>
            <span className="badge" style={{ color: meta.color, background: meta.bg, borderColor: meta.border }}>
              {meta[locale]}
            </span>
            {node.verificationTier === 'mathlib_proved' && (
              <span className="badge" style={{ color: '#166534', background: '#dcfce7', borderColor: '#86efac' }}>
                {t.tierMathlibProved}
              </span>
            )}
            {node.verificationTier === 'mathlib_backed' && node.status !== 'mathlib_backed' && (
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
            {node.isImplicit && (
              <Tooltip title={t.implicitRoleTooltip}>
                <span className="badge" style={{ color: '#92400e', background: '#fef3c7', borderColor: '#fcd34d', cursor: 'help' }}>
                  {t.implicitRoleBadge}
                </span>
              </Tooltip>
            )}
            {!node.hasProof && node.unlocksCount !== undefined && node.unlocksCount > 0 && (
              <span className="badge" style={{ color: '#0f766e', background: '#ccfbf1', borderColor: '#5eead4' }}>
                {t.unlocksBadge} {node.unlocksCount}
              </span>
            )}
            <code style={{ fontSize: 12, color: '#64748b' }}>{node.id}</code>
          </div>
          <h1>{node[locale].name}</h1>
          {node[locale].statement && (
            <pre style={{ whiteSpace: 'pre-wrap', fontFamily: 'inherit', fontSize: 13, margin: '8px 0 0', color: '#334155' }}>
              {node[locale].statement}
            </pre>
          )}
          {node.hasProof && (() => {
            const maxDepth = Math.max(1, data.summary.max_depth ?? 18)
            const verifiedTotal = Math.max(1, data.summary.verified_nodes || 183)
            const depthPct = Math.min(100, Math.round(((node.depth ?? 0) / maxDepth) * 100))
            const pastPct = Math.min(100, Math.round(((node.pastLightCone ?? 0) / Math.max(1, verifiedTotal * 0.45)) * 100))
            const futurePct = Math.min(100, Math.round(((node.unlocksCount ?? 0) / Math.max(1, verifiedTotal * 0.65)) * 100))
            const isZh = locale === 'zh'

            return (
              <div className="proof-metrics-bar">
                {node.isNeutral !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 340 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '几何层级与公理足迹（Axiom Footprint）' : 'Geometry Tier & Axiom Footprint'}
                        </div>
                        <div>
                          {isZh
                            ? node.isNeutral
                              ? '中性几何：整个证明链不依赖平行公设（P5），在双曲几何中同样成立。'
                              : '欧氏几何：证明链直接或间接依赖平行公设（P5）相关公理。'
                            : node.isNeutral
                              ? 'Neutral Geometry: proof does not use Euclid’s Parallel Postulate (P5); holds in hyperbolic geometry too.'
                              : 'Euclidean Geometry: proof transitively relies on Parallel Postulate (P5) axioms.'}
                        </div>
                        {node.axioms && node.axioms.length > 0 && (
                          <div style={{ marginTop: 6, opacity: 0.9 }}>
                            {isZh ? `依赖公理 (${node.axiomCount ?? node.axioms.length})：` : `Axioms (${node.axiomCount ?? node.axioms.length}): `}
                            <code>{node.axioms.join(', ')}</code>
                          </div>
                        )}
                        <div style={{ marginTop: 4, color: '#93c5fd' }}>
                          {isZh ? '越少越好；摆脱平行公设属于最高级改进。' : 'Lower is better; eliminating P5 is a Tier-1 improvement.'}
                        </div>
                      </div>
                    }
                  >
                    <div
                      className="metric-pill"
                      style={{
                        background: node.isNeutral ? '#f0f9ff' : '#faf5ff',
                        borderColor: node.isNeutral ? '#bae6fd' : '#e9d5ff',
                      }}
                    >
                      <div className="metric-top">
                        <span className="metric-label">{t.metricGeometry}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div className="metric-val" style={{ color: node.isNeutral ? '#0369a1' : '#7c3aed' }}>
                        {node.isNeutral ? t.metricNeutralShort : t.metricEuclideanShort}
                        {node.axiomCount !== undefined && (
                          <span className="metric-sub"> · {node.axiomCount} {t.metricAxioms}</span>
                        )}
                      </div>
                    </div>
                  </Tooltip>
                )}

                {node.proofSteps !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 340 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '证明长度与展开成本（Local vs Machine Code）' : 'Proof Length & Axiom Expansion Cost'}
                        </div>
                        <div>
                          {isZh
                            ? `当前证明含 ${node.proofSteps} 条推理步、${node.auxConstructions ?? 0} 个辅助构造、直接引用 ${node.directRefs ?? 0} 条规则。`
                            : `${node.proofSteps} DSL steps, ${node.auxConstructions ?? 0} auxiliary constructions, ${node.directRefs ?? 0} direct rule citations.`}
                        </div>
                        {(node.dagSteps || node.expandedSteps) && (
                          <div style={{ marginTop: 6, opacity: 0.92 }}>
                            {node.dagSteps ? (
                              <div>
                                {isZh
                                  ? `• DAG 累计步数（去重记忆）：${node.dagSteps} 步`
                                  : `• DAG Total Steps (memoized): ${node.dagSteps}`}
                              </div>
                            ) : null}
                            {node.expandedSteps ? (
                              <div>
                                {isZh
                                  ? `• 展开至公理“机器码”步数：${node.expandedSteps.toLocaleString()} 步`
                                  : `• Axiom Machine-Code Expansion: ${node.expandedSteps.toLocaleString()}`}
                              </div>
                            ) : null}
                          </div>
                        )}
                        <div style={{ marginTop: 4, color: '#93c5fd' }}>
                          {isZh
                            ? '步数与辅助构造越少越直观；DAG 步数用于防止“靠引用重型定理刷短步数”。'
                            : 'Fewer steps & aux constructions improve readability; DAG total steps prevent gaming with heavy lemmas.'}
                        </div>
                      </div>
                    }
                  >
                    <div className="metric-pill">
                      <div className="metric-top">
                        <span className="metric-label">{t.metricSteps}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div className="metric-val">
                        {node.proofSteps} <span className="metric-sub">/ {node.auxConstructions ?? 0}</span>
                      </div>
                      <div className="metric-bar">
                        <div
                          className="metric-bar-fill"
                          style={{
                            width: `${Math.min(100, Math.round((node.proofSteps / 45) * 100))}%`,
                            background: node.proofSteps >= 25 ? '#f59e0b' : '#3b82f6',
                          }}
                        />
                      </div>
                    </div>
                  </Tooltip>
                )}

                {node.depth !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 320 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '因果深度（Wolfram Causal Depth）' : 'Causal Depth (Wolfram Foliation Slice)'}
                        </div>
                        <div>
                          {isZh
                            ? `从公理出发到本定理的最长依赖路径长度为 ${node.depth}（全库最大深度 ${maxDepth}）。`
                            : `Longest dependency chain from axioms to this theorem is ${node.depth} (library max: ${maxDepth}).`}
                        </div>
                        <div style={{ marginTop: 4, color: '#93c5fd' }}>
                          {isZh ? '越浅越好：意味着无需绕远路依赖更深层定理。' : 'Shallower is better: reaches the result closer to the axioms.'}
                        </div>
                      </div>
                    }
                  >
                    <div className="metric-pill">
                      <div className="metric-top">
                        <span className="metric-label">{t.metricDepth}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div className="metric-val">
                        {node.depth} <span className="metric-sub">/ {maxDepth}</span>
                      </div>
                      <div className="metric-bar">
                        <div className="metric-bar-fill" style={{ width: `${depthPct}%`, background: '#6366f1' }} />
                      </div>
                    </div>
                  </Tooltip>
                )}

                {node.pastLightCone !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 320 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '前置定理数（Past Light Cone）' : 'Prerequisite Theorems (Past Light Cone)'}
                        </div>
                        <div>
                          {isZh
                            ? `完整读懂并证明本定理，累计需要预先建立 ${node.pastLightCone} 条上游定理（不含公理与定义）。`
                            : `Requires ${node.pastLightCone} transitive upstream theorems (excluding axioms & definitions).`}
                        </div>
                        <div style={{ marginTop: 4, color: '#93c5fd' }}>
                          {isZh ? '越小越好：知识前置负担更轻、更自洽。' : 'Smaller is better: lighter prerequisite burden.'}
                        </div>
                      </div>
                    }
                  >
                    <div className="metric-pill">
                      <div className="metric-top">
                        <span className="metric-label">{t.metricPastCone}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div className="metric-val">{node.pastLightCone}</div>
                      <div className="metric-bar">
                        <div className="metric-bar-fill" style={{ width: `${pastPct}%`, background: '#0ea5e9' }} />
                      </div>
                    </div>
                  </Tooltip>
                )}

                {node.unlocksCount !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 320 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '支撑下游定理（Future Light Cone）' : 'Downstream Impact (Future Light Cone)'}
                        </div>
                        <div>
                          {isZh
                            ? `全库共有 ${node.unlocksCount} 个下游节点直接或间接依赖本定理。`
                            : `${node.unlocksCount} downstream nodes transitively depend on this theorem.`}
                        </div>
                        <div style={{ marginTop: 4, color: '#5eead4' }}>
                          {isZh ? '越大越基础：优化高支撑定理会连带缩短整片下游图谱。' : 'Higher means more foundational: optimizing it benefits all downstream theorems.'}
                        </div>
                      </div>
                    }
                  >
                    <div className="metric-pill">
                      <div className="metric-top">
                        <span className="metric-label">{t.metricFutureCone}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div className="metric-val" style={{ color: '#0f766e' }}>{node.unlocksCount}</div>
                      <div className="metric-bar">
                        <div className="metric-bar-fill" style={{ width: `${futurePct}%`, background: '#14b8a6' }} />
                      </div>
                    </div>
                  </Tooltip>
                )}

                {node.implicitDeps !== undefined && (
                  <Tooltip
                    placement="bottom"
                    styles={{ root: { maxWidth: 320 } }}
                    title={
                      <div style={{ fontSize: 12, lineHeight: 1.55 }}>
                        <div style={{ fontWeight: 700, marginBottom: 4 }}>
                          {isZh ? '隐式图示原语（Implicit Debt）' : 'Implicit Diagrammatic Lemmas'}
                        </div>
                        <div>
                          {isZh
                            ? `传递依赖 ${node.implicitDeps} 条图示/次序原语（其中当前证明直接引用 ${node.directImplicitDeps ?? 0} 条）。这些原语已由 Mathlib4 零公理托底，但尚未全部写为纯综合证明。`
                            : `Transitively uses ${node.implicitDeps} implicit order/diagram primitives (${node.directImplicitDeps ?? 0} direct). All are proved in Mathlib4, awaiting optional pure synthetic proofs.`}
                        </div>
                        <div style={{ marginTop: 4, color: '#86efac' }}>
                          {isZh ? '越少越好（0 表示纯综合零隐式依赖）。' : 'Lower is better (0 = zero implicit dependencies).'}
                        </div>
                      </div>
                    }
                  >
                    <div
                      className="metric-pill"
                      style={
                        node.implicitDeps === 0
                          ? { background: '#f0fdf4', borderColor: '#bbf7d0' }
                          : { background: '#fffbeb', borderColor: '#fde68a' }
                      }
                    >
                      <div className="metric-top">
                        <span className="metric-label">{t.metricImplicit}</span>
                        <span className="metric-hint">ⓘ</span>
                      </div>
                      <div
                        className="metric-val"
                        style={{ color: node.implicitDeps === 0 ? '#15803d' : '#b45309' }}
                      >
                        {node.implicitDeps}
                        {(node.directImplicitDeps ?? 0) > 0 && (
                          <span className="metric-sub">
                            {' '}({isZh ? `直接 ${node.directImplicitDeps}` : `direct ${node.directImplicitDeps}`})
                          </span>
                        )}
                      </div>
                    </div>
                  </Tooltip>
                )}

                <a
                  className="metric-cta"
                  href={`${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#proof-optimization`}
                  target="_blank"
                  rel="noreferrer"
                >
                  {t.improveProofCta}
                </a>
              </div>
            )
          })()}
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
            {hasEmbed && isNarrow && (
              <button className={`chip ${tab === 'canvas' ? 'active' : ''}`} onClick={() => setTab('canvas')}>
                {t.tabCanvas}
              </button>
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
          {!node.leanVerified && !node.hasProof && node.kind === 'theorem' && (() => {
            const isZh = locale === 'zh'
            if (node.status === 'planned') {
              const blockingDeps = node.deps.filter((d) => {
                const st = nodeById.get(d)?.status
                return st !== 'verified' && st !== 'mathlib_backed' && st !== 'axiom' && st !== 'definition'
              })
              const missingThm = !node.thmSource
              return (
                <div
                  className="claim-banner"
                  style={{ background: '#f8fafc', borderColor: '#cbd5e1' }}
                >
                  <strong style={{ color: '#334155' }}>
                    {isZh ? '规划中（暂未解锁直接认领）' : 'Planned — Not Yet Ready to Claim'}
                  </strong>
                  <p style={{ margin: '6px 0 8px', fontSize: 13, color: '#475569' }}>
                    {isZh
                      ? '该定理处于规划队列，需满足以下前置条件后自动解锁为「可认领（Ready to Claim）」：'
                      : 'This theorem is in the roadmap queue and will unlock as Ready to Claim once the following prerequisites are met:'}
                  </p>
                  <ul style={{ margin: '0 0 10px 18px', padding: 0, fontSize: 13, color: '#334155', lineHeight: 1.7 }}>
                    {blockingDeps.length > 0 && (
                      <li>
                        {isZh ? '尚有未证完的前置依赖定理：' : 'Blocking upstream theorems not yet verified: '}
                        <span style={{ display: 'inline-flex', flexWrap: 'wrap', gap: 6, marginLeft: 4 }}>
                          {blockingDeps.map((d) => {
                            const dn = nodeById.get(d)
                            return (
                              <Link key={d} className="chip" to={`/t/${d}`} style={{ fontSize: 12 }}>
                                {dn ? `${dn[locale].name} (${d})` : d}
                              </Link>
                            )
                          })}
                        </span>
                      </li>
                    )}
                    {missingThm && (
                      <li>
                        {isZh
                          ? '正式 `.thm` 形式化题干尚未编写落盘（需先确定谓词与前提签名）。'
                          : 'Formal `.thm` statement has not been locked yet (predicates & premises pending).'}
                      </li>
                    )}
                  </ul>
                  <Link className="btn" to="/tracks">
                    {isZh ? '去开放赛道挑一条「可认领」定理 →' : 'Pick a Ready Theorem on Open Tracks →'}
                  </Link>
                </div>
              )
            }

            if (node.verificationTier === 'mathlib_backed') {
              return (
                <div
                  className="claim-banner"
                  style={{ background: '#f0f9ff', borderColor: '#bae6fd' }}
                >
                  <strong style={{ color: '#0369a1' }}>
                    {isZh
                      ? '✓ 图示与次序原语 · 已在 Mathlib4 欧氏平面 E2 零公理证通'
                      : '✓ Diagrammatic & Order Primitive · Zero-Axiom Proved on Mathlib4 E2'}
                  </strong>
                  <p style={{ margin: '6px 0 10px', fontSize: 13, color: '#334155' }}>
                    {isZh
                      ? `该条目在中学综合几何层作为可读的图示/次序原语边界（双栏证明默认可折叠），底层已在 ${node.modelProofSource || 'lean/GeoLib/Mathlib'} 中基于 Mathlib4 EuclideanSpace ℝ (Fin 2) 零自定义公理、零 sorry 证通。`
                      : `Serves as a clean diagrammatic/order primitive boundary at the synthetic curriculum layer, and is proved with zero custom axioms and zero sorry on Mathlib4 EuclideanSpace ℝ (Fin 2) in ${node.modelProofSource || 'lean/GeoLib/Mathlib'}.`}
                  </p>
                  {tab !== 'lean' && (
                    <button type="button" className="btn" onClick={() => setTab('lean')}>
                      {isZh ? '查看 Mathlib4 Lean 4 证明源码 →' : 'View Mathlib4 Lean 4 Proof →'}
                    </button>
                  )}
                </div>
              )
            }

            const isTrack0 = node.set === 'basic'
            const targetUrl = isTrack0
              ? `${data.repoUrl}/blob/main/AI_CONTRIBUTE.md#track-0`
              : claimUrl
            return (
              <div className="claim-banner">
                <strong>
                  {isTrack0
                    ? (isZh ? '★ 新手首单推荐（Track 0）· 前置已就绪，可立即认领！' : '★ Good First PR (Track 0) · Ready to Claim Now!')
                    : (isZh ? '前置依赖已全绿，题干已锁定 · 可立即认领！' : 'All Prerequisites Verified & Statement Locked · Ready to Claim!')}
                </strong>
                <p style={{ margin: '6px 0 10px', fontSize: 13 }}>{t.claimBannerBody}</p>
                <a className="btn primary" href={targetUrl} target="_blank" rel="noreferrer">
                  {t.claimIssue}
                </a>
              </div>
            )
          })()}

          {hasEmbed && isNarrow && canvasMounted && (
            <div
              className="detail-canvas-tab"
              style={{ display: tab === 'canvas' ? 'flex' : 'none' }}
            >
              {embedCanvasEl}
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
              <div className="code-header">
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
                  <div className="code-header">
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
                  <div className="code-header" style={{ marginTop: node.mathlibTheorem ? 12 : 0 }}>
                    <strong>{t.leanStmtHeader}</strong>
                    <button className="chip" onClick={() => copyText('stmt', node.leanStatement)}>
                      {copiedKey === 'stmt' ? t.copied : t.copyCode}
                    </button>
                  </div>
                  <pre className="code-block">{node.leanStatement}</pre>
                </>
              )}
              {node.modelProof && !node.leanProof && (
                <div style={{ marginTop: 12 }}>
                  <div className="code-header">
                    <strong>
                      {node.verificationTier === 'mathlib_backed'
                        ? t.mathlibPrimitiveProofHeader
                        : t.r2ModelProofHeader}
                      {node.modelProofSource ? ` · ${node.modelProofSource}` : ''}
                    </strong>
                    <div style={{ display: 'inline-flex', gap: 6 }}>
                      {node.modelProofSource && (
                        <a
                          className="chip"
                          href={`${data.repoUrl}/blob/main/${node.modelProofSource}`}
                          target="_blank"
                          rel="noreferrer"
                        >
                          GitHub ↗
                        </a>
                      )}
                      <button className="chip" onClick={() => copyText('modelProof', node.modelProof || '')}>
                        {copiedKey === 'modelProof' ? t.copied : t.copyCode}
                      </button>
                    </div>
                  </div>
                  <pre className="code-block">{node.modelProof}</pre>
                </div>
              )}
              {node.leanProof && (
                <div id="lean-proof-section" ref={leanProofRef} style={{ marginTop: node.mathlibTheorem ? 12 : 0 }}>
                  <div className="code-header">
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
              {(node.mathlibTheorem || node.leanProof || node.modelProof) && (() => {
                const isMathlibPrim = !node.mathlibTheorem && !node.leanProof && node.verificationTier === 'mathlib_backed'
                const isR2Model = !node.mathlibTheorem && !node.leanProof && !isMathlibPrim
                const targetMod = node.mathlibTheorem
                  ? 'GeoLib.Mathlib.Theorems'
                  : isMathlibPrim
                    ? 'GeoLib.Mathlib'
                    : isR2Model
                      ? 'GeoLib.Model.R2'
                      : 'GeoLib.Proofs'
                const targetSym = node.mathlibTheorem
                  ? `GeoLib.Mathlib.Theorems.${node.id}`
                  : isMathlibPrim
                    ? 'GeoLib.Mathlib.euclidGeomAxioms_E2_consistent'
                    : isR2Model
                      ? 'GeoLib.Model.R2.coreAxioms_R2_consistent'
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
                    <div className="code-header">
                      <strong>{t.verifyLocallyHeader}</strong>
                      <button className="chip" onClick={() => copyText('verify', verifyCmd)}>
                        {copiedKey === 'verify' ? t.copied : t.copyCode}
                      </button>
                    </div>
                    <p style={{ margin: '6px 0 8px', fontSize: 12, color: '#475569' }}>
                      {t.verifyLocallyDesc}
                    </p>
                    <pre className="code-block">{verifyCmd}</pre>
                    <div className="code-header" style={{ marginTop: 10 }}>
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
