import { useEffect, useMemo, useRef, useState } from 'react'
import { Link } from 'react-router-dom'
import { Tooltip } from 'antd'
import cytoscape, { type Core } from 'cytoscape'
import dagre from 'cytoscape-dagre'
import fcose from 'cytoscape-fcose'
import { STATUS_META, UI } from '../i18n'
import type { BlueprintData, BlueprintNode, Locale, NodeStatus } from '../types'

cytoscape.use(dagre as any)
cytoscape.use(fcose as any)

interface Props {
  data: BlueprintData
  locale: Locale
}

type LayoutKind = 'ring' | 'grid' | 'dagre' | 'force'
type ConeMode = 'onehop' | 'prereqs' | 'unlocks'

const FILTER_STATUSES: Array<'all' | NodeStatus> = [
  'all',
  'verified',
  'mathlib_backed',
  'ready',
  'planned',
  'axiom',
  'definition',
]

const NODE_COLOR: Record<NodeStatus, string> = {
  axiom: '#7c3aed',
  definition: '#0891b2',
  verified: '#16a34a',
  mathlib_backed: '#0284c7',
  ready: '#2563eb',
  compiler_gap: '#d97706',
  planned: '#dc2626',
}

const NODE_SHAPE: Record<BlueprintNode['kind'], string> = {
  axiom: 'diamond',
  definition: 'round-rectangle',
  theorem: 'ellipse',
}

const LAYOUT_LABELS: Record<Locale, Record<LayoutKind, string>> = {
  en: { ring: 'Concentric Ring', grid: 'Depth Grid', dagre: 'Layered DAG', force: 'Force' },
  zh: { ring: '同心圆', grid: '分层网格', dagre: '分层 DAG', force: '力导向' },
}

/** Compute topological depth (longest dependency path from axioms/roots). */
function computeDepths(nodes: BlueprintNode[]): Map<string, number> {
  const byId = new Map(nodes.map((n) => [n.id, n]))
  const memo = new Map<string, number>()
  const visiting = new Set<string>()

  const dfs = (id: string): number => {
    const cached = memo.get(id)
    if (cached !== undefined) return cached
    if (visiting.has(id)) return 0
    visiting.add(id)
    const n = byId.get(id)
    let d = 0
    if (n && n.kind === 'theorem') {
      let maxDep = 0
      for (const dep of n.deps) {
        if (byId.has(dep)) maxDep = Math.max(maxDep, dfs(dep))
      }
      d = maxDep + 1
    }
    visiting.delete(id)
    memo.set(id, d)
    return d
  }

  for (const n of nodes) dfs(n.id)
  return memo
}

function nodeSize(n: BlueprintNode): number {
  return Math.min(60, 12 + Math.sqrt(n.usedBy.length) * 8)
}

/** Concentric ring layout: Axioms (innermost) -> Definitions -> Theorems by depth. */
function ringPositions(nodes: BlueprintNode[], depths: Map<string, number>, locale: Locale) {
  const sortKey = (n: BlueprintNode) => `${n.topics[0] ?? '~'}\u0000${n[locale].name}`
  const rings: { label: string; ns: BlueprintNode[] }[] = []
  const add = (label: string, ns: BlueprintNode[]) => {
    if (ns.length) rings.push({ label, ns: [...ns].sort((a, b) => sortKey(a).localeCompare(sortKey(b))) })
  }

  add(locale === 'zh' ? '公理' : 'Axioms', nodes.filter((n) => n.kind === 'axiom'))
  add(locale === 'zh' ? '定义' : 'Definitions', nodes.filter((n) => n.kind === 'definition'))
  const ths = nodes.filter((n) => n.kind === 'theorem')
  const depthVals = [...new Set(ths.map((n) => depths.get(n.id) ?? 1))].sort((a, b) => a - b)
  for (const d of depthVals) {
    add(
      locale === 'zh' ? `定理 层${d}` : `Depth ${d}`,
      ths.filter((n) => (depths.get(n.id) ?? 1) === d),
    )
  }

  const pos = new Map<string, { x: number; y: number }>()
  const labels: { text: string; x: number; y: number }[] = []
  let r = 0
  rings.forEach((ring, i) => {
    const arc = ring.ns.reduce((acc, n) => acc + nodeSize(n) + 16, 0)
    r = i === 0 && ring.ns.length < 8 ? 64 : Math.max(r + 84, arc / (2 * Math.PI))
    ring.ns.forEach((n, k) => {
      const angle = -Math.PI / 2 + ((k + (i % 2) * 0.5) / ring.ns.length) * 2 * Math.PI
      pos.set(n.id, { x: r * Math.cos(angle), y: r * Math.sin(angle) })
    })
    labels.push({
      text: locale === 'zh' ? `${ring.label}（${ring.ns.length}）` : `${ring.label} (${ring.ns.length})`,
      x: 0,
      y: -r + 24,
    })
  })
  return { pos, labels }
}

/** Depth-grouped grid layout for clean overview scanning. */
function gridPositions(nodes: BlueprintNode[], depths: Map<string, number>, width: number, locale: Locale) {
  const COL = 96
  const ROW = 52
  const LEFT = 86
  const perRow = Math.max(5, Math.floor((width - LEFT) / COL))
  const byDepth = new Map<number, BlueprintNode[]>()
  for (const n of nodes) {
    const d = depths.get(n.id) ?? 0
    byDepth.set(d, [...(byDepth.get(d) ?? []), n])
  }
  const pos = new Map<string, { x: number; y: number }>()
  const bands: { depth: number; y: number }[] = []
  let y = 30
  for (const d of [...byDepth.keys()].sort((a, b) => a - b)) {
    const ns = byDepth
      .get(d)!
      .sort((a, b) => (a.topics[0] ?? '').localeCompare(b.topics[0] ?? '') || a[locale].name.localeCompare(b[locale].name))
    bands.push({ depth: d, y })
    ns.forEach((n, i) => pos.set(n.id, { x: LEFT + (i % perRow) * COL + 20, y: y + Math.floor(i / perRow) * ROW }))
    y += Math.ceil(ns.length / perRow) * ROW + 36
  }
  return { pos, bands }
}

export function BlueprintGraph({ data, locale }: Props) {
  const t = UI[locale]
  const containerRef = useRef<HTMLDivElement | null>(null)
  const cyRef = useRef<Core | null>(null)

  const [statusFilter, setStatusFilter] = useState<'all' | NodeStatus>('all')
  const [query, setQuery] = useState('')
  const [layout, setLayout] = useState<LayoutKind>('ring')
  const [showEdges, setShowEdges] = useState(false)
  const [skeletonOnly, setSkeletonOnly] = useState(false)
  const [relayoutTick, setRelayoutTick] = useState(0)
  const [focusId, setFocusId] = useState<string | null>(null)
  const [coneMode, setConeMode] = useState<ConeMode>('onehop')
  const [filtersOpen, setFiltersOpen] = useState(false)
  const [tip, setTip] = useState<{ x: number; y: number; n: BlueprintNode } | null>(null)
  const [pop, setPop] = useState<{ x: number; y: number; n: BlueprintNode } | null>(null)

  const nodeMap = useMemo(() => new Map(data.nodes.map((n) => [n.id, n])), [data.nodes])
  const depths = useMemo(() => computeDepths(data.nodes), [data.nodes])

  const { visibleNodes, criticalEdges } = useMemo(() => {
    if (focusId && nodeMap.has(focusId)) {
      const ids = new Set<string>([focusId])
      const crit = new Set<string>()
      if (coneMode === 'onehop') {
        const center = nodeMap.get(focusId)!
        center.deps.forEach((d) => ids.add(d))
        center.usedBy.forEach((u) => ids.add(u))
      } else if (coneMode === 'prereqs') {
        const q = [focusId]
        while (q.length) {
          const cur = q.pop()!
          const n = nodeMap.get(cur)
          if (!n) continue
          for (const d of n.deps) {
            if (!ids.has(d) && nodeMap.has(d)) {
              ids.add(d)
              q.push(d)
            }
          }
        }
        // Trace one longest critical path from core axioms/roots to focusId
        let cur: string | null = focusId
        const seenCrit = new Set<string>()
        while (cur && !seenCrit.has(cur)) {
          seenCrit.add(cur)
          const n = nodeMap.get(cur)
          if (!n || !n.deps.length) break
          let bestDep: string | null = null
          let bestD = -1
          for (const d of n.deps) {
            if (!nodeMap.has(d)) continue
            const dd = depths.get(d) ?? 0
            if (dd > bestD) {
              bestD = dd
              bestDep = d
            }
          }
          if (!bestDep) break
          crit.add(`${bestDep}->${cur}`)
          cur = bestDep
        }
      } else {
        const q = [focusId]
        while (q.length) {
          const cur = q.pop()!
          const n = nodeMap.get(cur)
          if (!n) continue
          for (const u of n.usedBy) {
            if (!ids.has(u) && nodeMap.has(u)) {
              ids.add(u)
              q.push(u)
            }
          }
        }
      }
      return { visibleNodes: data.nodes.filter((n) => ids.has(n.id)), criticalEdges: crit }
    }
    const q = query.trim().toLowerCase()
    const filtered = data.nodes.filter((n) => {
      if (statusFilter !== 'all' && n.status !== statusFilter) return false
      if (q) {
        const hay = `${n.id} ${n.en.name} ${n.zh.name} ${n.topics.join(' ')}`.toLowerCase()
        if (!hay.includes(q)) return false
      }
      return true
    })
    return { visibleNodes: filtered, criticalEdges: new Set<string>() }
  }, [data.nodes, focusId, coneMode, nodeMap, query, statusFilter, depths])

  const chainMode = focusId !== null && nodeMap.has(focusId)

  useEffect(() => {
    setPop(null)
    setTip(null)
  }, [focusId, layout, statusFilter, query])

  useEffect(() => {
    const box = containerRef.current
    if (!box) return

    const ids = new Set(visibleNodes.map((n) => n.id))
    const quiet = !chainMode && !showEdges
    const isRing = !chainMode && layout === 'ring'
    const isGrid = !chainMode && layout === 'grid'

    const rp = isRing ? ringPositions(visibleNodes, depths, locale) : undefined
    const gp = isGrid ? gridPositions(visibleNodes, depths, box.clientWidth || 1200, locale) : undefined

    const elements: cytoscape.ElementDefinition[] = visibleNodes.map((n) => {
      const title = n[locale].name
      const shortLabel = title.length > 22 ? `${title.slice(0, 21)}…` : title
      return {
        data: {
          id: n.id,
          label: chainMode ? shortLabel : '',
          color: NODE_COLOR[n.status],
          shape: NODE_SHAPE[n.kind],
          size: chainMode ? Math.max(22, Math.min(44, nodeSize(n))) : nodeSize(n),
          ringWidth: n.id === focusId ? 3.5 : n.leanVerified ? 2.5 : 0,
          ringColor: n.id === focusId ? '#0f172a' : '#f59e0b',
        },
        position: isGrid ? gp?.pos.get(n.id) : rp?.pos.get(n.id),
      }
    })

    for (const e of data.edges) {
      if (skeletonOnly && e.skeleton === false) continue
      if (ids.has(e.source) && ids.has(e.target)) {
        const eid = `${e.source}->${e.target}`
        const isCrit = criticalEdges.has(eid)
        elements.push({
          data: { id: eid, source: e.source, target: e.target },
          classes: isCrit ? 'critical' : quiet ? 'hidden' : '',
        })
      }
    }

    if (rp) {
      rp.labels.forEach((l, i) =>
        elements.push({
          data: { id: `ring-band-${i}`, label: l.text },
          position: { x: l.x, y: l.y },
          classes: 'band',
          selectable: false,
          grabbable: false,
        }),
      )
    }
    if (gp) {
      gp.bands.forEach((b) =>
        elements.push({
          data: { id: `grid-band-${b.depth}`, label: locale === 'zh' ? `层 ${b.depth}` : `Depth ${b.depth}` },
          position: { x: 24, y: b.y },
          classes: 'band',
          selectable: false,
          grabbable: false,
        }),
      )
    }

    const cy = cytoscape({
      container: box,
      elements,
      minZoom: 0.15,
      maxZoom: 3,
      style: [
        {
          selector: 'node[color]',
          style: {
            label: 'data(label)',
            'font-size': chainMode ? 12 : 10,
            'text-wrap': 'wrap',
            'text-max-width': '130px' as any,
            'background-color': 'data(color)',
            shape: 'data(shape)' as any,
            width: 'data(size)' as any,
            height: 'data(size)' as any,
            'border-width': 'data(ringWidth)' as any,
            'border-color': 'data(ringColor)',
            color: '#0f172a',
            'font-weight': 700,
            'text-background-color': '#fafafa',
            'text-background-opacity': 0.9,
            'text-background-padding': '2px' as any,
            'text-valign': 'bottom',
            'text-margin-y': 4,
            'min-zoomed-font-size': 7,
          },
        },
        {
          selector: '.band',
          style: {
            label: 'data(label)',
            shape: 'rectangle',
            width: 1,
            height: 1,
            'background-opacity': 0,
            'border-width': 0,
            'font-size': 12,
            color: '#64748b',
            'font-weight': 700,
            'text-valign': 'center',
            'text-halign': 'center',
            'min-zoomed-font-size': 0,
            events: 'no' as any,
          },
        },
        {
          selector: 'edge',
          style: {
            width: 1.1,
            'line-color': '#d3dae3',
            'target-arrow-color': '#c3ccd8',
            'target-arrow-shape': 'triangle',
            'arrow-scale': 0.8,
            'curve-style': quiet ? 'straight' : 'bezier',
            opacity: chainMode ? 0.9 : 0.45,
          },
        },
        { selector: 'edge.hidden', style: { opacity: 0 } },
        {
          selector: 'edge.show',
          style: { opacity: 1, width: 1.9, 'line-color': '#2563eb', 'target-arrow-color': '#2563eb' },
        },
        {
          selector: 'edge.in',
          style: { 'line-color': '#ea580c', 'target-arrow-color': '#ea580c' },
        },
        {
          selector: 'edge.critical',
          style: { opacity: 1, width: 3.0, 'line-color': '#e11d48', 'target-arrow-color': '#e11d48', 'z-index': 10 },
        },
        { selector: 'node.nb', style: { 'border-width': 2.5, 'border-color': '#0f172a' } },
        { selector: 'node:selected', style: { 'border-width': 3.5, 'border-color': '#0f172a' } },
      ],
      layout:
        isRing || isGrid
          ? { name: 'preset', fit: true, padding: 28 }
          : !chainMode && layout === 'force'
            ? ({
                name: 'fcose',
                quality: 'default',
                randomize: true,
                animate: false,
                nodeRepulsion: 9000,
                idealEdgeLength: 70,
                nodeSeparation: 60,
                fit: true,
                padding: 30,
              } as any)
            : ({
                name: 'dagre',
                rankDir: chainMode ? 'LR' : 'TB',
                nodeSep: 18,
                rankSep: chainMode ? 120 : 60,
                nodeDimensionsIncludeLabels: chainMode,
                fit: true,
                padding: chainMode ? 52 : 30,
              } as any),
    })

    if (isGrid && cy.zoom() > 1) cy.zoom(1)

    let fitTimer: number | undefined
    if (chainMode && focusId) {
      cy.fit(cy.elements(), 52)
      fitTimer = window.setTimeout(() => {
        if (cy.destroyed()) return
        cy.fit(cy.elements(), 52)
        const el = cy.getElementById(focusId)
        const n = nodeMap.get(focusId)
        if (el.nonempty() && n) {
          const p = el.renderedPosition()
          setTip(null)
          setPop({ x: p.x, y: p.y, n })
        }
      }, 120)
    }

    cy.on('tap', 'node', (evt) => {
      if (evt.target.hasClass('band')) return
      const id = evt.target.id()
      const n = nodeMap.get(id)
      if (!n) return
      if (chainMode) {
        setTip(null)
        setPop({ x: evt.renderedPosition.x, y: evt.renderedPosition.y, n })
      } else {
        setFocusId(id)
      }
    })

    cy.on('mouseover', 'node', (evt) => {
      const target = evt.target
      if (target.hasClass('band')) return
      const n = nodeMap.get(target.id())
      if (n) setTip({ x: evt.renderedPosition.x, y: evt.renderedPosition.y, n })
      if (!chainMode) {
        target.connectedEdges().removeClass('hidden').addClass('show')
        target.incomers('edge').addClass('in')
        target.neighborhood('node').addClass('nb')
      }
    })

    cy.on('mouseout', 'node', () => {
      setTip(null)
      if (!chainMode) {
        cy.edges().removeClass('show in')
        if (quiet) cy.edges().addClass('hidden')
        cy.nodes().removeClass('nb')
      }
    })

    cy.on('viewport drag', () => {
      setTip(null)
      setPop(null)
    })

    cy.on('tap', (evt) => {
      if (evt.target !== cy) return
      setPop(null)
    })

    cyRef.current = cy
    const ro = new ResizeObserver(() => {
      if (!cy.destroyed()) {
        cy.resize()
        cy.fit(cy.elements(), chainMode ? 52 : 28)
      }
    })
    ro.observe(box)
    return () => {
      if (fitTimer !== undefined) clearTimeout(fitTimer)
      ro.disconnect()
      cy.destroy()
      cyRef.current = null
    }
  }, [visibleNodes, data.edges, chainMode, layout, showEdges, skeletonOnly, criticalEdges, relayoutTick, focusId, depths, locale, nodeMap])

  const popStyle = useMemo(() => {
    if (!pop) return undefined
    const W = containerRef.current?.clientWidth ?? 960
    const H = containerRef.current?.clientHeight ?? 620
    const pw = 340
    const ph = 240
    const left = Math.max(12, Math.min(pop.x + 16, W - pw - 12))
    const top = Math.max(12, Math.min(pop.y + 16, H - ph - 12))
    return { left, top, width: pw }
  }, [pop])

  return (
    <div className="graph-page">
      <h1 className="sr-only">{t.navGraph}</h1>
      <div className="toolbar">
        <div className="toolbar-primary">
          <input
            className="search-input"
            value={query}
            onChange={(e) => {
              setFocusId(null)
              setQuery(e.target.value)
            }}
            placeholder={t.searchPlaceholder}
            aria-label={t.searchPlaceholder}
          />
          <button
            type="button"
            className={`chip toolbar-filter-toggle ${filtersOpen ? 'active' : ''}`}
            onClick={() => setFiltersOpen((v) => !v)}
            aria-expanded={filtersOpen}
          >
            {locale === 'zh' ? (filtersOpen ? '收起筛选' : '筛选/布局') : filtersOpen ? 'Hide' : 'Filters'}
          </button>
        </div>

        <div className={`toolbar-filters ${filtersOpen ? 'open' : ''}`}>
          {FILTER_STATUSES.map((st) => {
            const active = statusFilter === st && !chainMode
            const label = st === 'all' ? t.allStatuses : STATUS_META[st][locale]
            const dotColor = st === 'all' ? undefined : NODE_COLOR[st]
            return (
              <button
                key={st}
                className={`chip ${active ? 'active' : ''}`}
                onClick={() => {
                  setFocusId(null)
                  setStatusFilter(st)
                }}
              >
                {dotColor && (
                  <span
                    style={{
                      display: 'inline-block',
                      width: 8,
                      height: 8,
                      borderRadius: '50%',
                      background: active ? '#fff' : dotColor,
                      marginRight: 5,
                    }}
                  />
                )}
                {label}
              </button>
            )
          })}

          <span className="toolbar-spacer" />

          {!chainMode && (
            <>
              {(['ring', 'grid', 'dagre', 'force'] as LayoutKind[]).map((lk) => (
                <button
                  key={lk}
                  className={`chip ${layout === lk ? 'active' : ''}`}
                  onClick={() => {
                    setLayout(lk)
                    setShowEdges(lk === 'dagre' || lk === 'force')
                  }}
                >
                  {LAYOUT_LABELS[locale][lk]}
                </button>
              ))}
              <label className="toolbar-check">
                <input type="checkbox" checked={showEdges} onChange={(e) => setShowEdges(e.target.checked)} />
                {locale === 'zh' ? '显示连线' : 'Edges'}
              </label>
              <label className="toolbar-check">
                <input type="checkbox" checked={skeletonOnly} onChange={(e) => setSkeletonOnly(e.target.checked)} />
                {t.skeletonLabel}
              </label>
            </>
          )}

          {chainMode && (
            <>
              {(['onehop', 'prereqs', 'unlocks'] as ConeMode[]).map((cm) => (
                <button
                  key={cm}
                  className={`chip ${coneMode === cm ? 'active' : ''}`}
                  onClick={() => setConeMode(cm)}
                >
                  {cm === 'onehop' ? t.coneOneHop : cm === 'prereqs' ? t.conePrereqs : t.coneUnlocks}
                </button>
              ))}
              <label className="toolbar-check">
                <input type="checkbox" checked={skeletonOnly} onChange={(e) => setSkeletonOnly(e.target.checked)} />
                {t.skeletonLabel}
              </label>
              <button className="btn primary" onClick={() => setFocusId(null)}>
                ← {t.backToGlobal}
              </button>
            </>
          )}

          <button
            className="btn"
            onClick={() => {
              if (layout === 'force') setRelayoutTick((x) => x + 1)
              else cyRef.current?.fit(undefined, chainMode ? 52 : 28)
            }}
          >
            {locale === 'zh' ? '适应画布' : 'Fit'}
          </button>

          <span className="toolbar-count">
            {visibleNodes.length} {locale === 'zh' ? '个节点' : 'nodes'}
          </span>
        </div>
      </div>

      <div className="graph-wrap">
        <div ref={containerRef} className="cy-canvas" style={{ background: '#fafafa' }} />

        {tip && (!pop || pop.n.id !== tip.n.id) && (
          <div
            className="graph-tip"
            style={{
              left: tip.x + 14,
              top: tip.y + 14,
            }}
          >
            <div style={{ fontWeight: 600 }}>{tip.n[locale].name}</div>
            <div style={{ opacity: 0.8, fontSize: 11 }}>{tip.n[locale === 'zh' ? 'en' : 'zh'].name}</div>
            <div style={{ opacity: 0.75, fontSize: 11, marginTop: 2 }}>
              {STATUS_META[tip.n.status][locale]} · {t.depthBadge} {tip.n.depth ?? depths.get(tip.n.id) ?? 0} · {t.unlocksBadge} {tip.n.unlocksCount ?? tip.n.usedBy.length}
            </div>
            <div style={{ opacity: 0.55, fontSize: 11 }}>
              {tip.n.id} · {tip.n.isNeutral ? t.neutralBadge : t.euclideanBadge}
            </div>
          </div>
        )}

        {pop && popStyle && (
          <div className="popover" style={{ ...popStyle, right: 'auto' }}>
            <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', gap: 8 }}>
              <div style={{ display: 'flex', gap: 6, flexWrap: 'wrap', alignItems: 'center' }}>
                <span
                  className="badge"
                  style={{
                    background: STATUS_META[pop.n.status].bg,
                    borderColor: STATUS_META[pop.n.status].border,
                    color: STATUS_META[pop.n.status].color,
                  }}
                >
                  {STATUS_META[pop.n.status][locale]}
                </span>
                {pop.n.verificationTier === 'mathlib_proved' && (
                  <span className="badge" style={{ color: '#166534', background: '#dcfce7', borderColor: '#86efac' }}>
                    {t.tierMathlibProved}
                  </span>
                )}
                {pop.n.verificationTier === 'mathlib_backed' && pop.n.status !== 'mathlib_backed' && (
                  <span className="badge" style={{ color: '#1d4ed8', background: '#dbeafe', borderColor: '#93c5fd' }}>
                    {t.tierMathlibBacked}
                  </span>
                )}
                {pop.n.isImplicit && (
                  <Tooltip title={t.implicitRoleTooltip}>
                    <span className="badge" style={{ color: '#92400e', background: '#fef3c7', borderColor: '#fcd34d' }}>
                      {t.implicitRoleBadge}
                    </span>
                  </Tooltip>
                )}
              </div>
              <button
                onClick={() => setPop(null)}
                style={{ border: 'none', background: 'transparent', fontSize: 16, cursor: 'pointer', color: '#64748b' }}
              >
                ×
              </button>
            </div>
            <h3>{pop.n[locale].name}</h3>
            <div className="tid">{pop.n.id}</div>
            {pop.n.reference && <div style={{ fontSize: 11, color: '#64748b', marginTop: 2 }}>{pop.n.reference}</div>}
            {pop.n[locale].statement && <pre className="stmt">{pop.n[locale].statement}</pre>}
            <div style={{ display: 'flex', gap: 10, flexWrap: 'wrap', fontSize: 12, color: '#475569' }}>
              {pop.n.hasProof && pop.n.proofSteps !== undefined && (
                <span>
                  {t.metricSteps}: <b>{pop.n.proofSteps}/{pop.n.auxConstructions ?? 0}</b>
                </span>
              )}
              <span>
                {t.depthBadge}: <b>{pop.n.depth ?? depths.get(pop.n.id) ?? 0}</b>
              </span>
              {pop.n.pastLightCone !== undefined && pop.n.kind === 'theorem' && (
                <span>
                  {t.metricPastCone}: <b>{pop.n.pastLightCone}</b>
                </span>
              )}
              <span>
                {t.unlocksBadge}: <b>{pop.n.unlocksCount ?? pop.n.usedBy.length}</b>
              </span>
            </div>
            <div className="btn-row">
              {pop.n.id !== focusId && (
                <button className="btn" onClick={() => setFocusId(pop.n.id)}>
                  {t.focusMode}
                </button>
              )}
              <Link className="btn primary" to={`/t/${pop.n.id}`}>
                {t.openDetail} →
              </Link>
            </div>
          </div>
        )}
      </div>
    </div>
  )
}
