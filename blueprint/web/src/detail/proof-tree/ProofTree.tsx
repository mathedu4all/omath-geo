import { Button, Space, Switch, Typography } from 'antd'
import { MinusOutlined, PlusOutlined, LeftOutlined, RightOutlined } from '@ant-design/icons'
import { useCallback, useEffect, useLayoutEffect, useMemo, useRef, useState } from 'react'
import type { FlowData, Locale } from '../../types'
import { C, KIND_LABEL, kindColor } from '../palette'
import { collectStepObjs, HOVER_HIGHLIGHT_COLOR, slicePartsByLines } from '../embedSync'
import { canon, useSelection } from '../selection'
import { DerivationBox } from '../TwoColumnProof'
import { layoutTree, mergePoint, type Measure, type Placed } from './layoutLTR'

const { Text } = Typography

const COPY = {
  zh: {
    hint: '拖拽画布平移 · 滚轮缩放 · 点击节点高亮前提与推导路径',
    occurrences: (n: number) => `在树中出现 ${n} 次`,
    leafLeft: '叶子靠左对齐',
    fit: '适应',
    derivOf: '代数推导过程：',
    caseLabel: (i: number, w: string) => `情况 ${i}：${w}`,
    goal: '结论',
  },
  en: {
    hint: 'Drag to pan · Scroll to zoom · Click any node to highlight premises',
    occurrences: (n: number) => `appears ${n}× in tree`,
    leafLeft: 'Align leaves left',
    fit: 'Fit',
    derivOf: 'Algebraic derivation:',
    caseLabel: (i: number, w: string) => `Case ${i}: ${w}`,
    goal: 'Goal',
  },
} as const

function useMeasure(): Measure | null {
  const [m, setM] = useState<Measure | null>(null)
  useEffect(() => {
    const ctx = document.createElement('canvas').getContext('2d')
    if (!ctx) return
    const fam = getComputedStyle(document.body).fontFamily
    const make = () => (t: string, size: 'body' | 'small') => {
      ctx.font = `${size === 'body' ? 12.5 : 10.5}px ${fam}`
      return ctx.measureText(t).width
    }
    setM(() => make())
    document.fonts?.ready.then(() => setM(() => make()))
  }, [])
  return m
}

export default function ProofTree({ flow, locale }: { flow: FlowData; locale: Locale }) {
  const { state, select, setInstance, stepParts, activeBeat, isPlaying, hovered, hoverObjs } = useSelection()
  const measure = useMeasure()
  const [leafLeft, setLeafLeft] = useState(false)
  const [view, setView] = useState({ x: 16, y: 16, zoom: 1 })
  const [autoFit, setAutoFit] = useState(true)
  const [isDragging, setIsDragging] = useState(false)
  const box = useRef<HTMLDivElement>(null)
  const dragRef = useRef<{
    active: boolean
    moved: boolean
    startX: number
    startY: number
    origX: number
    origY: number
  }>({ active: false, moved: false, startX: 0, startY: 0, origX: 0, origY: 0 })
  const suppressClickRef = useRef(false)
  const layout = useMemo(() => (measure ? layoutTree(flow.tree, { leafLeft, measure }) : null), [flow, leafLeft, measure])
  const c = COPY[locale]

  const fit = useCallback(() => {
    if (!layout || !box.current) return
    const cw = box.current.clientWidth
    const ch = box.current.clientHeight
    if (cw <= 0 || ch <= 0) return
    const pad = 24
    const z = Math.max(0.25, Math.min(1, Math.min((cw - pad) / layout.width, (ch - pad) / layout.height)))
    setView({
      zoom: z,
      x: Math.max(12, (cw - layout.width * z) / 2),
      y: Math.max(12, (ch - layout.height * z) / 2),
    })
  }, [layout])

  useLayoutEffect(() => {
    if (autoFit) fit()
  }, [fit, autoFit])

  useEffect(() => {
    if (!box.current) return
    const ro = new ResizeObserver(() => autoFit && fit())
    ro.observe(box.current)
    return () => ro.disconnect()
  }, [fit, autoFit])

  const zoomAt = useCallback((factor: number, cx: number, cy: number) => {
    setAutoFit(false)
    setView((v) => {
      const nextZoom = Math.max(0.25, Math.min(2.5, v.zoom * factor))
      const scale = nextZoom / v.zoom
      return {
        zoom: nextZoom,
        x: cx - (cx - v.x) * scale,
        y: cy - (cy - v.y) * scale,
      }
    })
  }, [])

  const zoomBy = (f: number) => {
    const el = box.current
    const cx = el ? el.clientWidth / 2 : 0
    const cy = el ? el.clientHeight / 2 : 0
    zoomAt(f, cx, cy)
  }

  useEffect(() => {
    const el = box.current
    if (!el) return
    const onWheel = (e: WheelEvent) => {
      e.preventDefault()
      const rect = el.getBoundingClientRect()
      const mx = e.clientX - rect.left
      const my = e.clientY - rect.top
      const factor = e.deltaY < 0 ? 1.12 : 1 / 1.12
      zoomAt(factor, mx, my)
    }
    el.addEventListener('wheel', onWheel, { passive: false })
    return () => el.removeEventListener('wheel', onWheel)
  }, [zoomAt])

  const activeId = canon(flow, state.active)
  const activeRow = useMemo(() => (activeId ? flow.rows.find((r) => r.id === activeId) : undefined), [flow, activeId])
  const inst = useMemo(
    () => (layout && activeId ? layout.nodes.filter((p) => p.node.id === activeId) : []),
    [layout, activeId],
  )
  const focus = inst[Math.min(state.instance, inst.length - 1)]
  const { onPath, prem } = useMemo(() => {
    const onPath = new Set<Placed>()
    const prem = new Set<Placed>()
    for (const p of inst) {
      for (let q: Placed | null = p; q; q = q.parent) onPath.add(q)
      if (p.node.kind !== 'ref') p.children.forEach((ch) => prem.add(ch))
    }
    return { onPath, prem }
  }, [inst])
  const dim = !!activeId || !!state.hoverRule

  useEffect(() => {
    if (!focus || !box.current || (state.source === 'tree' && inst.length < 2)) return
    const el = box.current
    setAutoFit(false)
    setView((v) => ({
      ...v,
      x: el.clientWidth / 2 - (focus.x + focus.w / 2) * v.zoom,
      y: el.clientHeight / 2 - (focus.y + focus.h / 2) * v.zoom,
    }))
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [focus, state.active, state.instance])

  if (!layout) return null

  const click = (p: Placed) => {
    const same = layout.nodes.filter((q) => q.node.id === p.node.id)
    if (p.node.kind === 'ref') {
      const i = same.findIndex((q) => q.node.kind !== 'ref')
      select(p.node.id, 'tree', Math.max(0, i))
      return
    }
    select(p.node.root && p.node.id.startsWith('goal') ? 'goal' : p.node.id, 'tree', same.indexOf(p))
  }

  const stroke = (p: Placed) => (onPath.has(p) && activeId ? C.active : C.line)

  return (
    <div style={{ display: 'flex', flexDirection: 'column', minHeight: 460, height: '100%' }}>
      <div
        style={{
          display: 'flex',
          alignItems: 'center',
          gap: 8,
          padding: '6px 12px',
          borderBottom: '1px solid #f0f0f0',
          flexWrap: 'wrap',
          background: '#fff',
        }}
      >
        {inst.length > 0 ? (
          <Space size={4}>
            <Text code>{state.active}</Text>
            <Text type="secondary">{c.occurrences(inst.length)}</Text>
            {inst.length > 1 && (
              <>
                <Button
                  size="small"
                  type="text"
                  icon={<LeftOutlined />}
                  onClick={() => setInstance((state.instance - 1 + inst.length) % inst.length)}
                />
                <Text type="secondary" style={{ fontVariantNumeric: 'tabular-nums' }}>
                  {Math.min(state.instance, inst.length - 1) + 1}/{inst.length}
                </Text>
                <Button
                  size="small"
                  type="text"
                  icon={<RightOutlined />}
                  onClick={() => setInstance((state.instance + 1) % inst.length)}
                />
              </>
            )}
          </Space>
        ) : (
          <Text type="secondary" style={{ fontSize: 12 }}>
            {c.hint}
          </Text>
        )}
        <span style={{ flex: 1 }} />
        <Space size={6}>
          <Switch size="small" checked={leafLeft} onChange={setLeafLeft} />
          <Text type="secondary" style={{ fontSize: 12 }}>
            {c.leafLeft}
          </Text>
          <Button size="small" icon={<MinusOutlined />} onClick={() => zoomBy(1 / 1.15)} />
          <Text type="secondary" style={{ width: 42, textAlign: 'center', fontVariantNumeric: 'tabular-nums' }}>
            {Math.round(view.zoom * 100)}%
          </Text>
          <Button size="small" icon={<PlusOutlined />} onClick={() => zoomBy(1.15)} />
          <Button
            size="small"
            onClick={() => {
              setAutoFit(true)
              fit()
            }}
          >
            {c.fit}
          </Button>
        </Space>
      </div>

      {activeRow?.derivation && (
        <div style={{ padding: '6px 12px', borderBottom: '1px solid #f0f0f0', background: '#fff' }}>
          <Text type="secondary" style={{ fontSize: 11 }}>
            <Text code style={{ fontSize: 11 }}>
              {activeRow.id}
            </Text>{' '}
            {c.derivOf}
          </Text>
          <DerivationBox derivation={activeRow.derivation} />
        </div>
      )}

      <div
        ref={box}
        style={{
          flex: 1,
          minHeight: 420,
          overflow: 'hidden',
          position: 'relative',
          cursor: isDragging ? 'grabbing' : 'grab',
          userSelect: 'none',
          touchAction: 'none',
          backgroundColor: C.sunken,
          backgroundImage: 'radial-gradient(#cbd5e1 1px, transparent 1px)',
          backgroundSize: '20px 20px',
          border: '1px solid #e2e8f0',
          borderTop: 'none',
          borderRadius: '0 0 8px 8px',
        }}
        onPointerDown={(e) => {
          if (e.button !== 0) return
          dragRef.current = {
            active: true,
            moved: false,
            startX: e.clientX,
            startY: e.clientY,
            origX: view.x,
            origY: view.y,
          }
        }}
        onPointerMove={(e) => {
          const d = dragRef.current
          if (!d.active) return
          const dx = e.clientX - d.startX
          const dy = e.clientY - d.startY
          if (!d.moved && Math.hypot(dx, dy) > 3) {
            d.moved = true
            setAutoFit(false)
            setIsDragging(true)
            ;(e.currentTarget as HTMLDivElement).setPointerCapture(e.pointerId)
          }
          if (d.moved) {
            setView((v) => ({ ...v, x: d.origX + dx, y: d.origY + dy }))
          }
        }}
        onPointerUp={(e) => {
          const d = dragRef.current
          if (!d.active) return
          d.active = false
          setIsDragging(false)
          if (d.moved) {
            suppressClickRef.current = true
            setTimeout(() => {
              suppressClickRef.current = false
            }, 0)
          }
          if ((e.currentTarget as HTMLDivElement).hasPointerCapture(e.pointerId)) {
            ;(e.currentTarget as HTMLDivElement).releasePointerCapture(e.pointerId)
          }
        }}
        onPointerCancel={() => {
          dragRef.current.active = false
          setIsDragging(false)
        }}
        onClick={() => {
          if (suppressClickRef.current) return
          select(null, 'tree')
        }}
      >
        <svg
          width="100%"
          height="100%"
          role="img"
          aria-label={flow.goal}
          style={{ display: 'block', width: '100%', height: '100%' }}
        >
          <defs>
            {([['a', C.line], ['aa', C.active]] as const).map(([id, col]) => (
              <marker key={id} id={`tree-${id}`} viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6" markerHeight="6" orient="auto">
                <path d="M0,0 L10,5 L0,10 z" fill={col} />
              </marker>
            ))}
          </defs>
          <g transform={`translate(${view.x}, ${view.y}) scale(${view.zoom})`}>

          {layout.bands.map((b) => (
            <g key={b.caseId}>
              <rect x={6} y={b.y0} width={b.x1 - 6} height={b.y1 - b.y0} rx={8} fill={C.assumeBg} opacity={0.7} />
              <text x={14} y={b.y0 + 14} fontSize={11} fontWeight={600} fill={C.assume}>
                {c.caseLabel(b.index, b.when)}
              </text>
            </g>
          ))}

          {layout.nodes.map((p) => {
            if (!p.children.length) return null
            const mp = mergePoint(p)
            const on = onPath.has(p) && !!activeId
            return (
              <g key={`e-${p.node.id}-${p.x}-${p.y}`} opacity={dim && !on && !prem.has(p) ? 0.45 : 1}>
                {p.children.map((ch) => {
                  const x1 = ch.x + ch.w
                  const k = (mp.x - x1) / 2
                  const hot = on && onPath.has(ch)
                  const isPrem = inst.includes(p) && prem.has(ch)
                  return (
                    <path
                      key={`${ch.node.id}-${ch.y}`}
                      d={`M${x1},${ch.cy} C${x1 + k},${ch.cy} ${mp.x - k},${mp.y} ${mp.x},${mp.y}`}
                      fill="none"
                      stroke={isPrem ? C.prem : hot ? C.active : C.line}
                      strokeWidth={isPrem || hot ? 2 : 1.3}
                    />
                  )
                })}
                <line
                  x1={mp.x}
                  y1={mp.y}
                  x2={p.x - 1}
                  y2={mp.y}
                  stroke={stroke(p)}
                  strokeWidth={on ? 2 : 1.3}
                  markerEnd={`url(#tree-${on ? 'aa' : 'a'})`}
                />
                <circle cx={mp.x} cy={mp.y} r={3} fill={on ? C.active : C.sub} />
              </g>
            )
          })}

          {layout.nodes.map((p) => {
            const n = p.node
            const kc = kindColor(n.kind)
            const isActive = inst.includes(p)
            const isPrem = prem.has(p)
            const isHit = !!state.hoverRule && n.rule_id === state.hoverRule && n.kind !== 'ref'
            const fill = isActive ? C.activeBg : isPrem ? C.premBg : isHit ? C.hitBg : n.kind === 'ref' ? C.sunken : kc.bg
            const sc = isActive
              ? C.active
              : isPrem
                ? C.prem
                : isHit
                  ? C.hit
                  : n.kind === 'step' || n.kind === 'axiom' || n.kind === 'ref'
                    ? C.line
                    : kc.fg
            const faded = dim && !isActive && !isPrem && !isHit && !onPath.has(p)
            const partKey = n.root && !stepParts?.[n.id] && stepParts?.goal ? 'goal' : n.id
            const meta = stepParts?.[partKey]
            const stepAllObjs = collectStepObjs(meta?.parts)
            const slicedLines = meta?.parts ? slicePartsByLines(meta.parts, n.text, p.lines) : null
            const nodeHovered = !isPlaying && hovered?.stepId === partKey
            return (
              <g
                key={`n-${n.id}-${p.x}-${p.y}`}
                transform={`translate(${p.x},${p.y})`}
                opacity={faded ? 0.45 : 1}
                style={{ cursor: 'pointer' }}
                role="button"
                tabIndex={0}
                aria-label={n.text}
                onMouseEnter={stepAllObjs.length ? () => hoverObjs(partKey, stepAllObjs, null) : undefined}
                onMouseLeave={stepAllObjs.length ? () => hoverObjs(null, null, null) : undefined}
                onClick={(e) => {
                  e.stopPropagation()
                  if (suppressClickRef.current) return
                  click(p)
                }}
              >
                <title>
                  {(n.case_when ? `${c.caseLabel(n.case_index ?? 1, n.case_when)}\n` : '') +
                    n.text +
                    (n.rule ? `\n⟸ ${n.rule}` : '')}
                </title>
                <rect
                  width={p.w}
                  height={p.h}
                  rx={n.kind === 'given' || n.kind === 'assume' ? 10 : 5}
                  fill={fill}
                  stroke={sc}
                  strokeWidth={isActive || isPrem || isHit || n.root ? 2 : 1.2}
                  strokeDasharray={
                    n.kind === 'ref' ? '5 3' : n.kind === 'axiom' ? '2 3' : isHit ? '4 2' : undefined
                  }
                />
                <text
                  x={9}
                  y={15}
                  fontSize={10}
                  fill={n.kind === 'step' || n.kind === 'axiom' || n.kind === 'ref' ? C.faint : kc.fg}
                >
                  {n.root ? c.goal : KIND_LABEL[locale][n.kind]}
                </text>
                <text
                  x={p.w - 9}
                  y={15}
                  fontSize={10}
                  textAnchor="end"
                  fill={C.faint}
                  fontFamily="ui-monospace, Menlo, monospace"
                >
                  {n.id === 'goal0' ? '∴' : n.id}
                </text>
                {p.lines.map((l, i) => (
                  <text key={i} x={9} y={7 + 17 + 13 + i * 17 - 4} fontSize={12.5} fontWeight={n.root ? 700 : 400} fill={C.text}>
                    {slicedLines?.[i]
                      ? slicedLines[i].map((sp, k) => {
                          if (!sp.objKey) return sp.text
                          const isPartHover =
                            nodeHovered && (hovered?.objKey === sp.objKey || hovered?.objKey === null)
                          const isBeatNow =
                            !nodeHovered && isActive && activeBeat !== null && sp.beat === activeBeat
                          const lit = isPartHover || isBeatNow
                          const color = isPartHover ? HOVER_HIGHLIGHT_COLOR : sp.color
                          return (
                            <tspan
                              key={k}
                              fill={lit ? color : undefined}
                              fontWeight={lit ? 700 : undefined}
                              onMouseEnter={(e) => {
                                e.stopPropagation()
                                hoverObjs(partKey, sp.objIds, sp.objKey)
                              }}
                              onMouseLeave={(e) => {
                                e.stopPropagation()
                                if (stepAllObjs.length) hoverObjs(partKey, stepAllObjs, null)
                                else hoverObjs(null, null, null)
                              }}
                            >
                              {sp.text}
                            </tspan>
                          )
                        })
                      : l}
                  </text>
                ))}
                {p.ruleLines.map((l, i) => (
                  <text key={`r${i}`} x={9} y={7 + 17 + p.lines.length * 17 + 11 + i * 14} fontSize={10.5} fill={C.sub}>
                    {l}
                  </text>
                ))}
              </g>
            )
          })}
          </g>
        </svg>
      </div>
    </div>
  )
}
