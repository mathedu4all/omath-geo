import { createContext, useCallback, useContext, useEffect, useMemo, useReducer, useState, type ReactNode } from 'react'
import type { FlowData, FlowRow } from '../types'
import type { GeoLinePartMeta } from './embedSync'

export type Source = 'stage' | 'tree' | 'two' | 'url' | 'init'

export interface Selection {
  active: string | null
  source: Source
  instance: number
  hoverRule: string | null
}

type Action =
  | { type: 'select'; id: string | null; source: Source; instance?: number }
  | { type: 'instance'; instance: number }
  | { type: 'hoverRule'; rule: string | null }

function reduce(s: Selection, a: Action): Selection {
  switch (a.type) {
    case 'select':
      return { ...s, active: a.id, source: a.source, instance: a.instance ?? 0 }
    case 'instance':
      return { ...s, instance: a.instance }
    case 'hoverRule':
      return s.hoverRule === a.rule ? s : { ...s, hoverRule: a.rule }
  }
}

export interface FactInfo {
  id: string
  kind: FlowRow['kind']
  case_id?: string
  premises: string[]
  rule_id?: string
}

export function buildFacts(flow: FlowData | null): Map<string, FactInfo> {
  const m = new Map<string, FactInfo>()
  if (!flow) return m
  for (const r of flow.rows) {
    m.set(r.id, {
      id: r.id,
      kind: r.kind,
      case_id: r.case_id,
      premises: r.premises ?? [],
      rule_id: r.rule_id,
    })
  }
  return m
}

export const canon = (flow: FlowData | null, id: string | null) =>
  id === 'goal' && flow ? flow.tree.id : id

export interface HoveredObj {
  stepId: string
  objKey: string | null
}

interface Ctx {
  state: Selection
  facts: Map<string, FactInfo>
  flow: FlowData | null
  stepParts?: Record<string, GeoLinePartMeta>
  activeBeat: number | null
  isPlaying: boolean
  hovered: HoveredObj | null
  select: (id: string | null, source: Source, instance?: number) => void
  setInstance: (i: number) => void
  hoverRule: (rule: string | null) => void
  hoverObjs: (stepId: string | null, objs: string[] | null, objKey?: string | null) => void
}

const C = createContext<Ctx | null>(null)

export function SelectionProvider({
  flow,
  onSelectStep,
  stageSync,
  stepParts,
  activeBeat = null,
  isPlaying = false,
  onHoverObjs,
  children,
}: {
  flow: FlowData | null
  onSelectStep?: (stepId: string | null) => void
  stageSync?: { stepId: string | null; seq: number }
  stepParts?: Record<string, GeoLinePartMeta>
  activeBeat?: number | null
  isPlaying?: boolean
  onHoverObjs?: (objs: string[] | null) => void
  children: ReactNode
}) {
  const [state, dispatch] = useReducer(reduce, {
    active: null,
    source: 'init',
    instance: 0,
    hoverRule: null,
  })
  const [hovered, setHovered] = useState<HoveredObj | null>(null)
  const facts = useMemo(() => buildFacts(flow), [flow])

  useEffect(() => {
    if (!stageSync || stageSync.seq === 0 || !stageSync.stepId) return
    dispatch({ type: 'select', id: stageSync.stepId, source: 'stage' })
  }, [stageSync])

  useEffect(() => {
    if (isPlaying) setHovered(null)
  }, [isPlaying])

  useEffect(() => () => onHoverObjs?.(null), [onHoverObjs])

  const select = useCallback(
    (id: string | null, source: Source, instance?: number) => {
      dispatch({ type: 'select', id, source, instance })
      if (source !== 'stage') onSelectStep?.(id)
    },
    [onSelectStep],
  )

  const hoverObjs = useCallback(
    (stepId: string | null, objs: string[] | null, objKey: string | null = null) => {
      if (!stepId || !objs || objs.length === 0) {
        setHovered(null)
        onHoverObjs?.(null)
        return
      }
      if (isPlaying) return
      setHovered({ stepId, objKey })
      onHoverObjs?.(objs)
    },
    [isPlaying, onHoverObjs],
  )

  const value = useMemo<Ctx>(
    () => ({
      state,
      facts,
      flow,
      stepParts,
      activeBeat,
      isPlaying,
      hovered,
      select,
      setInstance: (instance) => dispatch({ type: 'instance', instance }),
      hoverRule: (rule) => dispatch({ type: 'hoverRule', rule }),
      hoverObjs,
    }),
    [state, facts, flow, stepParts, activeBeat, isPlaying, hovered, select, hoverObjs],
  )
  return <C.Provider value={value}>{children}</C.Provider>
}

export function useSelection(): Ctx {
  const c = useContext(C)
  if (!c) throw new Error('useSelection must be used within SelectionProvider')
  return c
}
