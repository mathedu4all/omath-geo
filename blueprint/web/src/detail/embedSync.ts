import type { FlowData } from '../types'

export const HIGHLIGHT_CLEAR_DELAY_MS = 800
export const HOVER_HIGHLIGHT_COLOR = '#e11d48'
export const DEFAULT_PART_COLOR = '#2563eb'

export type GeoNarrationPart =
  | string
  | {
      text: string
      obj?: string | string[]
      color?: string
      beat?: number
    }

export interface GeoLinePartMeta {
  text?: string
  parts: GeoNarrationPart[]
  beatMs?: number[]
}

export interface GeoTimelineEntry {
  id: string
  kind: 'enter' | 'exit' | 'highlight'
  startMs: number
}

export interface ResolvedParts {
  parts: GeoNarrationPart[]
  beatMs: number[]
}

export function collectStepObjs(parts?: readonly GeoNarrationPart[]): string[] {
  if (!parts?.length) return []
  const seen = new Set<string>()
  for (const p of parts) {
    if (typeof p === 'string' || p.obj === undefined) continue
    for (const id of Array.isArray(p.obj) ? p.obj : [p.obj]) {
      if (id) seen.add(id)
    }
  }
  return [...seen]
}

/**
 * 与 mathcrowd-rst-lib `resolveObjBeats` 对齐：
 * 根据画布这一步的 timeline（入场/高亮 startMs）把带 `obj` 的片段换算成拍序与时间表。
 */
export function resolvePartBeats(
  meta: GeoLinePartMeta,
  timeline: readonly GeoTimelineEntry[],
): ResolvedParts {
  const { parts } = meta
  if (!parts.some((p) => typeof p !== 'string' && p.obj !== undefined)) {
    return { parts, beatMs: meta.beatMs ?? [] }
  }

  const startOf = new Map<string, number>()
  for (const item of timeline) {
    if (item.kind === 'exit') continue
    const prev = startOf.get(item.id)
    if (prev === undefined || item.startMs < prev) startOf.set(item.id, item.startMs)
  }

  const fallback = meta.beatMs ?? []
  const timeOf = parts.map((p) => {
    if (typeof p === 'string') return null
    const ids = p.obj === undefined ? [] : Array.isArray(p.obj) ? p.obj : [p.obj]
    const hits = ids.map((id) => startOf.get(id)).filter((t): t is number => t !== undefined)
    if (hits.length > 0) return Math.min(...hits)
    if (p.beat !== undefined) return fallback[p.beat] ?? 0
    return 0
  })

  const times: number[] = []
  for (const t of timeOf) {
    if (t !== null && !times.some((x) => Math.abs(x - t) < 1)) times.push(t)
  }
  times.sort((a, b) => a - b)

  const resolved = parts.map((p, i) => {
    if (typeof p === 'string') return p
    const t = timeOf[i]
    const beat = t === null ? undefined : times.findIndex((x) => Math.abs(x - t) < 1)
    return beat !== undefined && beat >= 0 ? { ...p, beat } : p
  })
  return { parts: resolved, beatMs: times }
}

/**
 * 把无动画的行（如 given 或纯代数推导）映射到它之前最近的动画步，
 * 与 ViewerWithText 的 `anchorOfLine` 行为一致。
 */
export function resolveAnchorStepId(
  flow: FlowData | null,
  stepIds: readonly string[],
  rowId: string | null,
): string | null {
  if (!rowId) return null
  if (stepIds.length === 0) return rowId
  if (stepIds.includes(rowId)) return rowId
  if (!flow?.rows?.length) return null

  const stepSet = new Set(stepIds)
  const firstAnimated = flow.rows.find((r) => stepSet.has(r.id))?.id ?? null
  let prevAnimated: string | null = null
  for (const r of flow.rows) {
    if (stepSet.has(r.id)) prevAnimated = r.id
    if (r.id === rowId) return prevAnimated ?? firstAnimated
  }
  return null
}

export interface SlicedPart {
  text: string
  objIds: string[]
  objKey: string | null
  color: string
  beat?: number
}

/**
 * 将 `parts` 按行文本切片，供 SVG ProofTree `<tspan>` 高亮使用。
 */
export function slicePartsByLines(
  parts: readonly GeoNarrationPart[],
  fullText: string,
  lines: readonly string[],
): SlicedPart[][] | null {
  const joined = parts.map((p) => (typeof p === 'string' ? p : p.text)).join('')
  if (joined !== fullText) return null

  type Span = { start: number; end: number; objIds: string[]; objKey: string | null; color: string; beat?: number }
  const spans: Span[] = []
  let pos = 0
  for (const p of parts) {
    if (typeof p === 'string') {
      spans.push({ start: pos, end: pos + p.length, objIds: [], objKey: null, color: DEFAULT_PART_COLOR })
      pos += p.length
    } else {
      const objIds = p.obj === undefined ? [] : Array.isArray(p.obj) ? p.obj : [p.obj]
      spans.push({
        start: pos,
        end: pos + p.text.length,
        objIds,
        objKey: objIds.length ? objIds.join(' ') : null,
        color: p.color ?? DEFAULT_PART_COLOR,
        beat: p.beat,
      })
      pos += p.text.length
    }
  }

  let cursor = 0
  const out: SlicedPart[][] = []
  for (const line of lines) {
    const idx = fullText.indexOf(line, cursor)
    if (idx < 0) return null
    const lineStart = idx
    const lineEnd = idx + line.length
    cursor = lineEnd

    const row: SlicedPart[] = []
    for (const s of spans) {
      const a = Math.max(lineStart, s.start)
      const b = Math.min(lineEnd, s.end)
      if (a < b) {
        row.push({
          text: fullText.slice(a, b),
          objIds: s.objIds,
          objKey: s.objKey,
          color: s.color,
          beat: s.beat,
        })
      }
    }
    out.push(row)
  }
  return out
}
