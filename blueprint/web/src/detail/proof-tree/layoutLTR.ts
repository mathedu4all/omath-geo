import type { FlowNode } from '../../types'

export type Measure = (text: string, size: 'body' | 'small') => number

export interface Placed {
  node: FlowNode
  parent: Placed | null
  children: Placed[]
  depth: number
  height: number
  x: number
  y: number
  w: number
  h: number
  cy: number
  lines: string[]
  ruleLines: string[]
}

export interface Band {
  caseId: string
  index: number
  when: string
  y0: number
  y1: number
  x1: number
}

export interface Layout {
  nodes: Placed[]
  width: number
  height: number
  bands: Band[]
}

export const METRICS = {
  maxW: 192,
  padX: 9,
  headH: 17,
  lineH: 17,
  ruleH: 14,
  padY: 7,
  colGap: 46,
  rowGap: 10,
  caseGap: 26,
  pad: 20,
  mergeDx: 14,
}

function wrap(s: string, maxW: number, size: 'body' | 'small', m: Measure): string[] {
  const out: string[] = []
  let cur = ''
  for (const ch of s) {
    if (cur && m(cur + ch, size) > maxW) {
      out.push(cur)
      cur = ch.trimStart()
    } else {
      cur += ch
    }
  }
  if (cur) out.push(cur)
  return out.length ? out : ['']
}

export function layoutTree(root: FlowNode, opts: { leafLeft: boolean; measure: Measure }): Layout {
  const { maxW, padX, headH, lineH, ruleH, padY, colGap, rowGap, caseGap, pad } = METRICS
  const m = opts.measure
  const all: Placed[] = []

  const prep = (n: FlowNode, parent: Placed | null, depth: number): Placed => {
    const lines = wrap(n.text || n.id, maxW - padX * 2, 'body', m)
    const ruleLines = n.rule && n.kind !== 'ref' ? wrap('⟸ ' + n.rule, maxW - padX * 2, 'small', m) : []
    const p: Placed = {
      node: n,
      parent,
      children: [],
      depth,
      height: 0,
      x: 0,
      y: 0,
      w: 0,
      h: 0,
      cy: 0,
      lines,
      ruleLines,
    }
    const head = `${n.case_index ? `Case ${n.case_index} ` : ''}${n.kind} ${n.id}`
    const textW = Math.max(
      ...lines.map((l) => m(l, 'body')),
      m(head, 'small') + 24,
      ...ruleLines.map((l) => m(l, 'small')),
    )
    p.w = Math.max(90, Math.ceil(Math.min(maxW, textW + padX * 2)))
    p.h = padY + headH + lines.length * lineH + ruleLines.length * ruleH + padY
    all.push(p)
    p.children = (n.children ?? []).map((c) => prep(c, p, depth + 1))
    p.height = p.children.length ? 1 + Math.max(...p.children.map((c) => c.height)) : 0
    return p
  }
  const top = prep(root, null, 0)

  const maxD = Math.max(...all.map((p) => p.depth))
  const col = (p: Placed) => (opts.leafLeft ? p.height : maxD - p.depth)
  const nCol = Math.max(...all.map(col)) + 1
  const colW = Array<number>(nCol).fill(0)
  for (const p of all) colW[col(p)] = Math.max(colW[col(p)], p.w)
  const colX: number[] = []
  let x = pad
  for (let c = 0; c < nCol; c++) {
    colX[c] = x
    x += colW[c] + colGap
  }
  for (const p of all) p.x = colX[col(p)] + colW[col(p)] - p.w

  let cursor = pad
  const place = (p: Placed) => {
    if (!p.children.length) {
      p.y = cursor
      cursor += p.h + rowGap
      return
    }
    const start = cursor
    p.children.forEach((c) => {
      if (c.node.case_index && c.node.case_index > 1) cursor += caseGap
      place(c)
    })
    const a = p.children[0]
    const b = p.children[p.children.length - 1]
    p.y = Math.max(start, (a.y + a.h / 2 + b.y + b.h / 2) / 2 - p.h / 2)
    cursor = Math.max(cursor, p.y + p.h + rowGap)
  }
  place(top)
  for (const p of all) p.cy = p.y + p.h / 2

  const bands: Band[] = []
  for (const c of top.children) {
    if (!c.node.case_index) continue
    let y0 = Infinity
    let y1 = -Infinity
    const f = (q: Placed) => {
      y0 = Math.min(y0, q.y)
      y1 = Math.max(y1, q.y + q.h)
      q.children.forEach(f)
    }
    f(c)
    bands.push({
      caseId: c.node.case_id ?? '',
      index: c.node.case_index,
      when: c.node.case_when ?? '',
      y0: y0 - 22,
      y1: y1 + 6,
      x1: c.x + c.w + 10,
    })
  }
  return { nodes: all, width: x - colGap + pad, height: cursor - rowGap + pad, bands }
}

export const mergePoint = (p: Placed) => ({ x: p.x - METRICS.mergeDx, y: p.cy })
