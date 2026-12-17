import type { FlowKind, Locale } from '../types'

export const C = {
  active: '#1677ff',
  activeBg: '#e6f4ff',
  prem: '#0891b2',
  premBg: '#ecfeff',
  hit: '#ea580c',
  hitBg: '#fff7ed',
  given: '#16a34a',
  givenBg: '#f0fdf4',
  construct: '#475569',
  constructBg: '#f1f5f9',
  assume: '#d97706',
  assumeBg: '#fffbeb',
  contra: '#dc2626',
  contraBg: '#fef2f2',
  line: '#d1d5db',
  text: '#1f2937',
  sub: '#6b7280',
  faint: '#9ca3af',
  bg: '#ffffff',
  sunken: '#f8fafc',
} as const

export const KIND_LABEL: Record<Locale, Record<FlowKind, string>> = {
  zh: {
    given: '已知',
    construct: '作图',
    figure: '题图',
    assume: '假设',
    axiom: '自明',
    step: '推理',
    ref: '见前',
    contra: '矛盾',
    conclusion: '结论',
  },
  en: {
    given: 'Given',
    construct: 'Construct',
    figure: 'Figure',
    assume: 'Assume',
    axiom: 'Axiom',
    step: 'Step',
    ref: 'Ref',
    contra: 'Contra',
    conclusion: 'Goal',
  },
}

export const kindColor = (k: FlowKind): { fg: string; bg: string } => {
  switch (k) {
    case 'given':
      return { fg: C.given, bg: C.givenBg }
    case 'construct':
      return { fg: C.construct, bg: C.constructBg }
    case 'assume':
      return { fg: C.assume, bg: C.assumeBg }
    case 'contra':
      return { fg: C.contra, bg: C.contraBg }
    default:
      return { fg: C.faint, bg: C.bg }
  }
}
