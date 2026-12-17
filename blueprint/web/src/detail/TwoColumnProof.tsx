import { Button, Table, Tag, Typography } from 'antd'
import type { ColumnsType } from 'antd/es/table'
import { useEffect, useMemo, useRef, useState } from 'react'
import { Link } from 'react-router-dom'
import type { AlgebraDerivation, FlowData, FlowRow, Locale } from '../types'
import { C, KIND_LABEL } from './palette'
import { useSelection } from './selection'
import { StepPartsText } from './StepPartsText'

const { Text } = Typography

type Item = { key: string; section?: string; caseSection?: boolean; row?: FlowRow }

const SEC = {
  zh: {
    given: '已知',
    figure: '题图作法',
    construct: '作图',
    proof: '证明',
    casePrefix: '情况',
    conclusion: '结论',
    colId: '编号',
    colStmt: '陈述',
    colReason: '理由',
    expand: '展开推导',
    collapse: '收起推导',
    assumeReason: '分类假设',
  },
  en: {
    given: 'Given',
    figure: 'Figure Setup',
    construct: 'Constructions',
    proof: 'Proof',
    casePrefix: 'Case',
    conclusion: 'Conclusion',
    colId: 'ID',
    colStmt: 'Statement',
    colReason: 'Reason',
    expand: 'Show algebra',
    collapse: 'Hide algebra',
    assumeReason: 'Case assumption',
  },
} as const

function toItems(flow: FlowData, locale: Locale): Item[] {
  const s = SEC[locale]
  const out: Item[] = []
  const section = (title: string, caseSection = false) =>
    out.push({ key: `sec-${out.length}`, section: title, caseSection })
  const add = (r: FlowRow) => out.push({ key: r.id, row: r })
  const main = flow.rows.filter((r) => !r.case_id && r.kind !== 'conclusion')
  const givens = main.filter((r) => r.kind === 'given')
  const figure = main.filter((r) => r.kind === 'figure')
  const cons = main.filter((r) => r.kind === 'construct')
  const steps = main.filter((r) => r.kind === 'step')

  if (givens.length) {
    section(s.given)
    givens.forEach(add)
  }
  if (figure.length) {
    section(s.figure)
    figure.forEach(add)
  }
  if (cons.length) {
    section(s.construct)
    cons.forEach(add)
  }
  if (steps.length) {
    section(s.proof)
    steps.forEach(add)
  }

  const caseIds = [...new Set(flow.rows.filter((r) => r.case_id).map((r) => r.case_id!))]
  for (const cid of caseIds) {
    const rs = flow.rows.filter((r) => r.case_id === cid)
    const head = rs.find((r) => r.kind === 'assume')
    const sep = locale === 'zh' ? '：' : ': '
    section(`${s.casePrefix} ${head?.case_index ?? ''}${sep}${head?.text ?? cid}`, true)
    rs.filter((r) => r.kind !== 'assume').forEach(add)
  }

  flow.rows
    .filter((r) => r.kind === 'conclusion')
    .forEach((r) => {
      section(s.conclusion)
      add(r)
    })
  return out
}

export function DerivationBox({ derivation }: { derivation: AlgebraDerivation }) {
  return (
    <div
      style={{
        marginTop: 6,
        padding: '6px 10px',
        borderRadius: 6,
        background: '#f8fafc',
        border: '1px solid #e2e8f0',
        fontSize: 12,
        lineHeight: 1.6,
      }}
    >
      {derivation.steps.map((s, idx) => (
        <div key={idx} style={{ display: 'flex', alignItems: 'baseline', gap: 6, marginTop: idx ? 2 : 0 }}>
          <Tag
            color={s.tag === 'op' ? 'blue' : s.tag === 'result' ? 'green' : 'default'}
            style={{ marginInlineEnd: 0, fontSize: 11, lineHeight: '16px', flexShrink: 0 }}
          >
            {s.label}
          </Tag>
          <span
            style={{
              fontWeight: s.tag === 'result' ? 600 : 400,
              color: s.tag === 'op' ? '#1d4ed8' : undefined,
              wordBreak: 'break-word',
            }}
          >
            {s.text}
          </span>
        </div>
      ))}
    </div>
  )
}

export default function TwoColumnProof({
  flow,
  locale,
  knownNodeIds,
}: {
  flow: FlowData
  locale: Locale
  knownNodeIds: Set<string>
}) {
  const { state, facts, select } = useSelection()
  const wrapRef = useRef<HTMLDivElement>(null)
  const items = useMemo(() => toItems(flow, locale), [flow, locale])
  const [expanded, setExpanded] = useState<Record<string, boolean>>({})
  const prem = new Set(state.active ? facts.get(state.active)?.premises : [])
  const toggleDeriv = (id: string) => setExpanded((prev) => ({ ...prev, [id]: !prev[id] }))
  const s = SEC[locale]

  useEffect(() => {
    if (state.source !== 'stage' || !state.active || !wrapRef.current) return
    const rowEl = wrapRef.current.querySelector<HTMLElement>(`[data-row-id="${CSS.escape(state.active)}"]`)
    rowEl?.scrollIntoView?.({ block: 'nearest', behavior: 'smooth' })
  }, [state.active, state.source])

  const columns: ColumnsType<Item> = [
    {
      title: s.colId,
      width: 64,
      onCell: (it) => (it.section ? { colSpan: 3 } : {}),
      render: (_, it) =>
        it.section ? (
          <Text strong style={{ color: it.caseSection ? C.assume : C.sub }}>
            {it.section}
          </Text>
        ) : (
          <Text type="secondary" code style={{ fontSize: 11 }}>
            {it.row!.kind === 'conclusion' ? '∴' : it.row!.id}
          </Text>
        ),
    },
    {
      title: s.colStmt,
      onCell: (it) => (it.section ? { colSpan: 0 } : {}),
      render: (_, it) => {
        const r = it.row
        if (!r) return null
        const showDeriv = !!r.derivation && (expanded[r.id] ?? state.active === r.id)
        return (
          <div>
            <StepPartsText stepId={r.id} text={r.text} bold={r.kind === 'conclusion'} />
            {r.derivation && (
              <Button
                type="link"
                size="small"
                style={{ padding: '0 6px', height: 'auto', fontSize: 11 }}
                onClick={(e) => {
                  e.stopPropagation()
                  toggleDeriv(r.id)
                }}
              >
                {showDeriv ? s.collapse : s.expand}
              </Button>
            )}
            {showDeriv && r.derivation && <DerivationBox derivation={r.derivation} />}
          </div>
        )
      },
    },
    {
      title: s.colReason,
      width: 250,
      onCell: (it) => (it.section ? { colSpan: 0 } : {}),
      render: (_, it) => {
        const r = it.row
        if (!r) return null
        const label =
          r.rule ??
          (r.kind === 'assume' ? s.assumeReason : KIND_LABEL[locale][r.kind] ?? '')
        const canLink = !!r.rule_id && knownNodeIds.has(r.rule_id)
        return (
          <span>
            {canLink ? (
              <Link
                to={`/t/${r.rule_id}`}
                onClick={(e) => e.stopPropagation()}
                style={{ color: '#2563eb', fontSize: 12 }}
              >
                {label}
              </Link>
            ) : (
              <Text type="secondary" style={{ fontSize: 12 }}>
                {label}
              </Text>
            )}
            {r.premises?.map((p) => (
              <Tag
                key={p}
                bordered
                style={{
                  marginInlineStart: 4,
                  marginInlineEnd: 0,
                  cursor: 'pointer',
                  fontFamily: 'ui-monospace, Menlo, monospace',
                  fontSize: 11,
                  lineHeight: '16px',
                }}
                onClick={(e) => {
                  e.stopPropagation()
                  select(p, 'two')
                }}
              >
                {p}
              </Tag>
            ))}
          </span>
        )
      },
    },
  ]

  return (
    <div ref={wrapRef} className="two-col-wrap">
      <Table<Item>
        size="small"
        rowKey="key"
        pagination={false}
        columns={columns}
        dataSource={items}
        scroll={{ x: 540 }}
        sticky
        onRow={(it) => ({
          'data-row-id': it.row?.id,
          onClick: () => it.row && select(it.row.id, 'two'),
        style: {
          cursor: it.row ? 'pointer' : undefined,
          background: it.section
            ? it.caseSection
              ? C.assumeBg
              : C.sunken
            : it.row && state.active === it.row.id
              ? C.activeBg
              : it.row && prem.has(it.row.id)
                ? C.premBg
                : undefined,
          boxShadow:
            it.row && state.hoverRule && it.row.rule_id === state.hoverRule
              ? `inset 0 0 0 1.5px ${C.hit}`
              : undefined,
        },
        })}
      />
    </div>
  )
}
