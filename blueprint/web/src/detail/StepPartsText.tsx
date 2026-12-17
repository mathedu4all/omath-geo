import { useMemo } from 'react'
import {
  collectStepObjs,
  DEFAULT_PART_COLOR,
  HOVER_HIGHLIGHT_COLOR,
} from './embedSync'
import { canon, useSelection } from './selection'

export function StepPartsText({
  stepId,
  text,
  bold = false,
}: {
  stepId: string
  text: string
  bold?: boolean
}) {
  const { flow, state, stepParts, activeBeat, isPlaying, hovered, hoverObjs } = useSelection()
  const meta = stepParts?.[stepId]
  const activeStepId = canon(flow, state.active)
  const isActive = state.active === stepId || activeStepId === stepId

  const parts = useMemo(() => {
    if (!meta?.parts?.length) return null
    const joined = meta.parts.map((p) => (typeof p === 'string' ? p : p.text)).join('')
    return joined === text ? meta.parts : null
  }, [meta, text])

  const stepAllObjs = useMemo(() => collectStepObjs(meta?.parts), [meta])
  const stepHovered = !isPlaying && hovered?.stepId === stepId

  if (!parts) {
    return (
      <span
        onMouseEnter={stepAllObjs.length ? () => hoverObjs(stepId, stepAllObjs, null) : undefined}
        onMouseLeave={stepAllObjs.length ? () => hoverObjs(null, null, null) : undefined}
        style={{ fontWeight: bold ? 600 : 400 }}
      >
        {text}
      </span>
    )
  }

  return (
    <span
      onMouseEnter={stepAllObjs.length ? () => hoverObjs(stepId, stepAllObjs, null) : undefined}
      onMouseLeave={stepAllObjs.length ? () => hoverObjs(null, null, null) : undefined}
      style={{ fontWeight: bold ? 600 : 400 }}
    >
      {parts.map((part, idx) => {
        if (typeof part === 'string') return part
        const objIds = part.obj === undefined ? [] : Array.isArray(part.obj) ? part.obj : [part.obj]
        const objKey = objIds.length ? objIds.join(' ') : null
        const isPartHover =
          stepHovered && objKey !== null && (hovered?.objKey === objKey || hovered?.objKey === null)
        const isBeatNow = !stepHovered && isActive && activeBeat !== null && part.beat === activeBeat
        const lit = isPartHover || isBeatNow
        const color = isPartHover ? HOVER_HIGHLIGHT_COLOR : (part.color ?? DEFAULT_PART_COLOR)

        return (
          <span
            key={idx}
            data-obj={objKey ?? undefined}
            onMouseEnter={
              objKey !== null
                ? (e) => {
                    e.stopPropagation()
                    hoverObjs(stepId, objIds, objKey)
                  }
                : undefined
            }
            onMouseLeave={
              objKey !== null
                ? (e) => {
                    e.stopPropagation()
                    if (stepAllObjs.length) hoverObjs(stepId, stepAllObjs, null)
                    else hoverObjs(null, null, null)
                  }
                : undefined
            }
            style={{
              padding: '0 2px',
              borderRadius: 4,
              fontWeight: lit ? 700 : bold ? 600 : undefined,
              color: lit ? color : undefined,
              background: lit ? `${color}2e` : 'transparent',
              transition: 'background .2s, color .2s',
            }}
          >
            {part.text}
          </span>
        )
      })}
    </span>
  )
}
