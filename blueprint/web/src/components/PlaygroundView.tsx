import { useEffect, useState } from 'react'
import type { Locale } from '../types'
import { UI } from '../i18n'

interface Props {
  locale: Locale
}

interface QuotaInfo {
  limit: number
  used: number
  remaining: number
  unlimited: boolean
  reset_at: string
}

interface VerifyResponse {
  ok: boolean
  id?: string
  category: string
  gap_type?: string
  missing_symbol?: string
  line?: number
  detail?: string
  hint?: string
  lean_code?: string
  steps_total?: number
  steps_exported?: number
  note?: string
  tier?: string
  quota?: QuotaInfo
}

const PRESETS: { id: string; labelEn: string; labelZh: string; thm: string }[] = [
  {
    id: 'isosceles_ok',
    labelEn: 'Valid Proof (Isosceles)',
    labelZh: '合法证明示例（等腰判定）',
    thm: `theorem demo_isosceles(A, B, C)
  objects   :
    point A, B, C
  premise   : ncoll(A, B, C)
  premise   : eqangle(∠A:B:C, ∠A:C:B)
  conclude  : cong(A-B, A-C)
  topic     : isosceles_triangle
  kind      : theorem
  proof     :
    prove : cong(A-B, A-C)
    step s1 : cong(A-B, A-C) by isosceles_triangle_judgment_angle_equal [h1, h2]
    derive cong(A-B, A-C)
`,
  },
  {
    id: 'missing_premise',
    labelEn: 'Missing Premise Error',
    labelZh: '缺前提诊断示例',
    thm: `theorem demo_missing_premise(A, B, C)
  objects   :
    point A, B, C
  premise   : eqangle(∠A:B:C, ∠A:C:B)
  conclude  : cong(A-B, A-C)
  topic     : isosceles_triangle
  kind      : theorem
  proof     :
    prove : cong(A-B, A-C)
    step s1 : cong(A-B, A-C) by isosceles_triangle_judgment_angle_equal [h1]
    derive cong(A-B, A-C)
`,
  },
  {
    id: 'missing_predicate',
    labelEn: 'Missing Predicate (DSL Gap)',
    labelZh: '谓词不足诊断示例（DSL 缺口）',
    thm: `theorem demo_missing_pred(A, B, C, D)
  objects   :
    point A, B, C, D
  premise   : harmonic_bundle(A, B, C, D)
  conclude  : same_point(A, A)
  topic     : line
  kind      : theorem
  proof     :
    prove : same_point(A, A)
    derive same_point(A, A)
`,
  },
]

const API_BASE = ((import.meta as { env?: Record<string, string> }).env?.VITE_VERIFY_API_URL || '').replace(/\/$/, '')

export function PlaygroundView({ locale }: Props) {
  const t = UI[locale]
  const [thmText, setThmText] = useState(PRESETS[0].thm)
  const [apiKey, setApiKey] = useState('')
  const [loading, setLoading] = useState(false)
  const [copied, setCopied] = useState(false)
  const [quota, setQuota] = useState<QuotaInfo | null>(null)
  const [result, setResult] = useState<VerifyResponse | null>(null)

  const fetchQuota = async (key: string) => {
    try {
      const headers: Record<string, string> = {}
      if (key.trim()) headers.Authorization = `Bearer ${key.trim()}`
      const resp = await fetch(`${API_BASE}/api/quota`, { headers })
      if (resp.ok) {
        const data = await resp.json()
        if (data?.quota) setQuota(data.quota)
      }
    } catch {
      // Ignore if API backend is not mounted on current dev origin
    }
  }

  useEffect(() => {
    fetchQuota(apiKey)
  }, [])

  const handleCompile = async () => {
    setLoading(true)
    setCopied(false)
    try {
      const headers: Record<string, string> = { 'Content-Type': 'application/json' }
      if (apiKey.trim()) headers.Authorization = `Bearer ${apiKey.trim()}`
      const resp = await fetch(`${API_BASE}/api/verify`, {
        method: 'POST',
        headers,
        body: JSON.stringify({ thm: thmText }),
      })
      const data: VerifyResponse = await resp.json()
      setResult(data)
      if (data.quota) setQuota(data.quota)
    } catch (err) {
      setResult({
        ok: false,
        category: 'network_error',
        gap_type: 'network_error',
        detail: String(err),
        hint: locale === 'zh'
          ? '无法连接转写 API 服务，请确认 /api/verify 已部署或检查网络。'
          : 'Unable to reach /api/verify. Ensure the Verify API container is running.',
      })
    } finally {
      setLoading(false)
    }
  }

  const copyLean = () => {
    if (!result?.lean_code) return
    navigator.clipboard.writeText(result.lean_code).then(() => {
      setCopied(true)
      setTimeout(() => setCopied(false), 1500)
    })
  }

  return (
    <div className="page-scroll">
      <div className="container">
        <div className="track-section" style={{ marginBottom: 16 }}>
          <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', flexWrap: 'wrap', gap: 10 }}>
            <div>
              <h2 style={{ marginBottom: 4 }}>{t.playgroundTitle}</h2>
              <p style={{ margin: 0, fontSize: 13, color: '#475569' }}>{t.playgroundSubtitle}</p>
            </div>
            {quota && (
              <span className="badge" style={{ color: '#0f766e', background: '#ccfbf1', borderColor: '#0d9488' }}>
                {quota.unlimited
                  ? (locale === 'zh' ? '商业版额度：不限次' : 'Commercial Tier: Unlimited')
                  : (locale === 'zh'
                    ? `今日剩余配额：${quota.remaining} / ${quota.limit}`
                    : `Daily Quota: ${quota.remaining} / ${quota.limit} left`)}
              </span>
            )}
          </div>

          <div style={{ display: 'flex', gap: 8, flexWrap: 'wrap', marginTop: 12, alignItems: 'center' }}>
            <span style={{ fontSize: 12, color: '#64748b' }}>{locale === 'zh' ? '预设示例：' : 'Presets:'}</span>
            {PRESETS.map((p) => (
              <button
                key={p.id}
                className="chip"
                onClick={() => {
                  setThmText(p.thm)
                  setResult(null)
                }}
              >
                {locale === 'zh' ? p.labelZh : p.labelEn}
              </button>
            ))}
          </div>
        </div>

        <div style={{ display: 'grid', gridTemplateColumns: 'repeat(auto-fit, minmax(360px, 1fr))', gap: 16 }}>
          <div className="track-section" style={{ marginBottom: 0 }}>
            <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: 8 }}>
              <strong>{locale === 'zh' ? '.thm 源码输入' : '.thm DSL Input'}</strong>
              <input
                type="password"
                value={apiKey}
                onChange={(e) => setApiKey(e.target.value)}
                placeholder={locale === 'zh' ? '可选：商业版 Bearer API Key' : 'Optional: Commercial API Key'}
                style={{ fontSize: 12, padding: '4px 8px', border: '1px solid #cbd5e1', borderRadius: 6, width: 210 }}
              />
            </div>
            <textarea
              value={thmText}
              onChange={(e) => setThmText(e.target.value)}
              spellCheck={false}
              rows={18}
              style={{
                width: '100%',
                fontFamily: 'ui-monospace, SFMono-Regular, Menlo, Consolas, monospace',
                fontSize: 12.5,
                lineHeight: 1.5,
                padding: 12,
                borderRadius: 8,
                border: '1px solid #cbd5e1',
                background: '#f8fafc',
                boxSizing: 'border-box',
              }}
            />
            <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginTop: 10 }}>
              <span style={{ fontSize: 12, color: '#64748b' }}>
                {locale === 'zh'
                  ? '注：本 API 仅执行 .thm → Lean 4 确定性转写，不执行 lake build。'
                  : 'Note: Elaborates .thm → Lean 4 only (no server-side Lean execution).'}
              </span>
              <button className="btn primary" onClick={handleCompile} disabled={loading}>
                {loading
                  ? (locale === 'zh' ? '转写中…' : 'Compiling…')
                  : (locale === 'zh' ? '转写为 Lean 4' : 'Compile to Lean 4')}
              </button>
            </div>
          </div>

          <div className="track-section" style={{ marginBottom: 0 }}>
            <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', marginBottom: 8 }}>
              <strong>{locale === 'zh' ? '转写结果与诊断' : 'Elaboration Output & Diagnostics'}</strong>
              {result?.ok && result.lean_code && (
                <button className="chip" onClick={copyLean}>
                  {copied ? t.copied : t.copyCode}
                </button>
              )}
            </div>

            {!result && (
              <div style={{ padding: 20, color: '#64748b', fontSize: 13, background: '#f8fafc', borderRadius: 8 }}>
                {locale === 'zh'
                  ? '点击左侧「转写为 Lean 4」，即可实时查看生成的零 sorry / 零 SMT Lean 4 证明代码，或精准的谓词缺口 / 缺前提诊断。'
                  : 'Click "Compile to Lean 4" to inspect the generated search-free Lean 4 code or structured predicate-gap / missing-premise diagnostics.'}
              </div>
            )}

            {result && result.ok && (
              <div>
                <div style={{ marginBottom: 8, display: 'flex', gap: 8, flexWrap: 'wrap', alignItems: 'center' }}>
                  <span className="badge" style={{ color: '#15803d', background: '#dcfce7', borderColor: '#16a34a' }}>
                    {locale === 'zh' ? '转写成功（零 sorry / 零 SMT）' : 'Elaborated (Zero sorry / Zero SMT)'}
                  </span>
                  {typeof result.steps_exported === 'number' && (
                    <span style={{ fontSize: 12, color: '#475569' }}>
                      {result.steps_exported}/{result.steps_total} steps
                    </span>
                  )}
                </div>
                <pre className="code-block" style={{ maxHeight: 380, overflow: 'auto' }}>
                  {result.lean_code}
                </pre>
              </div>
            )}

            {result && !result.ok && (
              <div
                style={{
                  padding: 14,
                  borderRadius: 8,
                  border: `1px solid ${result.gap_type === 'dsl_vocabulary_gap' ? '#d97706' : '#dc2626'}`,
                  background: result.gap_type === 'dsl_vocabulary_gap' ? '#fffbeb' : '#fef2f2',
                }}
              >
                <div style={{ display: 'flex', gap: 8, alignItems: 'center', flexWrap: 'wrap', marginBottom: 8 }}>
                  <span
                    className="badge"
                    style={{
                      color: result.gap_type === 'dsl_vocabulary_gap' ? '#b45309' : '#b91c1c',
                      background: '#ffffff',
                      borderColor: result.gap_type === 'dsl_vocabulary_gap' ? '#f59e0b' : '#ef4444',
                    }}
                  >
                    {result.gap_type === 'dsl_vocabulary_gap'
                      ? (locale === 'zh' ? 'DSL 词表缺口（谓词/构造未登记）' : 'DSL Vocabulary Gap')
                      : result.gap_type === 'compiler_gap'
                        ? (locale === 'zh' ? '编译器能力边界' : 'Compiler Gap')
                        : result.gap_type === 'rate_limited'
                          ? (locale === 'zh' ? '配额已达上限' : 'Rate Limited')
                          : (locale === 'zh' ? '证明 / 语法错误' : 'Proof / Syntax Error')}
                  </span>
                  <code style={{ fontSize: 12 }}>{result.category}</code>
                  {result.missing_symbol && <code style={{ fontSize: 12 }}>symbol={result.missing_symbol}</code>}
                </div>
                <pre style={{ whiteSpace: 'pre-wrap', margin: '0 0 8px', fontSize: 12.5, color: '#1e293b' }}>
                  {result.detail}
                </pre>
                {result.hint && (
                  <p style={{ margin: 0, fontSize: 12.5, color: '#475569' }}>
                    <strong>{locale === 'zh' ? '建议：' : 'Hint: '}</strong>
                    {result.hint}
                  </p>
                )}
              </div>
            )}
          </div>
        </div>
      </div>
    </div>
  )
}
