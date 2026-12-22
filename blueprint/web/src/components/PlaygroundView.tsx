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

interface StepDiagnosis {
  step_id: string
  line?: number
  dsl_line: string
  verdict: string
  l1_pass_count: number
  l1_total: number
  missing_premises?: string[]
  detail: string
  fix_hint?: string
}

interface DiagnoseSummary {
  total_steps: number
  verified_explicit: number
  verified_modulo_implicit: number
  substantive_gap: number
  claim_false: number
  scope_narrowing: number
}

interface VerifyResponse {
  ok: boolean
  id?: string
  category: string
  status?: string
  suggested_grade?: string
  summary?: DiagnoseSummary
  steps?: StepDiagnosis[]
  gap_type?: string
  missing_symbol?: string
  line?: number
  step_id?: string
  step_source?: string
  missing_premises?: string[]
  detail?: string
  hint?: string
  report_url?: string
  contribute_url?: string
  lean_code?: string
  steps_total?: number
  steps_exported?: number
  note?: string
  tier?: string
  quota?: QuotaInfo
}

type ApiMode = 'diagnose' | 'verify'

const PRESETS: { id: string; mode: ApiMode; labelEn: string; labelZh: string; thm: string }[] = [
  {
    id: 'diag_false',
    mode: 'diagnose',
    labelEn: 'False Claim (Counterexample)',
    labelZh: '伪命题反例诊断',
    thm: `theorem demo_diag_false(A, B, C)
  objects   :
    point A, B, C
  premise   : ncoll(A, B, C)
  conclude  : cong(A-B, A-C)
  topic     : triangle
  kind      : theorem
  proof     :
    prove : cong(A-B, A-C)
    step s1 : cong(A-B, A-C) by algebra [h1]
    derive cong(A-B, A-C)
`,
  },
  {
    id: 'diag_gap',
    mode: 'diagnose',
    labelEn: 'Substantive Gap (Skipped Step)',
    labelZh: '跳步 / 缺依据诊断',
    thm: `theorem demo_diag_gap(A, B, M)
  objects   :
    point A, B, M
  premise   : midp(M, A, B)
  conclude  : cong(A-M, M-B)
  topic     : midpoint
  kind      : theorem
  witness   :
    point A, B
    point M : midpoint(A, B)
  proof     :
    prove : cong(A-M, M-B)
    step s1 : cong(A-M, M-B) by algebra []
    derive cong(A-M, M-B)
`,
  },
  {
    id: 'diag_ok',
    mode: 'diagnose',
    labelEn: 'Valid Proof (Verified)',
    labelZh: '合法证明通过',
    thm: `theorem demo_diag_ok(A, B, M)
  objects   :
    point A, B, M
  premise   : |A-B| > 0
  premise   : midp(M, A, B)
  conclude  : cong(A-M, M-B)
  topic     : midpoint
  kind      : theorem
  witness   :
    point A, B
    point M : midpoint(A, B)
  proof     :
    prove : cong(A-M, M-B)
    step s1 : cong(A-M, M-B) by midpoint_def [h2]
    derive cong(A-M, M-B)
`,
  },
  {
    id: 'isosceles_ok',
    mode: 'verify',
    labelEn: 'Valid Proof → Lean 4',
    labelZh: '合法证明 → Lean 4',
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
    mode: 'verify',
    labelEn: 'Missing Premise Error',
    labelZh: '缺前提诊断',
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
    mode: 'verify',
    labelEn: 'Missing Predicate (DSL Gap)',
    labelZh: '谓词不足（DSL 缺口）',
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

const MCP_CONFIG_SNIPPET = `{
  "mcpServers": {
    "omathgeo": {
      "type": "http",
      "url": "https://geo.omath.fun/mcp"
    }
  }
}`

const AGENT_PROMPT_ZH = `请帮我接入 OMathGeo 几何证明诊断工具，并校验/诊断下面这道题和解答：
1. 配置远程 MCP（无需克隆仓库）：在当前客户端添加 HTTP MCP \`omathgeo\`，URL 为 \`https://geo.omath.fun/mcp\`；并参考 https://github.com/mathedu4all/omath-geo/blob/main/skills/omathgeo-proof-check/SKILL.md 的工作流（也可运行 \`npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check\` 安装）。
2. 严格忠实转写我的题目与证明过程为 .thm DSL（绝不替我偷偷补跳步或改对错误）：
   - 先用 \`lookup_geometry\` / \`search_rules\` 查准谓词与定理 ID，再用 \`check_dsl_syntax\` 预检；
   - 检验任意解题过程对错调用 \`diagnose_proof\`；提交定理库 PR 调用 \`verify_theorem\` 拿 Lean 4 代码。
3. 解读 API 返回的每一步诊断结论（\`CLAIM_FALSE\` 反例 / \`SUBSTANTIVE_GAP\` 跳步 / \`SCOPE_NARROWING\` 特例化 / 隐含通过）以及修改建议。

【把你的几何题目与解答贴在这里】`

const AGENT_PROMPT_EN = `Set up OMathGeo for geometry proof diagnostics and check my proof:
1. Configure the zero-clone remote HTTP MCP server \`omathgeo\` at \`https://geo.omath.fun/mcp\`, and follow the \`omathgeo-proof-check\` skill workflow (install via \`npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check\` or read https://github.com/mathedu4all/omath-geo/blob/main/skills/omathgeo-proof-check/SKILL.md).
2. Faithfully transcribe the geometry problem and my proof below into .thm DSL without silently fixing mistakes or filling skipped steps:
   - Use \`lookup_geometry\`, \`search_rules\`, and \`check_dsl_syntax\` first;
   - Call \`diagnose_proof\` to grade/diagnose arbitrary proofs, or \`verify_theorem\` for theorem-library PRs.
3. Interpret the API response (step-level \`CLAIM_FALSE\`, \`SUBSTANTIVE_GAP\`, \`SCOPE_NARROWING\`, counterexamples, and \`fix_hint\`) and explain how to fix the proof.

[Paste your geometry problem & proof here]`

const VERDICT_COLORS: Record<string, { color: string; bg: string; border: string }> = {
  VERIFIED_EXPLICIT: { color: '#15803d', bg: '#dcfce7', border: '#16a34a' },
  VERIFIED_MODULO_IMPLICIT: { color: '#0369a1', bg: '#e0f2fe', border: '#0284c7' },
  SUBSTANTIVE_GAP: { color: '#b45309', bg: '#fef3c7', border: '#d97706' },
  CLAIM_FALSE: { color: '#b91c1c', bg: '#fee2e2', border: '#dc2626' },
  SCOPE_NARROWING: { color: '#7c2d12', bg: '#ffedd5', border: '#ea580c' },
}

const API_BASE = ((import.meta as { env?: Record<string, string> }).env?.VITE_VERIFY_API_URL || '').replace(/\/$/, '')

export function PlaygroundView({ locale }: Props) {
  const t = UI[locale]
  const [mode, setMode] = useState<ApiMode>('diagnose')
  const [thmText, setThmText] = useState(PRESETS[0].thm)
  const [apiKey, setApiKey] = useState('')
  const [loading, setLoading] = useState(false)
  const [copied, setCopied] = useState(false)
  const [copiedMcp, setCopiedMcp] = useState(false)
  const [copiedPrompt, setCopiedPrompt] = useState(false)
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

  const switchMode = (next: ApiMode) => {
    setMode(next)
    setResult(null)
    const first = PRESETS.find((p) => p.mode === next)
    if (first) setThmText(first.thm)
  }

  const handleRun = async () => {
    setLoading(true)
    setCopied(false)
    const endpoint = mode === 'diagnose' ? '/api/diagnose' : '/api/verify'
    const payload = mode === 'diagnose'
      ? { thm: thmText, n_instances: 3, include_lean: true }
      : { thm: thmText }
    try {
      const headers: Record<string, string> = { 'Content-Type': 'application/json' }
      if (apiKey.trim()) headers.Authorization = `Bearer ${apiKey.trim()}`
      const resp = await fetch(`${API_BASE}${endpoint}`, {
        method: 'POST',
        headers,
        body: JSON.stringify(payload),
      })
      const rawText = await resp.text()
      let data: VerifyResponse
      try {
        data = JSON.parse(rawText)
      } catch {
        setResult({
          ok: false,
          category: `http_${resp.status}`,
          gap_type: 'network_error',
          detail: `HTTP ${resp.status} ${resp.statusText}: ${rawText.slice(0, 200)}`,
          hint: locale === 'zh'
            ? `服务端未返回 JSON（${endpoint} 可能尚未部署或网关路由未更新）。`
            : `Non-JSON response from ${endpoint} (check deployment or gateway routing).`,
        })
        return
      }
      setResult(data)
      if (data.quota) setQuota(data.quota)
    } catch (err) {
      setResult({
        ok: false,
        category: 'network_error',
        gap_type: 'network_error',
        detail: String(err),
        hint: locale === 'zh'
          ? `无法连接 ${endpoint} 服务，请确认 API 已部署或检查网络。`
          : `Unable to reach ${endpoint}. Ensure the API server is running.`,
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

  const copyMcp = () => {
    navigator.clipboard.writeText(MCP_CONFIG_SNIPPET).then(() => {
      setCopiedMcp(true)
      setTimeout(() => setCopiedMcp(false), 1500)
    })
  }

  const agentPrompt = locale === 'zh' ? AGENT_PROMPT_ZH : AGENT_PROMPT_EN
  const copyPrompt = () => {
    navigator.clipboard.writeText(agentPrompt).then(() => {
      setCopiedPrompt(true)
      setTimeout(() => setCopiedPrompt(false), 1500)
    })
  }

  const modePresets = PRESETS.filter((p) => p.mode === mode)

  return (
    <div className="page-scroll">
      <div className="container">
        <div className="track-section" style={{ marginBottom: 16 }}>
          <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', flexWrap: 'wrap', gap: 10 }}>
            <div>
              <h1 className="playground-title">{t.playgroundTitle}</h1>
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
            <button
              className={`btn ${mode === 'diagnose' ? 'primary' : ''}`}
              style={{ padding: '5px 12px', fontSize: 12.5 }}
              onClick={() => switchMode('diagnose')}
            >
              {locale === 'zh' ? '证明过程诊断 (/api/diagnose)' : 'Proof Diagnostics (/api/diagnose)'}
            </button>
            <button
              className={`btn ${mode === 'verify' ? 'primary' : ''}`}
              style={{ padding: '5px 12px', fontSize: 12.5 }}
              onClick={() => switchMode('verify')}
            >
              {locale === 'zh' ? '定理入库编译 (/api/verify → Lean 4)' : 'Theorem Verify (/api/verify → Lean 4)'}
            </button>
            <span style={{ fontSize: 12, color: '#64748b', marginLeft: 8 }}>{locale === 'zh' ? '预设示例：' : 'Presets:'}</span>
            {modePresets.map((p) => (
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

        <div className="playground-grid">
          <div className="track-section" style={{ marginBottom: 0 }}>
            <div className="playground-pane-head">
              <strong>{locale === 'zh' ? '.thm 源码输入' : '.thm DSL Input'}</strong>
              <input
                type="password"
                className="playground-key-input"
                value={apiKey}
                onChange={(e) => setApiKey(e.target.value)}
                placeholder={locale === 'zh' ? '可选：Bearer API Key' : 'Optional: Bearer API Key'}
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
            <div className="playground-pane-foot">
              <span style={{ fontSize: 12, color: '#64748b' }}>
                {locale === 'zh'
                  ? '纯内存运行，不落盘、不用于训练、不适用 CLA。'
                  : 'In-memory only: never stored, never used for training, excluded from CLA.'}
              </span>
              <button className="btn primary" onClick={handleRun} disabled={loading}>
                {loading
                  ? (locale === 'zh' ? '运行中…' : 'Running…')
                  : mode === 'diagnose'
                    ? (locale === 'zh' ? '运行步级诊断' : 'Run Diagnostics')
                    : (locale === 'zh' ? '转写为 Lean 4' : 'Compile to Lean 4')}
              </button>
            </div>
          </div>

          <div className="track-section" style={{ marginBottom: 0 }}>
            <div className="playground-pane-head">
              <strong>{locale === 'zh' ? '诊断明细与 Lean 4 输出' : 'Diagnostics & Lean 4 Output'}</strong>
              {result?.lean_code && (
                <button className="chip" onClick={copyLean}>
                  {copied ? t.copied : t.copyCode}
                </button>
              )}
            </div>

            {!result && (
              <div style={{ padding: 20, color: '#64748b', fontSize: 13, background: '#f8fafc', borderRadius: 8 }}>
                {mode === 'diagnose'
                  ? (locale === 'zh'
                    ? '点击「运行步级诊断」，引擎将联合规则检查与 SymPy 多实例反例探测，精准标出每一步属于 VERIFIED / SUBSTANTIVE_GAP / CLAIM_FALSE。'
                    : 'Click "Run Diagnostics" to run rule checking + multi-instance counterexample probing across every proof step.')
                  : (locale === 'zh'
                    ? '点击「转写为 Lean 4」，即可实时查看生成的零 sorry / 零 SMT Lean 4 证明代码，或精准的谓词缺口 / 缺前提诊断。'
                    : 'Click "Compile to Lean 4" to inspect the generated search-free Lean 4 code or structured predicate-gap / missing-premise diagnostics.')}
              </div>
            )}

            {result && result.category === 'diagnosed' && (
              <div style={{ display: 'flex', flexDirection: 'column', gap: 10 }}>
                <div style={{ display: 'flex', gap: 8, flexWrap: 'wrap', alignItems: 'center' }}>
                  <span
                    className="badge"
                    style={{
                      color: result.ok ? '#15803d' : '#b91c1c',
                      background: result.ok ? '#dcfce7' : '#fee2e2',
                      borderColor: result.ok ? '#16a34a' : '#dc2626',
                    }}
                  >
                    {result.suggested_grade || result.status}
                  </span>
                  {result.summary && (
                    <span style={{ fontSize: 12, color: '#475569' }}>
                      {locale === 'zh'
                        ? `共 ${result.summary.total_steps} 步：显式通过 ${result.summary.verified_explicit} · 隐含通过 ${result.summary.verified_modulo_implicit} · 跳步/缺依据 ${result.summary.substantive_gap} · 伪命题 ${result.summary.claim_false}`
                        : `${result.summary.total_steps} steps: ${result.summary.verified_explicit} explicit · ${result.summary.verified_modulo_implicit} modulo-implicit · ${result.summary.substantive_gap} gap · ${result.summary.claim_false} false`}
                    </span>
                  )}
                </div>

                {result.steps && result.steps.length > 0 && (
                  <div style={{ display: 'flex', flexDirection: 'column', gap: 8 }}>
                    {result.steps.map((st) => {
                      const c = VERDICT_COLORS[st.verdict] || { color: '#334155', bg: '#f1f5f9', border: '#cbd5e1' }
                      return (
                        <div
                          key={st.step_id}
                          style={{
                            padding: '10px 12px',
                            borderRadius: 8,
                            border: `1px solid ${c.border}`,
                            background: c.bg,
                            fontSize: 12.5,
                          }}
                        >
                          <div style={{ display: 'flex', justifyContent: 'space-between', gap: 8, flexWrap: 'wrap', marginBottom: 4 }}>
                            <code>
                              {st.line ? `L${st.line} · ` : ''}
                              {st.dsl_line}
                            </code>
                            <span className="badge" style={{ color: c.color, background: '#fff', borderColor: c.border }}>
                              {st.verdict} ({st.l1_pass_count}/{st.l1_total})
                            </span>
                          </div>
                          <div style={{ color: '#1e293b' }}>{st.detail}</div>
                          {st.fix_hint && (
                            <div style={{ color: '#475569', marginTop: 4 }}>
                              <strong>{locale === 'zh' ? '修复建议：' : 'Fix hint: '}</strong>
                              {st.fix_hint}
                            </div>
                          )}
                        </div>
                      )
                    })}
                  </div>
                )}

                {result.lean_code && (
                  <pre className="code-block" style={{ maxHeight: 260, overflow: 'auto', marginTop: 4 }}>
                    {result.lean_code}
                  </pre>
                )}
              </div>
            )}

            {result && result.category !== 'diagnosed' && result.ok && (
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

            {result && result.category !== 'diagnosed' && !result.ok && (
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
                  {result.line ? <code style={{ fontSize: 12 }}>line={result.line}</code> : null}
                  {result.step_id ? <code style={{ fontSize: 12 }}>step={result.step_id}</code> : null}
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
                {(result.report_url || result.gap_type === 'dsl_vocabulary_gap' || result.gap_type === 'compiler_gap' || result.category === 'unknown_rule') && (
                  <div style={{ display: 'flex', gap: 8, flexWrap: 'wrap', marginTop: 10 }}>
                    <a
                      className="btn primary"
                      style={{ padding: '4px 10px', fontSize: 12 }}
                      href={result.report_url || 'https://github.com/mathedu4all/omath-geo/issues/new?template=feature_request.yml'}
                      target="_blank"
                      rel="noreferrer"
                    >
                      {locale === 'zh' ? '去 GitHub 提交缺口 Issue →' : 'Report Gap on GitHub →'}
                    </a>
                    <a
                      className="btn"
                      style={{ padding: '4px 10px', fontSize: 12 }}
                      href={result.contribute_url || 'https://github.com/mathedu4all/omath-geo/blob/main/AI_CONTRIBUTE.md'}
                      target="_blank"
                      rel="noreferrer"
                    >
                      {locale === 'zh' ? '用 AI 顺手贡献这条定理 PR（赠免费 API Key）' : 'Co-Author Missing Theorem PR (Free API Key)'}
                    </a>
                  </div>
                )}
              </div>
            )}
          </div>
        </div>

        <div className="track-section" style={{ marginTop: 16 }}>
          <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', gap: 8, flexWrap: 'wrap', marginBottom: 8 }}>
            <strong>
              {locale === 'zh'
                ? '一键复制给你的 AI Agent（免克隆接入 Skill + 远程 MCP）'
                : 'Copy This Prompt to Your AI Agent (Zero-Clone Skill + Remote MCP)'}
            </strong>
            <button className="btn primary" style={{ padding: '4px 12px', fontSize: 12 }} onClick={copyPrompt}>
              {copiedPrompt ? t.copied : (locale === 'zh' ? '复制 Agent 指令' : 'Copy Agent Prompt')}
            </button>
          </div>
          <pre className="code-block" style={{ margin: '0 0 12px', fontSize: 12, whiteSpace: 'pre-wrap' }}>
            {agentPrompt}
          </pre>

          <div style={{ display: 'flex', justifyContent: 'space-between', alignItems: 'center', gap: 8, flexWrap: 'wrap', marginBottom: 8 }}>
            <strong style={{ fontSize: 13 }}>
              {locale === 'zh'
                ? '远程 MCP 配置（https://geo.omath.fun/mcp · 也支持本地 stdio: python3 -m omathgeo_mcp）'
                : 'Remote MCP Config (https://geo.omath.fun/mcp · or local stdio: python3 -m omathgeo_mcp)'}
            </strong>
            <div style={{ display: 'flex', gap: 8, alignItems: 'center' }}>
              <code style={{ fontSize: 11.5 }}>npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check</code>
              <button className="chip" onClick={copyMcp}>
                {copiedMcp ? t.copied : t.copyCode}
              </button>
            </div>
          </div>
          <pre className="code-block" style={{ margin: 0, fontSize: 12 }}>
            {MCP_CONFIG_SNIPPET}
          </pre>
        </div>
      </div>
    </div>
  )
}
