# OMathGeo

**步级几何证明诊断引擎，由 Lean 4 为诊断结果提供数学背书**

[English](README.md) | 简体中文

[![Lean 4: Apache-2.0](https://img.shields.io/badge/Lean_4-Apache_2.0-22c55e.svg)](LICENSE-APACHE)
[![Code: AGPL v3](https://img.shields.io/badge/Code-AGPL_3.0-blue.svg)](LICENSE)
[![Benchmark: CC BY 4.0](https://img.shields.io/badge/Benchmark-CC_BY_4.0-0ea5e9.svg)](LICENSE-BENCHMARK)
[![Theorems: CC BY-NC-SA 4.0](https://img.shields.io/badge/Theorems-CC_BY--NC--SA_4.0-orange.svg)](LICENSE-DATA)
[![Blueprint](https://img.shields.io/badge/Blueprint-geo.omath.fun-16a34a.svg)](https://geo.omath.fun)
[![Paper](https://img.shields.io/badge/Paper-PDF-b91c1c.svg)](docs/paper/omathgeo_arxiv.pdf)

OMathGeo 是**基于无矛盾公理-定理库构建的平面几何证明诊断引擎**。我们将人类经典教材证明（Larson / Leonard / Euclid）规范转写为受控 `.thm` 机器证明，派生中英双语两栏证明、证明树与公理-定理依赖图谱；同时将已证定理 1-to-1 编译至 Lean 4（`GeoLib.Proofs` 中零 `sorry`、零搜索策略、无 SMT 求解器）与原生 Mathlib4 定理包（`GeoLib.Mathlib.Theorems`）作为**数学信任背书**——证明底座本身零矛盾，且凡是通过诊断的证明在数学上均严格成立。

在线交互 Blueprint（<https://geo.omath.fun>，共 **430 节点**）中已有 **381 个节点实现零自定义公理闭环**（**183 条** `.thm` 综合已证定理（含 Larson *Geometry* 第 1–11 章 `basic` 核心教材 **137/143 = 96%**）+ **21 条**公理 + **136 条**谓词定义 + **41 条**在 Mathlib4 `E2` 直接证通的图示与次序原语）；其余 **49 条**开放定理（**6 条** Track 0 新手梯形首单 + **43 条** Track 1 经典定理）面向社区开放共创。

## 按角色快速开始

| 你是谁 | 你最关心什么 | 立即入口 |
|---|---|---|
| **🤖 AI / Agent 开发者** | 校验 LLM 几何证明，精准定位跳步、漏前提与反例（不靠 SMT 暗中补洞） | [API 快速体验](#verify-api-quickstart) · [在线 Playground](https://geo.omath.fun/playground) |
| **🌱 开源贡献者（零 Lean 门槛）** | 用自己的 AI 助手 15 分钟写一条中学级 `.thm` 证明，拿首个 Lean 4 内核验真 PR | [AI 零门槛认领指南](AI_CONTRIBUTE.md) · [Track 0 新手首单](https://geo.omath.fun/tracks) |
| **📐 Lean 4 / Mathlib4 用户** | 直接 `import` 183 条零 `sorry`、零自定义公理的原生 Mathlib4 欧氏几何定理 | [在 Lean 4 项目中安装使用](#在你的-lean-4-项目中安装使用) |
| **📊 LLM 研究者 / 评测团队** | 禁用 SMT 黑盒兜底的几何过程推理与双向忠实批改评测（CC BY 4.0） | [Benchmark 评测基准](#omathgeo-自动形式化评测基准benchmark) |

<a id="verify-api-quickstart"></a>
## 1 分钟体验校验 API（LLM 证明检查与诊断）

通过托管 Verify API（`POST https://geo.omath.fun/api/verify`）提交 `.thm` 证明，即可获得**行号级缺失前提诊断**与**确定性 Lean 4 源码**（本地可再用开源 `lean/` 内核独立复核）：

```bash
curl -s -X POST https://geo.omath.fun/api/verify \
  -H "Content-Type: application/json" \
  -d '{
    "thm": "theorem demo(A, B, C)\n  objects   :\n    point A, B, C\n  premise   : eqangle(∠A:B:C, ∠A:C:B)\n  conclude  : cong(A-B, A-C)\n  topic     : isosceles_triangle\n  kind      : theorem\n  proof     :\n    prove : cong(A-B, A-C)\n    step s1 : cong(A-B, A-C) by isosceles_triangle_judgment_angle_equal [h1]\n    derive cong(A-B, A-C)"
  }'
```

```json
{
  "ok": false,
  "category": "missing_rule_premise",
  "line": 10,
  "detail": "step s1 cites isosceles_triangle_judgment_angle_equal, missing premise ncoll(A, B, C)",
  "hint": "Add ncoll(A, B, C) to premise or prove it from upstream steps."
}
```

> **隐私与路线图说明**：Verify / Diagnose API **纯内存运行、不落盘、不用于模型训练、不适用 CLA**。个人贡献者与学术研究可免费申请高配额 `OMATH_GEO_API_KEY`（联系 `omathfun@gmail.com`）。

### 在你自己的 AI Agent 中接入 Skill + MCP（免克隆 / 本地两种方式）

**方式一：零克隆直连远程 MCP + Skill（推荐）**

1. 安装配套 Skill（或在对话中让 Agent 直接读取 [`skills/omathgeo-proof-check/SKILL.md`](skills/omathgeo-proof-check/SKILL.md)）：
   ```bash
   npx skills add mathedu4all/omath-geo --skill omathgeo-proof-check
   ```
2. 在 Claude Code / Cursor / Codex / Antigravity 中添加远程 HTTP MCP：
   ```json
   {
     "mcpServers": {
       "omathgeo": {
         "type": "http",
         "url": "https://geo.omath.fun/mcp"
       }
     }
   }
   ```
   *(如需离线查词表/语法预检，也可克隆本仓库并用本地 stdio 模式：`"command": "python3", "args": ["-m", "omathgeo_mcp"], "cwd": "/path/to/omath-geo"`)*

**方式二：直接复制下面这段话发给你的 AI Agent**

```text
请帮我接入 OMathGeo 几何证明诊断工具，并校验/诊断下面这道题和解答：
1. 在当前客户端配置远程 HTTP MCP `omathgeo`（URL：`https://geo.omath.fun/mcp`），并遵循 `omathgeo-proof-check` Skill 工作流。
2. 严格忠实转写我的题目与证明为 .thm DSL（绝不偷偷补跳步或改对错误），先用 `lookup_geometry` / `search_rules` / `check_dsl_syntax` 预检，再调用 `diagnose_proof`（诊断对错）或 `verify_theorem`（编译 Lean 4）。
3. 把每一步的诊断结论、缺失前提、反例与修改建议告诉我。

【把你的几何题目与解答贴在这里】
```

> **使用中遇到转写不了、缺谓词或缺少常用定理？**
> - **缺谓词 / 构造 / 表达能力**：带最小题干片段提交 [Feature Request Issue](https://github.com/mathedu4all/omath-geo/issues/new?template=feature_request.yml)；
> - **缺常用定理**：提交 [Theorem 缺口 Issue](https://github.com/mathedu4all/omath-geo/issues/new?template=claim_theorem.yml)，或直接让你的 AI 助手按 [`AI_CONTRIBUTE.md`](AI_CONTRIBUTE.md) 顺手写成 `.thm` 提 PR（**零 Lean 门槛，合入即永久进入 Apache-2.0 Mathlib4 并赠个人免费高配额 API Key**）！

---

## 核心特性

- **教材级核心覆盖与零公理闭环**：Blueprint **430 节点中 381 个已零自定义公理、零 `sorry` 验真**（**183 条** `.thm` 综合已证定理（含 Larson 核心教材 **137/143 = 96%**）+ **21 条**公理 + **136 条**谓词定义 + **41 条** Mathlib4 原语）。
- **拓扑序直连证明**：所有上游已证定理按 DAG 拓扑序直接调用 `proof_<dep>`，`#print axioms` 中 **0 处**已证定理泄漏。
- **零全局 `axiom` 的教学级公理底座**：整个 `GeoLib` Lean 4 库包含 **0 条全局 `axiom` 声明**；所有几何公设、谓词定义、尺规作图存在性与待消减序引理均显式封装在 `[EuclidGeomAxioms Pt]` Typeclass 中，并由脚本在 [`docs/AXIOMS.md`](docs/AXIOMS.md) 中全自动审计。
- **双语可读证明渲染**：通过 `lib/viz/text.py` 与 `lib/viz/flow_tree.py` 将 `.thm` 确定性渲染为中/英两栏证明与树状证明流；交互式几何画布与逐步代数推导可视化由 MathCrowd 私有可视化服务提供。
- **交互式 Blueprint**：访问 <https://geo.omath.fun> 浏览依赖图、证明树、Lean 4 源码、交互几何画布与社区开放赛道。

---

## 项目定位与核心用途

OMathGeo **不是**把黑盒机器搜出的证明“翻译给人看”，也**不是**拿生涩的 Lean 报错直接去教学生；它的定位是**「步级几何证明诊断引擎 + Lean 4 数学背书」**：

```text
人类教材证明与待诊断解答（Larson / Leonard / Euclid / 学生作答）
   │  转写为受控 .thm DSL（显式写清引用依据与非退化前提）
   ▼
诊断与核验引擎（规则合一检查 + 多实例反例探测）
   │  ├── 精准定位跳步、漏前提、局部伪命题与特例化缩窄
   │  └── Lean 4 / Mathlib4 信任背书：证明定理库无矛盾，且通过诊断的证明严格成立
   ▼
双语两栏证明 · 证明树 · 公理 DAG 图谱 · 批改评分 / 辅助出题解题 / 公理化教学
```

1. **诊断与检验人类（及 AI）解题过程**：诊断引擎结合规则检查与多实例反例探测，区分合法推理、省略的图示次序、缺失引理、局部伪命题（`CLAIM_FALSE`）与非法特例化（`SCOPE_NARROWING`），绝不靠 SMT 黑盒放行跳步。
2. **Lean 4 作为诊断体系的数学背书（而非前端界面）**：`GeoLib.Model.R2`、`GeoLib.Mathlib` 与 `GeoLib.Proofs` 证明所依据的整套定理库零自定义公理、零矛盾，并担保**凡是通过我们诊断的证明都可在 Lean 4 内核严格成立**。
3. **辅助出题解题与公理体系教学**：受控几何词表、显式良定义条件（`wfd`）与完整因果光锥可用于命题约束检查、分步求解引导，以及帮助学生看清中性几何与平行公设（P5）及隐含图示公理的边界。
4. **开放 DSL 与 Benchmark 供研究者与友商接入**：学术界与商业友商可基于公开 `.thm` DSL 与 `CC BY 4.0` Benchmark 研究并构建自己的诊断评分工作流，并在生产侧通过购买 MathCrowd 商业 API 获得持续服务与授权（见[开源协议与商业双授权](#开源协议与商业双授权)）。
5. **与 Mathlib4 互补而非重复**：Mathlib4 侧重一般内积空间；OMathGeo 保留贴合中学教材粒度的综合推理路线用于过程诊断与教学，并通过 `GeoLib.Mathlib.Theorems`（Apache-2.0）桥接回原生 Mathlib4。

> **各层策略（Tactic）使用范围说明：** “零搜索策略”（禁用 `simp`/`linarith`/`nlinarith`/`omega`）严格针对 `GeoLib.Proofs` 综合编译证明层。底层的相容性坐标模型（`GeoLib.Model.R2`）、Mathlib4 桥接层（`GeoLib.Mathlib`）与导出封装（`GeoLib.Mathlib.Theorems`）正常使用 Lean 标准策略，全库所有证明项均由 Lean 4 内核独立复核。

---

## 为什么坚持零 SMT 确定性编译（对比 `cvc5` 与搜索策略）？

表面上看，「将高层 `.thm` DSL 编译为 Lean 4」似乎与调用 SMT 策略（如 `euclid_finish` / `cvc5`）或搜索策略（`aesop` / `nlinarith`）类似，但二者的本质区别在于**“谁在真正做推理”**以及**“允不允许黑盒暗中替你补跳步”**：

1. **严禁黑盒「暗中补洞」——教育批改与纯粹 LLM 推理评测的前提**
   - 在依赖 `cvc5` 或搜索策略的系统中，哪怕学生或大模型跳过了 3 个关键几何步骤、漏证了三角形全等、忽略了居间保序或不共线前提，只要结论本身为真，后台求解器也会暴力把缺失的中间过程“悄悄搜出来”直接放行 ✅。
   - 这导致评测测出的其实是 **`LLM + cvc5` 的联合能力**而非模型真实的演绎推理能力，更无法在教学批改中定位学生的跳步错误。
   - OMathGeo 编译器**绝不做跨步骤演绎搜索**：`.thm` 里每一步都严格 1-to-1 编译为对应的上游 `proof_<dep>` 调用（仅在单步内做有限谓词对称对齐与有理线性组合证书）。只要跳一步或漏一条非退化前提，编译器立即报错并精准定位到「哪一步、缺什么前提」，绝不替模型或学生兜底。
2. **极小信任基（TCB）、秒级确定性验真、100% 可复现**
   - 依赖外部 SMT 会把数十万行 C++ 求解器二进制引入验证链，且极易因换机器、换版本或超时阈值波动出现「昨天能过、今天 timeout」的非确定性抖动。
   - OMathGeo 产出**零外部求解器依赖、显式证书驱动的 Lean 4 证明**：外部贡献者无需安装 `cvc5`，拉下仓库直接运行 `cd lean && lake build`，仅靠 Lean 4 内核即可确定性验完，永不随机超时。
3. **遵循 De Bruijn 原则——无需信任编译器，人类双栏证明与内核严格一一对应**
   - 编译器本身只是**不可信前端（untrusted elaborator）**，最终数学背书完全由 Lean 4 内核完成：即便编译器写错，也绝无可能把假定理塞进 Lean 4 内核；反过来，正因为没有任何 SMT 黑盒，一旦 Lean 4 通过，就能 100% 确信人类可读的双栏证明每一步都与 Lean 4 内核中的每一步严格一一对应。

---

## 教学级合成公理底座设计（零全局 `axiom`）

不同于从极小一阶公理出发、需要先证数千条点序引理才能触及三角形全等的自底向上 Tarski 路线，OMathGeo 采用与中学/大学合成几何课程粒度对齐的**自顶向下教学级公理架构**（融合 Birkhoff 度量公设、Hilbert 关联/顺序公理与课标核心全等/平行公设）：

- **全库 0 条全局 `axiom` 声明**：CI 通过 [`scripts/check_lean_axioms.py`](scripts/check_lean_axioms.py) 对 `GeoLib.Mathlib.Theorems` 与 `GeoLib.Proofs` 中全部 183 条定理逐一执行 `#print axioms`，确认严格仅依赖 Lean 三大标准内核公理（`propext`、`Classical.choice`、`Quot.sound`）。全部几何前提均作为显式 `Prop` 字段收拢于 `[EuclidGeomAxioms Pt]` Typeclass（`lean/GeoLib/`）。
- **机器自动审计的公理足迹与零公理 Mathlib4 桥接（[`docs/AXIOMS.md`](docs/AXIOMS.md)）**：全库无 `.thm` 证明的 **198 条** `Statements.lean` 底座条目已全部形式化验真——其中 **21 条**核心公理与 **136 条**谓词定义在 `GeoLib.Model.R2` / `CoreAxioms` 证通相容性，**41 条**图示与次序原语直接在 `GeoLib.Mathlib` 基于 Mathlib4 `E2` 零公理证通（无需再补 `.thm` 证明）。
- **零公理原生 Mathlib4 定理包（`GeoLib.Mathlib.Theorems`）**：在 `EuclideanSpace ℝ (Fin 2)` 上完整构造了 `instance : EuclidGeomAxioms E2`（41 条 `implicit` 图示次序原语全部由 Mathlib4 凸分析与球面库零 `sorry`、零自定义公理证通，`#print axioms GeoLib.Mathlib.euclidGeomAxioms_E2_consistent` 严格仅含 Lean 三大标准公理），全部 **183 条**已证定理已自动特化导出为**零 `GeoLib.*` 包装、100% 原生 Mathlib4 签名**的 `GeoLib.Mathlib.Theorems`。

---

## 开源范围与私有 API 边界

OMathGeo 采用清晰的 Open-Core 边界：**所有数学命题与证明产物 100% 开源且可在本地 Lean 4 内核独立复核**，而编译引擎与交互图形可视化引擎保持闭源并通过私有托管 API / 服务对外提供：

| 模块 | 开放状态 | 说明 |
|---|---|---|
| DSL 规范与解析器（`lib/dsl/`）、定理库与双语 `i18n`（`lib/theorems/`）、两栏证明与证明树渲染（`lib/viz/text.py`、`lib/viz/flow_tree.py`） | **开源** | 包含在本仓库中，分别采用 AGPL-3.0（工具代码）/ CC BY-NC-SA 4.0（定理库与双语教学文本） |
| Lean 4 定理库（`lean/GeoLib/**`）、Blueprint 前端（`blueprint/web/`）、公开评测集（`benchmark/**`） | **开源** | `lean/` 采用 **Apache-2.0**（与 Mathlib4 兼容，可本地 `cd lean && lake build` 独立验真），`benchmark/` 采用 **CC BY 4.0**，`blueprint/web/` 采用 **AGPL-3.0** |
| **DSL → Lean 4 编译器与 Mathlib4 导出器**（`lib/lean_export/`、`scripts/export_mathlib_theorems.py`） | **不开源（私有 API）** | 不包含在本仓库中，通过托管 Verify API（`POST https://geo.omath.fun/api/verify`）提供调用；按 De Bruijn 原则仅作为不可信前端，编译产物由开源 Lean 4 内核独立把关 |
| **交互式几何可视化引擎**（动态几何画布生成、题图渲染、交互嵌入与代数推导可视化） | **不开源（私有 API / 服务）** | 不包含在本仓库中，由 MathCrowd 私有可视化服务（`omath.fun` / `mathcrowd.cn`）提供，开源 Blueprint 前端通过嵌入接口调用展示 |

---

## 目录结构

```text
OMathGeo/
├── lib/
│   ├── dsl/              # 受控欧氏几何证明 DSL 与解析器
│   ├── theorems/         # 429 条活跃 .thm（183 已证、21 公理、136 定义、41 Mathlib4 原语、48 待证；另有 1 条归档在 deferred/，共 430 节点）与 i18n/{en,zh}
│   └── viz/              # 两栏证明与证明树渲染器（text.py、flow_tree.py；交互几何可视化由私有 API 提供）
├── lean/
│   └── GeoLib/           # 综合证明（GeoLib.Proofs）与原生 Mathlib4 定理包（GeoLib.Mathlib.Theorems）
├── benchmark/            # 公开 Track A/B 自动形式化评测集与上游定理签名目录
├── blueprint/            # 开源 Blueprint 前端（geo.omath.fun）与三赛道任务清单（49 条开放定理）
├── omathgeo_mcp/         # 轻量公开 stdio MCP Server（离线查词表/语法预检 + 远端 API 代理）
├── skills/               # 公开 Agent Skill（omathgeo-proof-check：转写 → 提交 API → 解读诊断）
├── scripts/              # i18n 校验、DSL 手册、公理审计、Blueprint 数据与 LLM 基线脚本
├── docs/
│   ├── DSL.md            # 完整 .thm 语法规范、60 个谓词、43 种作图原语与 23 条内建规则手册
│   └── AXIOMS.md         # 自动生成的 Lean 4 EuclidGeomAxioms 公理足迹审计表
└── CONTRIBUTING.md       # Blueprint Track 0、Track 1 与证明优化贡献指南
```

---

## 在你的 Lean 4 项目中安装使用

全部 **183 条**已证定理已导出为独立的零自定义公理 Mathlib4 定理包（`GeoLib.Mathlib.Theorems`，基于 `EuclideanSpace ℝ (Fin 2)`，仅依赖 Lean 三大标准公理，零 `sorry`）。将你的项目 `lean-toolchain` 对齐 [`lean/lean-toolchain`](lean/lean-toolchain)（`v4.19.0`），然后按以下方式引入依赖：

**方式 A — `lakefile.lean`：**
```lean
require GeoLib from git
  "https://github.com/mathedu4all/omath-geo.git" @ "main" / "lean"
```

**方式 B — `lakefile.toml`：**
```toml
[[require]]
name = "GeoLib"
git = "https://github.com/mathedu4all/omath-geo.git"
rev = "main"
subDir = "lean"
```

拉取依赖与 Mathlib 预编译缓存并导入定理：
```bash
lake update GeoLib && lake exe cache get && lake build
```

```lean
import GeoLib.Mathlib.Theorems

open GeoLib.Mathlib.Theorems

#check @pythagorean_theorem
#print axioms pythagorean_theorem
-- 'GeoLib.Mathlib.Theorems.pythagorean_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

> 若希望基于抽象 `[EuclidGeomAxioms Pt]` Typeclass 调用综合证明，可直接 `import GeoLib.Proofs`。

---

## 5 分钟本地验证

### 环境要求
- Python 3.12+（`pip install pyyaml sympy`）
- Lean 4（通过 [`elan`](https://github.com/leanprover/elan) 安装，版本锁定在 `lean/lean-toolchain`）

### 运行全套校验

```bash
# 1. 校验中英双语 i18n 覆盖
python3 scripts/check_i18n.py

# 2. 验证全部已证定理的中英双语两栏证明与证明树渲染
python3 -c "from lib.theorems import load; from lib.viz.flow_tree import build_flow; lib = load(); proved = [t.id for t in lib.values() if t.proof]; assert all(build_flow(tid, lib, locale='en') and build_flow(tid, lib, locale='zh') for tid in proved); print(f'OK: {len(proved)} bilingual proofs')"

# 3. 校验 docs/DSL.md 与 docs/AXIOMS.md 同步
python3 scripts/gen_dsl_doc.py --check
python3 scripts/audit_axioms.py --check

# 4. 在 Lean 4 内核中独立复核全部已发布证明（含 OpenProblems.lean），并对全部导出定理执行 `#print axioms`
cd lean && lake exe cache get && lake build
cd .. && python3 scripts/check_lean_axioms.py
```

---

## OMathGeo 自动形式化评测基准（Benchmark）

公开评测集 [`benchmark/public.jsonl`](benchmark/public.jsonl) 包含 **132 道已通过 Lean 4 核验的几何定理**（43 Easy / 29 Medium / 60 Hard）及完整 315 条上游签名目录（[`benchmark/catalog.jsonl`](benchmark/catalog.jsonl)），评测 **Track A**（折叠 `implicit` 步的双语分步证明形式化，EN/ZH）与 **Track B**（无大纲端到端证明）：

| 实验配置（`DeepSeek-V4.1-Flash`，132 题） | Turn-1 | Turn-2 | Turn-3 | Easy | Medium | Hard |
|---|---:|---:|---:|---:|---:|---:|
| Track A (EN) — 英文分步大纲形式化 | 19.7% | 24.2% | **28.0%** | 53.5% | 27.6% | 10.0% |
| Track A (ZH) — 中文分步大纲形式化 | 16.7% | 24.2% | **29.5%** | 53.5% | 31.0% | 11.7% |
| Track B (EN) — 端到端独立证明 | 9.8% | 12.9% | **16.7%** | 39.5% | 10.3% | 3.3% |

```bash
# 不调用外部 API，本地预览 Prompt 结构与 Token 预算
python3 scripts/run_benchmark_llm.py --dataset benchmark/public.jsonl --track A --locale en --dry-run

# 使用任意 OpenAI 兼容接口生成单轮预测结果（公开仓库可直接运行）
export OPENAI_API_KEY=...
python3 scripts/run_benchmark_llm.py \
  --dataset benchmark/public.jsonl --split test_public \
  --track A --locale en --model deepseek-chat \
  --base-url https://api.deepseek.com/v1 --temperature 0.0 --max-turns 1 \
  --out results/preds.jsonl
```

> **关于打分与多轮反馈的边界说明：** 在公开仓库中，`--max-turns 1` 可直接完成本地推理并输出候选 `.thm` 预测文件；加上 `--remote`（或 `--max-turns > 1`）会自动调用托管 Verify API（`https://geo.omath.fun/api/verify`）并做本地 `allowed_rules` 防泄题检查。注意免费额度为**每 IP 50 次/天、10 次/分钟**：免费测试请配合 `--limit 10 --concurrency 1`，跑全量 132 题或多轮评测需配置 `OMATH_GEO_API_KEY`（联系 `omathfun@gmail.com`）。

---

## 参与贡献（Blueprint 赛道 & AI Agent 零门槛上手）

> **小白 + AI Agent（WorkBuddy / Claude Code / Cursor / Codex）零门槛流程：**
> 克隆仓库后直接打开你的 AI 编程助手，它会自动读取根目录的 [`AGENTS.md`](AGENTS.md)（同步镜像为 `CLAUDE.md`）：推荐先从 **Track 0**（6 条经典中学梯形定理，新手首单）或 Track 1 选一个开放定理 → 查 [`docs/DSL.md`](docs/DSL.md) 写 `.thm` 和双语 `i18n` → 本地运行 `scripts/check_thm.py` 校验语法 → 调用托管 Verify API（**前期对个人贡献者与赞助方免费**）拿到编译后的 Lean 4 代码 → 在你本地 `lake env lean` 内核独立验真 → 直接提 PR！

欢迎在 <https://geo.omath.fun/tracks>（国内镜像 <https://geo.mathcrowd.cn/tracks>）认领以下三类开放任务（详见 [`CONTRIBUTING.md`](CONTRIBUTING.md)）：

0. **Track 0 — 新手入门：核心教材剩余 6 条梯形定理（首单推荐 · 零 Lean 门槛）**：题干已锁定、篇幅短且直观的中学等腰梯形与中位线定理，专门留给刚接触 OMathGeo / Lean 4 的新手练手提第一个 PR。
1. **Track 1 — 经典与竞赛定理形式化（`.thm` + `i18n`，零 Lean 门槛）**：无需懂 Lean 语法，按 DSL 写出清晰合成证明并配中英双语说明，通过 `scripts/check_thm.py` + 托管 Verify API / 本地 Lean 4 复核后提交 PR。
2. **证明优化挑战 — 改进已有定理的主证明（`--diff-metrics` · 单主证明 DAG）**：为保证全局 DAG 唯一无环，每条定理保留唯一主证明。你可以基于 6 项 Wolfram 元数学量化指标（公理足迹/中性几何、隐式原语、因果深度、前置光锥、DAG 累计步数、辅助构造与步数）优化任意已有 `.thm`，本地运行 `python3 scripts/check_thm.py <id> --diff-metrics` 确认 Pareto 严格更优后提 PR 替换主证明。

> **已收口零公理底座（100% 本地 `lake build` 可复核）：** `BuiltinHelpers` 已清零（**180 条**辅助引理在 `lean/GeoLib/Builtins.lean` 中由 `[CoreAxioms Pt]` 证完），`ℝ × ℝ` 相容性模型已在 `lean/GeoLib/Model/R2.lean` 验真，且全部 **41 条**图示与次序原语（`implicit`）及 **183 条**定理已在 Mathlib4 `EuclideanSpace ℝ (Fin 2)` 上零自定义公理证通导出（`GeoLib.Mathlib.Theorems`）。

---

## 参考文献

- **Euclid**, *Elements*（《几何原本》第 I–VI 卷）—— 经典合成几何定理脉络（`ref:` 中的 `euclid=*`）。
- **Robin Hartshorne**, *Geometry: Euclid and Beyond*（Springer, 2000）—— 希尔伯特公理体系下的关联、序与平面分离基础（`ref:` 中的 `hartshorne=*`）。
- **Ron Larson & Laurie Boswell**, *Geometry*（第 1–11 章）—— 中学平面几何核心大纲范围（`basic.set`）。
- **I. E. Leonard, J. E. Lewis, A. C. F. Liu & G. W. Tokarsky**, *Classical Geometry: Euclidean, Transformational, Inversive, and Projective*（Wiley, 2014）—— 严谨合成证明参考与经典几何扩展（`classical.set`）。

---

## 技术报告与学术引用

- **论文全文（PDF）**：[`docs/paper/omathgeo_arxiv.pdf`](docs/paper/omathgeo_arxiv.pdf) *（arXiv `cs.AI` / `cs.LO` 预印本正在征集 Endorsement，若您有 `cs.AI` 或 `cs.LO` 背书资格并认可本项目，欢迎联系 `omathfun@gmail.com`！）*

```bibtex
@misc{bao2026omathgeo,
  title  = {OMathGeo: Formalizing Textbook Euclidean Geometry in Lean 4 for Axiom-DAG Exploration, Step-Level Proof Diagnostics, and Autoformalization},
  author = {Charles Bao and {MathCrowd Team}},
  year   = {2026},
  url    = {https://github.com/mathedu4all/omath-geo}
}
```

---

## 项目资助与算力合作

OMathGeo 坚持开源开放，对学术研究、数学教学与个人开源贡献永久免费。我们欢迎云厂商、AI 实验室、高校及企业提供**科研算力 / 大模型 API 额度资助**或**资金赞助**，用于持续支持：
- 面向个人贡献者免费开放的托管 Lean 4 Verify API 与无网沙箱算力；
- OMathGeo Benchmark 公开集与闭源留出集的多模型持续评测；
- 持续扩展经典与竞赛欧氏几何定理库覆盖。

欢迎通过邮件联系合作与资助：**omathfun@gmail.com**。

---

## 开源协议与商业双授权

- **Lean 4 形式化定理库**（`lean/**`，含 `GeoLib.Proofs`、`GeoLib.Model.R2`、`GeoLib.Mathlib`、`GeoLib.Mathlib.Theorems`、`GeoLib.OpenProblems`）：采用 [Apache-2.0](LICENSE-APACHE)（同步附于 [`lean/LICENSE`](lean/LICENSE)）——与 Lean 4 和 Mathlib4 完全兼容，支持任意下游项目 `import` 及向上游 Mathlib4 贡献；
- **Python 工具与 Blueprint 前端**（`lib/`、`scripts/`、`blueprint/web/`）：采用 [GNU AGPL-3.0](LICENSE) 开源；
- **自动形式化评测基准集**（`benchmark/**`）：采用 [CC BY 4.0](LICENSE-BENCHMARK)（署名即可使用，允许高校及商业 AI 实验室无障碍开展模型评测与发表榜单）；
- **定理库、双语 i18n 与 Blueprint 任务清单**（`lib/theorems/`、`blueprint/tasks.yaml`）：采用 [CC BY-NC-SA 4.0](LICENSE-DATA)（署名-非商业性使用-相同方式共享）；
- **闭源托管服务声明**：DSL → Lean 4 编译器（含 Mathlib4 导出脚本）以及交互式几何可视化/题图渲染引擎归 MathCrowd 私有，不在本仓库开源，通过私有托管 API / 服务对外提供；
- **CLA 与 Hosted Verify API 边界**：仅主动向本仓库提交的 Pull Request 与 Issue 补丁适用 [`CONTRIBUTING.md`](CONTRIBUTING.md) 中的双授权贡献者许可条款（CLA）。通过 Hosted Verify API（`POST /api/verify`）进行本地调试或提交大模型输出做 Benchmark 评分**明确不适用 CLA**——请求仅在内存中编译返回诊断，不落盘保存提交内容用于训练或分发。
- **商业 API 与友商接入授权**：高校科研与论文评测完全免费；欢迎友商基于 `.thm` DSL 与 `CC BY 4.0` Benchmark 研究并构建自己的诊断评分系统——在商业产品中使用时需**购买 MathCrowd 商业 API 套餐**（订阅商业 API 自动包含通过 API 在商业产品中使用 `.thm` DSL 与定理目录的运行时商业授权；离线重分发 `lib/theorems/` 或将 `AGPL-3.0` 组件部署为竞品服务仍需单独获取商业源码授权）。商务合作请联系 `omathfun@gmail.com`。

教材出处（Euclid *Elements*、Hartshorne *Geometry: Euclid and Beyond*、Larson *Geometry*、Leonard 等 *Classical Geometry*）仅保留规范定理编号索引；本仓库所有形式化陈述、证明与中英双语文本均为原创。
