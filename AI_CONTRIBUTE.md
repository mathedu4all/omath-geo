# 用 AI 参与 OMathGeo 证明共创（认领指南）
# Co-Author OMathGeo Proofs with Your AI Agent

无需懂 Lean 4，也不必手动在 GitHub 上填 Issue 表单。只要你手头有 **WorkBuddy / Antigravity (`agy`) / Claude Code / Cursor / Codex** 等任意 AI 编程助手，把下面这段指令复制发给它，即可让 AI 自动完成克隆、登录 GitHub、通过 `gh` 认领定理、编写人类可读证明并提交 PR。

> No Lean 4 experience or manual GitHub forms required. Copy the prompt below into **WorkBuddy / Antigravity (`agy`) / Claude Code / Cursor / Codex** and let your AI agent clone the repo, sign in with `gh`, claim a theorem, co-author the `.thm` proof with you, and open a PR.

---

## 一步开始：复制下面这段话发给你的 AI 助手

把 `<theorem_id>` 替换成你在 [geo.omath.fun](https://geo.omath.fun/tracks) 看中的定理 ID（如果不填，AI 会自动从 `blueprint/tasks.yaml` 挑一条最适合新手的 `good_first` 定理）：

```text
请帮我参与 OMathGeo 开源几何形式化项目，按以下步骤执行：
1. 克隆仓库 https://github.com/mathedu4all/omath-geo.git 到本地，并先完整阅读仓库里的 AGENTS.md 和 docs/DSL.md。
2. 检查本机是否已安装 GitHub CLI (gh) 并已登录；如果未安装先帮我安装，如果未登录引导我执行 `gh auth login` 完成 GitHub 登录。
3. 在仓库中查看 blueprint/tasks.yaml，确认 `<theorem_id>`（或帮我挑一条 status=ready 且未被认领的 Track 1 / Track 2 定理）尚未被认领，然后用 `gh issue create` 为我发一条认领 Issue。
4. 按照 AGENTS.md 的规范，与我一起用人类可读的 `.thm` 语言补全该定理的证明与中英文 i18n，并运行 `python3 scripts/check_thm.py <theorem_id>` 和 `python3 scripts/check_i18n.py` 检查通过。
5. 校验通过后，帮我 fork / 创建分支并用 `gh pr create` 提交 Pull Request，在 PR 描述中关联刚才的认领 Issue。
```

### English Prompt

```text
Help me contribute a proof to OMathGeo:
1. Clone https://github.com/mathedu4all/omath-geo.git and read AGENTS.md and docs/DSL.md first.
2. Check if GitHub CLI (`gh`) is installed and authenticated; if not, install it and guide me through `gh auth login`.
3. Inspect `blueprint/tasks.yaml`, check that `<theorem_id>` (or pick an unclaimed `status: ready` theorem in Track 1 / Track 2) has no open claim issue, and claim it using `gh issue create`.
4. Follow `AGENTS.md` to co-author the readable `.thm` proof and EN/ZH i18n with me, then verify with `python3 scripts/check_thm.py <theorem_id>` and `python3 scripts/check_i18n.py`.
5. Fork / create a feature branch and open a Pull Request with `gh pr create` linking the claim issue.
```

---

## 三大赛道速览 / Contribution Tracks

<a id="track-1"></a>
### Track 1 · 经典与竞赛定理形式化（`.thm` + 双语 i18n，零 Lean 门槛）
- 任务清单：`blueprint/tasks.yaml` → `track1_theorems`（`status: ready` 已有锁定题干，只需补写 `proof:`）。
- 认领命令参考：
  ```bash
  gh issue create --repo mathedu4all/omath-geo \
    --title "[Theorem] <theorem_id>" \
    --body "Claiming Track 1 theorem \`<theorem_id>\` via AI agent."
  ```

<a id="track-2"></a>
### Track 2 · 图示与次序基础引理补证（`implicit .thm`，零 Lean 门槛）
- 任务清单：`blueprint/tasks.yaml` → `track2_implicit`（按解锁下游定理数排序，证掉一条即可消除多条教材定理的隐含前提）。
- 认领命令参考：
  ```bash
  gh issue create --repo mathedu4all/omath-geo \
    --title "[Implicit] <theorem_id>" \
    --body "Claiming Track 2 implicit lemma \`<theorem_id>\` via AI agent."
  ```

<a id="track-3"></a>
### Track 3 · Lean 4 底层公理归约与 `ℝ × ℝ` 模型相容（`.lean`，100% 本地 `lake build`）
- 任务清单：`docs/AXIOMS.md` 与 `blueprint/tasks.yaml` → `track3_*`。
- 认领命令参考：
  ```bash
  gh issue create --repo mathedu4all/omath-geo \
    --title "[Axiom] <task_id>" \
    --body "Claiming Track 3 Lean 4 axiom reduction / R2 model task \`<task_id>\`."
  ```

---

## 常见问题 / FAQ

- **我完全不会 Lean 4，可以参与吗？**
  完全可以。Track 1 和 Track 2 只需要用接近中学几何两栏证明的 `.thm` 语言写推导；提交 PR 后，CI 会自动编译到 Lean 4 内核并把精确到步骤的诊断意见回复在 PR 下，你可以继续让 AI 助手根据报错修改，直到通过 Lean 4 验真。
- **为什么推荐使用 `gh`？**
  使用 `gh auth login` 一次登录后，AI 助手可以帮你自动查重认领 Issue、自动 Fork 仓库、推送分支并创建 PR，省去在网页上反复点选和配 SSH Key 的麻烦。
- **更多细节**：
  - 给 AI 助手看的完整操作手册：[`AGENTS.md`](AGENTS.md)（同步镜像于 [`CLAUDE.md`](CLAUDE.md)）
  - 人工贡献与本地校验清单：[`CONTRIBUTING.md`](CONTRIBUTING.md)
  - DSL 完整语法与 60 条谓词手册：[`docs/DSL.md`](docs/DSL.md)
