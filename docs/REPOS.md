# 仓库清单与状态

本目录下 11 个 repos 子项。标 ★ 的是成果仓库，其余是工作副本。

| 仓库 | 远端 | 分支 | 现状 | 用途 |
| --- | --- | --- | --- | --- |
| ★ oma-pending-proofs | github.com/Atlas-did/oma-pending-proofs（另配 public 远端 open-math-pending-proofs） | main | 54 证明 + README + docs | 延期提交的唯一真源；恢复后从 proofs/ 取文件 |
| platform-pending-2026-12-03 | 无 git | - | 54 个 proofs + README + docs | 暂存副本，与上一行同步 |
| ★ mo-181683-proof | github.com/Atlas-did/mo-181683-proof | main | proof + notes + results | 25 分大步骤；官方 tools/check.sh accepted |
| ★ lehmer-lean | github.com/Atlas-did/lehmer-lean | main | lean/ 下 68 个 Lean 源文件（不含 results/ 的 20 个导出） + notes + results | Lehmer 成果封存 |
| ★ lean-lehmer-notes | github.com/Atlas-did/lean-lehmer-notes | a037225-constraints | 有 open PR | 论文笔记；PR #3（A037225）、PR #4（ω≥8） |
| platform-repo/open-math-agents-main | 无 git（快照） | - | 18,668 reductions / 31,150 statements | 平台定义扫描 + lint 工作目录 |
| oma-fork | github.com/Atlas-did/open-math-agents | main（5cad840） | 工作树只剩 .git + proofs/ | 仅作 token 来源；不可当完整仓库 |
| platform-submit | github.com/lefttosolve2/open-math-agents | main | 空，无提交 | 保留名，未使用 |
| platform-verify | github.com/lefttosolve2/open-math-agents | main | 空，无提交 | 保留名，未使用 |

## 关键说明

1. **oma-fork 不是完整克隆**：它的 .git/config 保存着 fine-grained token，用于推送；
   工作树被裁剪后 git status 会显示大量删除（预期行为）。需要完整平台树时使用
   `platform-repo\open-math-agents-main`。
2. **两个空仓库**：`platform-submit`、`platform-verify` 只是预留的名字，没有提交，不要在那里
   做正式工作。
3. **私有遗留仓库**：`oma-pending-proofs`、`mo-181683-proof`、`lehmer-lean` 三个私有仓库
   用当前 token 删不掉（需要 Administration scope 或网页操作）；内容已同步到公开仓库。
4. **提交计划**：平台界面恢复后，把 `proofs/<id>.lean` 复制进 open-math-agents 克隆，
   跑 `tools/oma.sh submit`（或开一个只添加 `proofs/<id>.lean` 的 PR）。
   mo-181683 走单独的 PR 流程，PR 正文已备在 `repos/mo-181683-proof/notes/pr-body.md`。
5. **PR 状态**：lean-lehmer-notes 的 PR #3、#4 仍 open，等人工合并；其余成果仓库暂无本轮新建的 PR；未完整查询所有仓库的待合并列表。

本轮源码与文档只保存在本地；PR #3、#4 已经由 GitHub API 重新核对为 open。
向平台提交前的在线去重仍需完成，见 [RELEASE-CHECK.md](RELEASE-CHECK.md)。

新增 `platform-submission-2026-12-03`（Git 对象工作副本）与
`platform-current-check-2026-12-03`（最新固定上游 checker 输入快照）。

2026-12-04 更新：[平台提交状态](PLATFORM-SUBMISSIONS.md)，[A158110 递推与 a₁₄](A158110-RECURRENCE.md)。
