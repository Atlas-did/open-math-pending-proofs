# 提交前核对（更新于 2026-12-04）

## 本轮新增

- `repos/oma-pending-proofs/proofs/Erdos382.erdos_382.parts.ii.R1.H2.R1.H1.lean`：
  用 13 个整数的素因数分解证书完成间隔 9–12 的有限节点；间隔 ≥13 仍开放。
- `lean/lehmer/A037225OmegaEight.lean`：合数整除反例 ω≥8；商二正整数解满足 512∣n−1；
  同步到 `repos/lehmer-lean/lean/`，并加入两个位置的 Lake 构建目标。
- `tools/verify_proofs.py`、`tools/refresh_docs.py`、`proofs.json`：可复现检查与清单生成。
- 修复缺失总索引、过期统计和旧 VERIFICATION 表格中的目标名。

## 本地验证证据

- [55 条证明索引](PROOF-INDEX.md)：原 53 条完整复核，加 Erdős 382 和 Büchi H3 两份独立审计。
- [完整验证矩阵](verification/latest.json)：SHA256、lint 目标、编译结果、耗时、公理依赖。
- [Lehmer 审计](verification/lehmer-report.json)：21 条关键声明的公理依赖与 70 个源码副本的哈希。
- [Lehmer 审计输出](verification/lehmer-axioms.log)。

生成器只有在当前全部源码哈希与成功审计一一对应时，才会写出 verified 索引。
55 条 / 1288 是本地证明数量和目录权重；不是平台已验收数量、已授分或新颖性声明。
`mo-181683.R2.H1` 的 25 分独立材料不计入本批，也未在本轮重新编译。

## GitHub 提交范围

1. `repos/oma-pending-proofs`：新增证明、manifest、验证脚本、日志、索引与说明文档。
   公开远端的仓库名是 `open-math-pending-proofs`，本地目录名与公开仓库名不同。
2. `repos/lehmer-lean`：新增 `lean/A037225OmegaEight.lean`、更新 `lean/lakefile.toml`、README，
   并附该模块的审计记录。
3. 根目录不是 Git 仓库；入口文档已同步到上述证明仓库的 docs 中。
4. `repos/lean-lehmer-notes` 的现有 PR 分支未修改；PR #3、#4 在 2026-12-03 查询时仍 open。

审计准备阶段未生成 Git 提交或推送。随后已按用户授权发布到两个公开仓库，
见 [GitHub 发布记录](GITHUB-PUBLICATION.md)；未创建或合并平台 PR。检查命令：

```powershell
git status --short
git diff --check
git diff
```

`git diff` 不显示未跟踪新文件；也需检查 `git status` 列出的新增源码、脚本和文档。

## 向平台提交之前

GitHub 连接器在上游提交 `758745870260c8ad771ed6e84ecd581d6f545290` 返回了 Erdős 382
对应证明路径的匹配记录。因此新增文件是本地独立完成的证书，不能据此宣称关闭新的平台节点。
批量线上去重受到 HTTP 500/502/429 与超时影响，未能完整核实。
向平台提交前应重新检查当前 main、同目标待合并 PR 和平台状态。
发布个人成果归档与向平台提交解答是两项不同动作。

缓存、下载包和保留仓库均未删除。旧模块仍有弃用 API、模块导入和未使用战术警告；
本轮构建通过不代表整个历史源码已达到零警告。

## 2026-12-04 后续进展

A158110 一般递推与 a₁₄（825 位）已验证并发布。mo-181683 的上游本地检查 accepted；[PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) 已存在、open、未合并；当前没有官方检查结果，平台验收仍待确认。详见 [PLATFORM-SUBMISSIONS.md](PLATFORM-SUBMISSIONS.md)。
