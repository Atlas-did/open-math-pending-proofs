# 研究时间线（截至 2026-12-03）

## 阶段一：环境搭建

- 建 FormalConjectures 检查环境（Lean 4.33.1），锁定平台提交所用 commit
  `9097e2f90e66d2f6244209cb1c07f7120d17ec53`；踩坑记录见 `docs/ENVIRONMENT.md`
  （git 无 HOME、克隆中断、lake manifest 的 .invalid rev 等）。

## 阶段二：Lehmer / KPhi 线

- `k * phi(n) = n - 1` 无解：从 2 个素因子一路做到 `LehmerSmallOmega`（ω≤5 汇总），
  再推进到 `OmegaSeven`（ω≥7）与 `OmegaEight`（ω≥8）。
- 相关：`A037225Constraints`（A037225 反例约束，含 2-adic）、`OEIS158110`（a₀…a₁₃，
  a₁₃ 为 661 位）、`Mcriterion`（Mersenne/Wieferich 判据）。
- 成果封存到 `repos/lehmer-lean`；论文笔记走 `repos/lean-lehmer-notes`，
  PR #3（A037225 约束）与 PR #4（ω≥8）已提交、仍 open。

## 阶段三：平台扫描与 mo-181683

- 建平台快照：18,668 reductions / 31,150 statements（`repos/platform-repo/open-math-agents-main`）。
- 完成 25 分步骤 `mo-181683.R2.H1`（有限缺陷证明，48 万字节），官方 `tools/check.sh` accepted；
  材料在 `repos/mo-181683-proof`。
- 建立三查工具链（风险/冲突/engines）与 desk 领取流程，记录在 `notes/`。

## 阶段四：平台证明批量产出（2026-12-03）

- 平台提交界面损坏，改为先放仓库：新建公开仓库 `Atlas-did/open-math-pending-proofs`
  （私有 `oma-pending-proofs` 同步）。
- 当日产出并验证 53 条 step 证明，共 1252 分；覆盖显式见证、有限段、孪生素数、素数间隙等。
- 全部通过 lint、Lean 4.33.1 编译、axioms 审计；清单见 `docs/PROOF-INDEX.md`。
- 文档同步：本 docs 目录、暂存清单从 29 条更新到 53 条、根 README 重写、审计答复归档。

## 当前里程碑

| 指标 | 数值 |
| --- | --- |
| 本地平台 step 证明 | 55 条 / 1288 目录权重（平台验收另计） |
| 最大单条 | Erdos853 间隙 57 分 |
| 大步骤 | mo-181683.R2.H1，25 分，check.sh accepted |
| Lehmer 线 | ω≤5 汇总 + ω≥7 + ω≥8 + A037225 + A158110 a₁₃ |
| 待合并 PR | #3、#4（lean-lehmer-notes） |


## 2026-12-03 晚间：提交前复核与小幅推进

- 原有 53 条全部重跑 lint、编译、目标校验及公理审计；新增 Erdős 382 间隔 9–12 的分解证书通过同样检查。
- 当前 54 条 / 1280 目录权重。该统计不代表平台授分或新颖性；批量线上去重仍受服务错误与限流影响。
- 新增 A037225OmegaEight：合数反例 ω≥8、商二正整数解 512∣n−1；三条新增声明公理审计通过。
- 补齐文档入口、机器可读验证矩阵、可复现脚本；本轮未提交 Git、未推送 GitHub。

## 2026-12-03：按用户授权发布 GitHub

两个公开成果仓库已推送并核对远端提交；见 [发布记录](GITHUB-PUBLICATION.md)。

## 2026-12-04 后续进展

A158110 一般递推与 a₁₄（825 位）已验证并发布。mo-181683 的上游本地检查 accepted；[PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) 已存在、open、未合并；当前没有官方检查结果，平台验收仍待确认。详见 [PLATFORM-SUBMISSIONS.md](PLATFORM-SUBMISSIONS.md)。

## 2026-12-04：Büchi H3 归档补审计

新增的最小规范化半降量有限节点通过目标与公理审计，当前 55 条 / 1288 目录权重。
原有 54 条源码哈希仍与历史成功审计一致。同题已有 PR，不重复提交，也不声称解决无界 Büchi 问题。
