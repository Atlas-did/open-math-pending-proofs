# MathResearch 文档中心

主研究目录是 **D:\MathResearch\**，本身不是 Git 仓库。本文件是整个工作区的文档入口。
会话临时目录 C:\Users\finef\.dsh\im 不属于成果目录。最后核对：2026-12-03。

## 当前状态

- 54 条本地 step 证明，目录权重 1280；本轮重新编译并核对当前源码哈希、公理依赖。
- 新补完 Erdős 382 间隔 9–12 的证书；间隔 ≥13 仍开放。
- Lehmer 主工程与成果副本各有 69 个根目录 Lean 源文件；results/ 的 20 个导出另计。
- A037225 新推论：合数反例 ω≥8，商二正整数解满足 512∣n−1。完整猜想未解决。
- mo-181683 的 25 分有限节点单独存放，不计入此批；保留先前官方检查记录。

## 阅读顺序

1. [STATUS.md](STATUS.md)：当前成果、验证范围和仍需核对的线上状态。
2. [PROOF-INDEX.md](PROOF-INDEX.md)：每条证明的目录分值、验证结果与 SHA256 摘要。
3. [RELEASE-CHECK.md](RELEASE-CHECK.md)：本轮改动与待提交文件范围。
4. [LEAN-PROJECTS.md](LEAN-PROJECTS.md)：三个 Lean 工程、工具链与命令。
5. [REPOS.md](REPOS.md)：本地目录、远端和现有 PR。
6. [NOTES-GUIDE.md](NOTES-GUIDE.md)：notes、results、publish 的分类导航。
7. [ENVIRONMENT.md](ENVIRONMENT.md)：依赖、代理和 Windows/Lean 经验。
8. [HISTORY.md](HISTORY.md)：阶段时间线。

## 工程与成果位置

| 路径（相对 D:\MathResearch） | 角色 |
| --- | --- |
| lean/lehmer | Lean 4.36 主工程 |
| lean/platform-check/formal-conjectures-9097e2f... | Lean 4.33.1 锁定平台检查副本 |
| lean/formal-conjectures/formal-conjectures-main | 上游 statement 定义来源 |
| repos/oma-pending-proofs | 平台证明的本地真源；公开远端 open-math-pending-proofs |
| repos/platform-pending-2026-12-03 | 证明暂存副本 |
| repos/lehmer-lean | Lehmer 研究成果副本 |
| repos/mo-181683-proof | 独立大步骤材料 |
| repos/lean-lehmer-notes | 已有研究 PR 所在仓库 |
| repos/platform-repo/open-math-agents-main | 平台快照与官方 lint 工具 |

## 验证标准

平台 step 使用 Lean 4.33.1，FormalConjectures 锁定
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`。
每条证明须通过官方 lint、编译、指向准确上游目标的校验，且公理依赖只含
propext、Classical.choice、Quot.sound。
[机器可读矩阵](verification/latest.json) 绑定完整源码哈希；索引生成器会拒绝缺失、过期或未通过的记录。
本地验证、个人 GitHub 归档、平台验收分别记录，不相互代替。

2026-12-04 更新：[平台提交状态](PLATFORM-SUBMISSIONS.md)，[A158110 递推与 a₁₄](A158110-RECURRENCE.md)。

个人成果公开归档已完成，新增 135 份材料；[发布入口](GITHUB-PUBLICATION.md)。平台提交暂缓。
