# MathResearch 文档中心

主研究目录是 **D:\MathResearch\**，本身不是 Git 仓库。本文件是整个工作区的文档入口。
会话临时目录 C:\Users\finef\.dsh\im 不属于成果目录。状态入口更新：2026-12-11。

## 当前状态

- [EG 的度三局部桥及独立复编](research/eg/B-BRIDGE-2026-12-10.md)；
  [Miklós 文献范围与有限分类计划](research/candidates/miklos-k2-2026-12-10.md)，
  已纠正条件归约与无条件大 n 结果的混淆；k=5 现已通过 n=18 的完整有限基阶闭合，
  由论文 Theorem 5.2 覆盖所有更大阶。完整证据见
  [k=5 基阶报告](research/candidates/miklos-k5-finite-2026-12-11/README.md)；
  这是证书辅助的计算证明，不是 Lean 形式化，文献优先权仍未确认。
- 新的结构核查：[k=5 的 n=17→18 基阶移位候选](research/candidates/miklos-k5-finite-2026-12-11/LEMMA-CHAIN-AUDIT-2026-12-12.md)：路径/匹配界已 Lean 形式化到任意源阶 `m≥4k−3`，单边细分保持树也已形式化；毛毛虫骨架与度矩阵归约仍待完成。原先的 `4k−5` 贪心论证在 k=5、n=15 时差 1，不成立为证明。
- 新交付：[五边形 C8 与条件计数接口](verification/eg-pentagon-c8-2026-12-10/README.md)，
  已独立复编全部六个声明；[本轮三候选筛选](platform/candidate-screen-2026-12-10/README.md)
  未选出可立即开工的新节点，没有领题或提交。

- 档案有 99 个 step 证明文件，目录权重 2011，均不等于平台得分或首次解答数。
- 99 条现由四组独立审计覆盖：55 条（2026-12-04 统一发布，权重 1288）、
  7 条（recent-seven，132）、29 条（remaining-29，467）、8 条（2026-12-08 批次，124）。
  合并索引 [proofs-99.json](verification/proofs-99.json) 逐条核对当前 SHA256；
  四组来自不同运行，未声称一次新的 99 条统一重编。
- [跨平台最新报告](PROGRESS-2026-12-09.md)、[研究方向核对](REVIEW-2026-12-09.md)
  与 [Erdős–Gyárfás 审计](research/erdos-gyarfas-audit/README.md) 是当前入口。
- SNC 主线：[第 06 讲及 Lean 复编说明](research/snc/lecture-06.md)、
  [删弧/blow-up/剪枝逐项审计](research/snc/deletion-audit-2026-12-10.md)、
  [匹配—秩续篇](research/snc/matching-rank-pruning-2026-12-10.md)、
  [维护日志](research/snc/maintenance-2026-12-10.md)。最新 PR 精确 head：
  [10:42–10:46 UTC](platform/pr-maintenance-2026-12-10-1042-1046.json)；最新 batch census：
  [07:41 UTC](platform/pr-maintenance-2026-12-10-0741.json)，profile：
  [10:53 UTC](platform/ego-profile-2026-12-10-1053.json)。
- 新补完 Erdős 382 间隔 9–12 的证书；间隔 ≥13 仍开放。
- Lehmer 主工程与成果副本各有 70 个根目录 Lean 源文件；results/ 的 20 个导出另计。
- A037225 新推论：合数反例 ω≥8，商二正整数解满足 512∣n−1。完整猜想未解决。
- mo-181683 的 25 分有限节点单独存放，不计入此批；保留先前官方检查记录。

## 阅读顺序

- [侧观察日志与研究模式](research/discoveries/README.md)：D001–D003 的状态及“复现/形式证书/新结果”边界。
- [Corrádi–Kátai and Sheffield–Xi source audit](research/candidates/CK-Sheffield-review-2026-12-10.md).
- [Sheffield–Xi candidate status](research/candidates/sheffield-xi-2026-12-10.md): prior result found; withdrawn from new-target list.
- [Sheffield–Xi finite-witness verification](verification/sheffield-a4-2026-12-10/README.md): pinned local build and axiom receipt.
- [SNC matching–rank pruning audit](research/snc/matching-rank-pruning-2026-12-10.md): secondary matching minimality, shared polynomial variables, kernel lifts and the final cardinality ledger.

新增工程证据：[104 点证书复编](verification/eg-devallibus104-2026-12-09/README.md)、
[168 点有限可行性评估](verification/eg-168-feasibility-2026-12-09/README.md)、
[八条 PR 只读快照](platform/pr-maintenance-2026-12-09-evening.json)。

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

个人成果历史公开归档记录见 [发布入口](GITHUB-PUBLICATION.md)。平台提交已实际发生，
当前验收/积分以 [逐 PR 状态](SUBMISSION-STATUS.md) 和上述最新报告为准。
