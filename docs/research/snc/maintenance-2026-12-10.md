# SNC 研究维护记录（2026-12-10）

## 本轮结论

- δ=1、2、3 的最小出度 Seymour 顶点结果已 Lean 形式化；δ=4 的基数版本也已形式化，是 Bai–Li–Park 已知强匹配定理的推论。源码、工具链和验收边界见本目录 `README.md`、`DELTA4-COMPLETION.md`。
- OpenAI 2026-09-23 预印本的 43 个 SNC Lean 模块已在固定版本 `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`、Lean 4.34.1 / Mathlib `d13f23b7…` 独立构建通过；主定理公理为 `propext`, `Classical.choice`, `Quot.sound`，无 `sorryAx`。这是固定版本的复编与依赖审计，不等于同行评审。
- 校正第 06 讲：好点的见证应是 `x_n → x_i → x_j`；端点移动所得的反馈性质对任意有向图仍成立，缺口出现在锦标赛中依赖完全可比性的后续分类；第二出邻域定义显式排除 `v` 与一步出邻点，以对齐 Lean 的精确距离二定义。清理了过期 δ=3/4 进度说法和平台状态，旧阶段性章节作为历史保留。

## 平台与 PR 快照

- GitHub 只读快照在 2026-12-10 07:41 UTC 重读 8 条跟踪中的开放 PR。全部仍 open，head 未变化；每个 head 有 0 个 check runs、0 个 commit statuses，combined status 为 `pending`。批次 workflow #48486955922 后来于 07:41:45 成功完成，其 `bcensus` artifact #16373446318（07:34 UTC，SHA-256 `65beb595…`）把 #190983 exact head 列在 `done.tsv` 和 `recheck.tsv`，但没有新的 accepted verdict；其他 7 个 head 未出现，单次缺席不表示拒绝。详见 [`../../platform/pr-maintenance-2026-12-10-0741.json`](../../platform/pr-maintenance-2026-12-10-0741.json)。
- Ego Browser 于 05:59 UTC 只读刷新 Left to Solve 公开个人页：1 条 verified Lean proof、8 分、0 个 open roots solved、0 个 statements in review；网页列 9 个 linked PR（7 sent、2 merged），其中 #227694 +8 分，#227682 merged 但无 linked score。机器快照：[`../../platform/ego-profile-2026-12-10.json`](../../platform/ego-profile-2026-12-10.json)。
- GitHub 跟踪账本的 8 个 open 与个人页的 7 sent 是不同口径；不将两者相加。新 census artifact 只报告队列路由/复核，不提供新的 accepted verdict 或个人积分；积分仍引用独立的 05:59 UTC profile 快照。

## 尚需推进

1. 第 2 节删弧势函数、blow-up 的三个集合界，以及第 3–4 节剪枝—极值闭合已拆账并对照 Lean，见 [`deletion-audit-2026-12-10.md`](deletion-audit-2026-12-10.md)。其中最大匹配交换、共享系数的一次性选择、核向量独立性和最终秩界已另写成[续篇](matching-rank-pruning-2026-12-10.md)；没有把不同矩阵块错误地当作可独立选系数。
2. δ=2/3 的数学与 Lean 工作已完成；如继续强化，应先核对既有论文与项目 Lean 结果，不把 δ=4 已有定理形式化重复宣称为新结果。
3. 继续只读跟踪八条开放 PR。Git CLI 直连因连接重置失败；改用已授权的 GitHub MCP API 发布 18 个受跟踪文件到 [`Atlas-did/oma-pending-proofs`](https://github.com/Atlas-did/oma-pending-proofs/commit/a1c1edd105339894a5d2ad7e21a2714ce36b61c8)（commit `a1c1edd`），并同步到公开镜像 [`Atlas-did/open-math-pending-proofs`](https://github.com/Atlas-did/open-math-pending-proofs/commit/dd21ae9d18f91cf1d4ca5ecee97d38589edc2190)（commit `dd21ae9`）。GitHub 连接器没有工作流/census 下载工具，因此本轮没有新 census verdict。

## 本地交付

- 讲义：[`lecture-06.md`](lecture-06.md)
- δ=4 已知定理的 Lean 形式化记录：[`DELTA4-COMPLETION.md`](DELTA4-COMPLETION.md)
- OpenAI 固定版本复编审计：[`../../verification/openai-snc-adc7f124/report.json`](../../verification/openai-snc-adc7f124/report.json)
- 讲义纠错和状态刷新本身没有新增 Lean 证明或平台提交。
- 本轮删弧—blow-up—剪枝审计及状态文档已发布到研究仓库 commit [`9ddc974`](https://github.com/Atlas-did/oma-pending-proofs/commit/9ddc97457d1bf969de3c8123234f2b70ecde86cf)，并同步到公开镜像 commit [`957a0ab`](https://github.com/Atlas-did/open-math-pending-proofs/commit/957a0ab44393e42aa622b45c3ff818b442c2f91a)。两边的提交树 SHA 一致。
- 07:41 UTC PR 快照与 07:23 UTC 的状态相同；新 census 只为 #190983 exact head 标注 done/recheck，未证明新验收或拒绝，也没有 head 变化。个人积分没有再刷新。

## 后续续记（2026-12-10）

- 已按“尚需推进”第 1 项重放最大匹配—局部最大秩系数—核向量独立性链，并与固定版 Lean 43 文件导入闭包逐条对照。重点厘清了最小原冲突边数为何必要、同一 `a_{pi}`/`b_{sj}` 跨块复用时怎样用有限非零多项式乘积同时选值，以及 `|H|≥k+rank(NL)≥k+ℓ+t−|Z|` 的计数。详见 [`matching-rank-pruning-2026-12-10.md`](matching-rank-pruning-2026-12-10.md)。
- 这是对已审计固定版本的推导复盘，没有改 Lean 源码或重复编译；既有固定版本 build 与公理收据仍见上方 `report.json`。
- 本轮平台刷新更新在 [10:42–10:46 UTC 精确 head 快照](../../platform/pr-maintenance-2026-12-10-1042-1046.json) 和 [10:53 UTC profile](../../platform/ego-profile-2026-12-10-1053.json)：8 条跟踪 PR 仍 open、head 不变、checks/statuses 空；profile 仍 1 条 verified proof / 8 分 / 0 open roots。
