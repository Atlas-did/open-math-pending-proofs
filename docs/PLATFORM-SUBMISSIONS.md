# 平台提交进展（2026-12-04）

当前目标：继续推进数学成果并提交平台。已有 PR 无需重复创建，其他目标先查重再证明。

## 真实状态

[PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) 已存在、open、未合并；当前没有官方检查结果，平台验收仍待确认。
2026-12-04 通过 GitHub API 复核：head 为
`f4c4ba14074b7dd007b88e51bb708e31f7459745`，只改动一个证明文件；
check-runs 为 0、commit statuses 为 0、普通评论为 0。
远端证明与通过本地检查的源码 SHA256 一致（见工作区 results/mo181683-platform-submission.json）。
尚未证明被批量检查器收录，也没有平台验收结论。

较早的 CLI 创建请求曾返回 HTTP 502，随后查询未发现 PR；这是历史观察，
不能继续作为当前不存在 PR 的依据。原始请求记录保留在
[历史创建请求记录](platform/mo181683-cli-create-attempt.json)。

`mo-181683.R2.H1` 已通过所核对上游版本的 tools/lint.py 和 tools/check.sh 本地检查，
最终只依赖 propext、Classical.choice、Quot.sound。
它覆盖完整 H1（1≤h≤2048），不覆盖 H2（h>2048），不解决根题。

批量检查工作流存在，但调度频率不等于实际入队证明。后续应核对可信 batch-check
运行的 census/route/verdict 工件与准确 PR/head 对，再判断是否被收录。

## 已完成并上传的新数学结果

A158110 的一般系数递推和 a₁₄（825 位）均已编译和公理审计，完整研究工程构建通过。
研究仓库提交：[c701a1a](https://github.com/Atlas-did/lehmer-phi-lean/commit/c701a1adc9e41216a0409c41e6c3d87dd991b2c5)，远端 SHA 已核对。
详见 [A158110-RECURRENCE.md](A158110-RECURRENCE.md)。它不关闭无界平台目标。

## 54 条归档证明的提交筛选

Git 精确文件清单以提交 `14ce91258ec02eb5bdbcda25173143268dd691e8` 为准，
检查时间 `2026-12-03T15:52:15.228481+00:00`。54 条中有 24 个目标已有上游证明；
另有 29 个目标被平台 earliest 索引报告为已有排队 PR。
剩余的 oeis-a095017.R1.H1 也查到多个同题 PR，部分批量 PR 描述包含准确文件路径，
但 Files changed 接口报错，未完成最后的文件清单核对。
因此没有把这 54 条整批重复提交。已有证明只有满足平台更短证明门槛时才可能作为替换候选。

| 目标 | 筛选结果 | 线索 |
| --- | --- | --- |
| `arxiv-2511.05603.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/arxiv-2511.05603.R1.H1.lean) |
| `arxiv-2512.22413.R1.H1` | 平台索引报告已有排队 PR | [#175526](https://github.com/lefttosolve2/open-math-agents/pull/175526) |
| `arxiv-2602.08286.R1.H1` | 平台索引报告已有排队 PR | [#175271](https://github.com/lefttosolve2/open-math-agents/pull/175271) |
| `Erdos382.erdos_382.parts.ii.R1.H2.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/Erdos382.erdos_382.parts.ii.R1.H2.R1.H1.lean) |
| `Erdos853.erdos_853.parts.i.R1.H2.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/Erdos853.erdos_853.parts.i.R1.H2.R1.H1.lean) |
| `oeis-a005843.R2.H1` | 平台索引报告已有排队 PR | [#181149](https://github.com/lefttosolve2/open-math-agents/pull/181149) |
| `oeis-a007491.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a007491.R1.H1.lean) |
| `oeis-a059965.R1.H1` | 平台索引报告已有排队 PR | [#162092](https://github.com/lefttosolve2/open-math-agents/pull/162092) |
| `oeis-a062251.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a062251.R1.H1.lean) |
| `oeis-a063793.R1.H1` | 平台索引报告已有排队 PR | [#127032](https://github.com/lefttosolve2/open-math-agents/pull/127032) |
| `oeis-a065382.R1.H1` | 平台索引报告已有排队 PR | [#160234](https://github.com/lefttosolve2/open-math-agents/pull/160234) |
| `oeis-a069160.R1.H1` | 平台索引报告已有排队 PR | [#162796](https://github.com/lefttosolve2/open-math-agents/pull/162796) |
| `oeis-a073316.R1.H1` | 平台索引报告已有排队 PR | [#157425](https://github.com/lefttosolve2/open-math-agents/pull/157425) |
| `oeis-a077510.R1.H1` | 平台索引报告已有排队 PR | [#150382](https://github.com/lefttosolve2/open-math-agents/pull/150382) |
| `oeis-a083382.R1.H2.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a083382.R1.H2.R1.H1.lean) |
| `oeis-a083414.R1.H1` | 平台索引报告已有排队 PR | [#148815](https://github.com/lefttosolve2/open-math-agents/pull/148815) |
| `oeis-a087811.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a087811.R1.H1.lean) |
| `oeis-a087952.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a087952.R1.H1.lean) |
| `oeis-a092950.R1.H1` | 平台索引报告已有排队 PR | [#117023](https://github.com/lefttosolve2/open-math-agents/pull/117023) |
| `oeis-a095017.R1.H1` | 同题 PR 候选，文件核对未完成 | [#178071](https://github.com/lefttosolve2/open-math-agents/pull/178071) |
| `oeis-a099501.R1.H1` | 平台索引报告已有排队 PR | [#163824](https://github.com/lefttosolve2/open-math-agents/pull/163824) |
| `oeis-a101183.R1.H1` | 平台索引报告已有排队 PR | [#155913](https://github.com/lefttosolve2/open-math-agents/pull/155913) |
| `oeis-a103274.R1.H1` | 平台索引报告已有排队 PR | [#116032](https://github.com/lefttosolve2/open-math-agents/pull/116032) |
| `oeis-a108068.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a108068.R1.H1.lean) |
| `oeis-a154257.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a154257.R1.H1.lean) |
| `oeis-a154258.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a154258.R1.H1.lean) |
| `oeis-a154285.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a154285.R1.H1.lean) |
| `oeis-a154940.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a154940.R1.H1.lean) |
| `oeis-a155860.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a155860.R1.H1.lean) |
| `oeis-a182049.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a182049.R1.H1.lean) |
| `oeis-a188861.R1.H1` | 平台索引报告已有排队 PR | [#154413](https://github.com/lefttosolve2/open-math-agents/pull/154413) |
| `oeis-a204844.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a204844.R1.H1.lean) |
| `oeis-a205321.R1.H1` | 平台索引报告已有排队 PR | [#167521](https://github.com/lefttosolve2/open-math-agents/pull/167521) |
| `oeis-a212487.R1.H1` | 平台索引报告已有排队 PR | [#149729](https://github.com/lefttosolve2/open-math-agents/pull/149729) |
| `oeis-a212488.R1.H1` | 平台索引报告已有排队 PR | [#173749](https://github.com/lefttosolve2/open-math-agents/pull/173749) |
| `oeis-a213883.R1.H1` | 平台索引报告已有排队 PR | [#178525](https://github.com/lefttosolve2/open-math-agents/pull/178525) |
| `oeis-a214495.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a214495.R1.H1.lean) |
| `oeis-a214496.R1.H1` | 平台索引报告已有排队 PR | [#167435](https://github.com/lefttosolve2/open-math-agents/pull/167435) |
| `oeis-a214498.R1.H1` | 平台索引报告已有排队 PR | [#177253](https://github.com/lefttosolve2/open-math-agents/pull/177253) |
| `oeis-a216539.R1.H1` | 平台索引报告已有排队 PR | [#150357](https://github.com/lefttosolve2/open-math-agents/pull/150357) |
| `oeis-a228144.R1.H1` | 平台索引报告已有排队 PR | [#178478](https://github.com/lefttosolve2/open-math-agents/pull/178478) |
| `oeis-a232186.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a232186.R1.H1.lean) |
| `oeis-a234429.R1.H1.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a234429.R1.H1.R1.H1.lean) |
| `oeis-a234429.R1.H2.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a234429.R1.H2.R1.H1.lean) |
| `oeis-a234429.R1.H3.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a234429.R1.H3.R1.H1.lean) |
| `oeis-a237710.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a237710.R1.H1.lean) |
| `oeis-a258173.R1.H1` | 平台索引报告已有排队 PR | [#153613](https://github.com/lefttosolve2/open-math-agents/pull/153613) |
| `oeis-a261176.R1.H1` | 平台索引报告已有排队 PR | [#178000](https://github.com/lefttosolve2/open-math-agents/pull/178000) |
| `oeis-a279040.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a279040.R1.H1.lean) |
| `oeis-a307542.R1.H1` | 平台索引报告已有排队 PR | [#143322](https://github.com/lefttosolve2/open-math-agents/pull/143322) |
| `oeis-a361930.R1.H1` | 平台索引报告已有排队 PR | [#178421](https://github.com/lefttosolve2/open-math-agents/pull/178421) |
| `oeis-a362018.R1.H1` | 平台索引报告已有排队 PR | [#154900](https://github.com/lefttosolve2/open-math-agents/pull/154900) |
| `oeis-a369831.R1.H1` | 平台索引报告已有排队 PR | [#176939](https://github.com/lefttosolve2/open-math-agents/pull/176939) |
| `oeis-a389835.R1.H1` | 上游已有同目标证明 | [固定提交文件](https://github.com/lefttosolve2/open-math-agents/blob/14ce91258ec02eb5bdbcda25173143268dd691e8/proofs/oeis-a389835.R1.H1.lean) |


## 可复核记录

- [实际提交状态与错误摘要](platform/mo181683-platform-submission.json)
- [最新官方本地 accepted](platform/mo181683-current-official-verdict.json)
- [当前检查器输入和依赖哈希](platform/current-checker-inputs.json)
- [固定提交的完整路径筛选](platform/current-platform-targets.json)
- [平台 earliest 索引原始响应](platform/current-platform-pending.json)
- [新研究成果发布记录](platform/a158110-publication.json)

一个旧版检查器运行为换用最新版而中断，已保留中断记录，并恢复历史 accepted 归档。
本轮最终判定使用独立的最新官方 checker accepted 文件，不把中断当作证明失败或新反例。
平台分值暂存规则仍适用：有限子步骤的本地通过，不等于立即获得目录积分。

## 2026-12-04 新一轮筛选

筛查 124 个看似有限范围的节点，earliest 索引未返回其中 28 个。
进一步核对 38,143 个当前上游证明路径（非截断目录树）和 GitHub 标题、正文搜索，
发现索引缺项：A350034 有单文件 PR #114372，A344620、A376287、A291056、A076768 等
另有批量 PR 正文线索。批量 PR #182788 的 Files 接口返回 500，不能据此确认文件内容。
因此这轮没有重复提交这些候选；“索引里没有”不作为无人提交的证据。
原始筛查保存在工作区 results/finite-step-screen.json。

Lehmer 支线新增四条不限制素因子数量的局部同余声明，已编译和公理审计。
它们作为个人研究成果公开；仍未关闭完整 A037225 节点。

## 已提交的更短证明替换（2026-12-04）

[PR #190983](https://github.com/lefttosolve2/open-math-agents/pull/190983) 已创建，当前 open，未合并，官方验收待确认。
准确 head：`242da3633015f08d65b3d2bd550d33969fb41b94`。远端 PR 只有一个提交，
仅替换 `proofs/Erdos853.erdos_853.parts.i.R1.H2.R1.H1.lean`，源码哈希与本地 accepted 版本一致。

对当前上游已有的 26 条本地证明，按官方 `tools/prooflen.py` 比较，8 条满足
“至少短 5% 且少 20 个有效字符”的替换门槛。这不表示新增解决了 8 道题。
本轮选择完整节点：偶素数间隙 74..106。有效字符从 2181 减至 1530（少 651，约 29.8%）。
当前上游本地检查器与准确目标审计返回 accepted。这里只是更短证明替换，不解决无界素数间隙猜想。

首次 REST 和 GraphQL 创建失败，连接器也只渲染了表单。后将分支历史简化为单个上游父提交，
保持证明源码和文件树完全不变；GitHub compare 返回准确的单文件差异，随后 CLI/API 成功创建 PR。
这些观察不能证明所有历史创建错误都由提交历史引起。先前的创建表单无需再提交。

mo-181683 的 PR #190196 也已使用准确 lease 整理为单个上游父提交；其证明、文件树与已通过本地检查的版本一致。
该 PR 当前 head 为 `f4c4ba14074b7dd007b88e51bb708e31f7459745`，仍仅新增一个证明文件。
两个 PR 当前均未观察到官方 verdict；没有把本地 accepted 当成线上验收。

- [Erdős 853 实际提交状态](platform/erdos853-shorter-submission.json)
- [官方本地 checker verdict](platform/erdos853-shorter-verdict.json)
- [固定检查器输入哈希](platform/erdos853-shorter-check-inputs.json)
- [更短证明门槛审计](platform/shorter-proof-audit.json)

## Büchi H3 的验证与查重（2026-12-04）

`Buchi.buchi_problem_M5.R1.H2.R1.H3` 已通过本地 Lean 4.33.1、准确目标和公理审计，
耗时 163.951 秒。当前上游两份 OMA 依赖与验证快照一致，当前 lint 通过。
它只排除 c≤6 的有限规范化半降量，不解决无界 Büchi 问题。
已存在同题 [PR #122852](https://github.com/lefttosolve2/open-math-agents/pull/122852) 和
[PR #175269](https://github.com/lefttosolve2/open-math-agents/pull/175269)，后者 Files 清单确认准确路径。
不重复提交。当前本地清单增加为 55 条 / 1288 目录权重；上文 54 条的筛选仍是历史快照。
验证证据：[独立审计](verification/2026-12-04-buchi-h3-audit/report.json)。

## 目标交付核对（2026-12-04）

原目标是推进数学成果并上传至 Open Math Agents 等平台。现已核实：

- Lehmer 的 7 条新增结构声明、源码、构建与公理审计记录和研究计划已公开。
- mo-181683 完整有限节点已上传为 PR #190196；Erdős 853 的更短有限节点证明已上传为 PR #190983。
- 两份 PR 各一个提交、一个目标文件；当前远端源码字节与本地 accepted 源码一致。
- 当前 55 份归档证明的 SHA256 与成功审计一一匹配，发布包一致性检查通过。

[交付审计](platform/goal-delivery-audit.json)记录实际提交、源码哈希和检查范围。
两份 PR 当前仍 open、未合并，check-runs/statuses/comments 均未返回官方验收结论。
交付完成只表示上述数学推进和实际上传已完成，不表示平台已验收、授分，或完整猜想已解决。
