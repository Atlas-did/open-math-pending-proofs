# 平台提交进展（2026-12-04）

当前用户决定：先公开个人成果，官方平台提交留待以后。此项暂不继续操作，也无需点击旧的 MCP 表单。证明和公开分支均保留。


## 真实状态

最新状态：证明分支已推送并核对。用户随后明确选择改用已登录的 CLI/API，
不再等待先前的 MCP 表单。实际向创建 PR 接口发送了一次 POST，请求返回 HTTP 502；
随后按完整来源分支查询全部状态的 PR，结果为 []；完整作者/题号检索也返回 0。
因此本次没有创建成功。现在无需寻找 Submit 按钮，也没有追加权限的必要。
待服务恢复后重试，重试前先核对实际远端 PR 状态，避免歧义响应造成重复提交。
见 [这次实际创建请求的记录](platform/mo181683-cli-create-attempt.json)。

**mo-181683.R2.H1 的平台 PR 尚未创建。**
它已经通过最新上游 tools/lint.py、tools/check.sh 的本地检查，最终只依赖
propext、Classical.choice、Quot.sound。检查所用的前置 statement/reduction 与当前上游一致。
这份证明覆盖完整 H1（1≤h≤2048），不覆盖 H2（h>2048），不解决根题。

已准备只新增 `proofs/mo-181683.R2.H1.lean` 的本地提交。
Git 传输、GitHub Git 数据 API、Contents API 和 MCP 创建分支均遇到 HTTP 500/502、429
或连接超时；浏览器的 compare 页面也显示服务端超时。没有收到 401/403 权限拒绝。
由于创建分支的错误响应可能不完整，**下次重试前须先读取实际远端分支及 PR 状态**，
不能假设所有操作都没有产生效果，也不能直接重复创建 PR。此次从未调用成功的 PR 创建步骤。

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
