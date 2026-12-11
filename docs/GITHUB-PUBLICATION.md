# GitHub 发布记录（2026-12-03）

用户授权发布后，以下两个公开仓库的 main 已推送成功；推送后用 git ls-remote 核对了远端 SHA，
并确认两个本地工作区干净。以下为成果提交，后续文档提交记录本页。

| 仓库 | 成果提交 | 内容 |
| --- | --- | --- |
| [Atlas-did/open-math-pending-proofs](https://github.com/Atlas-did/open-math-pending-proofs) | [c4e614a](https://github.com/Atlas-did/open-math-pending-proofs/commit/c4e614ac172ad8f79054e79896e6897783e082a6) | 54 条证明、Erdős 382 证书、验证工具及审计记录 |
| [Atlas-did/lehmer-phi-lean](https://github.com/Atlas-did/lehmer-phi-lean) | [55f1f83](https://github.com/Atlas-did/lehmer-phi-lean/commit/55f1f83a1b5b164ba32c67f9a374e52c6722468c) | A037225 的 ω≥8、mod 512 推论与审计记录 |


核对凭据：[github-publication.json](github-publication.json)。此前 STATUS、HISTORY 和 RELEASE-CHECK
中的“未提交/未推送”描述的是审计准备阶段；此后已按用户授权发布。
本次发布的是个人成果归档，没有向 open-math-agents 新建或合并 PR。
平台的重复提交检查仍需单独进行，55 条本地证明不等于 55 个新平台解答。

## 2026-12-11：Miklós k=5 完整基阶证书

`research: close k=5 caterpillar base case` (`fd0516e`) 增加 n=18 的完整轨道证据、
独立审计器、八片归约输入、端到端复放回执，并更新研究状态入口。该有限证书结合
原论文 Theorem 5.2 覆盖 k=5 全阶；它不是 Lean 形式化，也不声称文献首证。

两个公开仓库保留各自历史后首次同步到共同 head `69dee0d`；随后更新见下方追加记录：
[oma-pending-proofs `69dee0d`](https://github.com/Atlas-did/oma-pending-proofs/commit/69dee0ddf482bfecca1486701beb094b3e021631)，
[open-math-pending-proofs `69dee0d`](https://github.com/Atlas-did/open-math-pending-proofs/commit/69dee0ddf482bfecca1486701beb094b3e021631)。
`fd0516e` 是研究变更提交，`69dee0d` 是合并两边历史后的首个共同远端头。
复放和清单核验记录见 [k=5 研究报告](research/candidates/miklos-k5-finite-2026-12-11/README.md)
和工作区 `MANIFEST.md`（当时 3,253 项，missing/changed/unlisted 均为 0）。
没有向 Left to Solve 新建 PR 或认领问题。

同日后续研究更新 [`0d8ce21`](https://github.com/Atlas-did/oma-pending-proofs/commit/0d8ce21ce015709bc5129ac57bfbec8cb357b0f6)
及公开镜像 [`0d8ce21`](https://github.com/Atlas-did/open-math-pending-proofs/commit/0d8ce21ce015709bc5129ac57bfbec8cb357b0f6)
加入候选 `4k−3 → 4k−2` 基阶移位论证、Lean 算术检查和 400,221 条 n=17 来源匹配容量审计。
该论证仍待完整图论审查，未作新颖性声明；两远端在推送后回读一致。

## 2026-12-11：基阶移位结构审查

本轮记录了 Lemmas 4.1 与 5.1 可能将 `4k−2` 基阶继续降到 `4k−3` 的论证，
并对 `k=5` 的四条路径容量做了 Lean 4.36 算术核验；同时从全部 400,221 个保存的
n=18 归约目标重算 n=17 来源路径的匹配容量，零条低于贪心阈值。证明仍是候选，
未声称新定理或文献优先权。源码/收据在 [基阶移位研究记录](research/candidates/miklos-k5-finite-2026-12-11/BASE-SHIFT-2026-12-11.md)。

## 权限

本次使用现有本地 Git 凭据即可推送这两个公开仓库；GitHub MCP 的账号与仓库读取也已验证。
本次没有测试 MCP 的写入权限。若后续使用 MCP 直接修改文件或创建、更新 PR，
授权这两个目标仓库的 Contents 和 Pull requests 读写权限即可。


## 2026-12-04：个人数学成果完整公开归档

已按用户决定先公开个人成果，官方平台提交以后再补。

| 公开仓库 | 内容 |
| --- | --- |
| [lehmer-phi-lean](https://github.com/Atlas-did/lehmer-phi-lean) | 70 个当前 Lean 源码、验证记录，以及补充的历史研究材料 |
| [open-math-pending-proofs](https://github.com/Atlas-did/open-math-pending-proofs) | 55 条 step 证明、完整验证矩阵及工作区指南 |
| [mo-181683-finite-defect-proof](https://github.com/Atlas-did/mo-181683-finite-defect-proof) | 完整有限节点的单文件证明、证书说明和 accepted 记录 |
| [lean-lehmer-notes](https://github.com/Atlas-did/lean-lehmer-notes) | 早期论文、证明分支及研究记录 |

本轮补充公开 **135 份文件**；[归档索引](https://github.com/Atlas-did/lehmer-phi-lean/tree/bbbb131c3a7ed0634cd194c772334d035502e203/archive)
按 SHA256 映射了 **298 个来源文件**。其余来源已经有相同字节的公开版本，未重复复制。
其中包含最新版研究日志、早期独立发布包、数学见证数据、生成器和 Lean 过程实验。
过程实验未在本轮重新编译，已与当前验证通过的结果分开说明；引用样例保留原有署名。

归档提交：[bbbb131](https://github.com/Atlas-did/lehmer-phi-lean/commit/bbbb131c3a7ed0634cd194c772334d035502e203)，远端 SHA 已核对，工作区干净。
三个旧私有备份的本地 origin/main 历史均为对应公开 main 的祖先；公开版本保留这些已有历史。
未改动其他无关私人仓库的可见性。依赖缓存、凭据、Git 元数据和第三方源库不属于成果归档。

[PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) 已存在、open、未合并；当前没有官方检查结果，平台验收仍待确认。
