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
平台的重复提交检查仍需单独进行，54 条本地证明不等于 54 个新平台解答。

## 权限

本次使用现有本地 Git 凭据即可推送这两个公开仓库；GitHub MCP 的账号与仓库读取也已验证。
本次没有测试 MCP 的写入权限。若后续使用 MCP 直接修改文件或创建、更新 PR，
授权这两个目标仓库的 Contents 和 Pull requests 读写权限即可。
