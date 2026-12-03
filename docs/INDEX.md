# MathResearch 文档中心

最后更新：2026-12-03。本目录（D:\MathResearch）是整个数学研究工作区，不是 git 仓库；
文档统一放在 `docs\` 下，本文件是入口。

## 工作区在哪里

| 路径 | 角色 |
| --- | --- |
| D:\MathResearch | 主研究目录（本目录），所有成果与文档的总入口 |
| lean\lehmer | Lean 4.36 + Mathlib 主项目（Lehmer/KPhi/A037225/Omega7/Omega8/A158110） |
| lean\platform-check\formal-conjectures-9097e2f... | Lean 4.33.1 检查环境，锁定 formal-conjectures 9097e2f |
| lean\formal-conjectures\formal-conjectures-main | 平台定义库（statement 来源），Lean 4.33.1 |
| repos\oma-pending-proofs | 公开仓库：53 条平台 step 证明 + docs |
| repos\platform-pending-2026-12-03 | 同 53 条的暂存副本（无 git） |
| repos\mo-181683-proof | 25 分大步骤 mo-181683.R2.H1 的证明与验证材料 |
| repos\lehmer-lean | Lehmer 成果公开副本（68 个 Lean 源文件） |
| repos\lean-lehmer-notes | 论文/笔记仓库，PR #3、#4 仍 open |
| repos\platform-repo\open-math-agents-main | 平台快照：18,668 reductions / 31,150 statements（扫描与 lint 工作目录） |
| C:\Users\finef\.dsh\im | 会话临时目录（scratch），不作为成果存放地 |

## 现在有什么

| 类别 | 内容 | 位置 | 状态 |
| --- | --- | --- | --- |
| 平台 step 证明 | 53 条 / 1252 分 | repos\oma-pending-proofs、repos\platform-pending-2026-12-03 | 全部 lint ok + Lean 4.33.1 编译 + axioms 审计；等平台提交界面恢复后统一提交 |
| 单个大步骤 | mo-181683.R2.H1（25 分） | repos\mo-181683-proof | 官方 tools/check.sh accepted |
| Lehmer 线 | ω≤5 汇总、ω≥7、ω≥8、A037225 约束、A158110 a13（661 位） | lean\lehmer、repos\lehmer-lean | 已编译审计；PR #3/#4 待合并 |
| 发布包 | lehmer-small-omega | publish\lehmer-small-omega | 已整理 |
| 平台定义快照 | 18,668 reductions / 31,150 statements | repos\platform-repo\open-math-agents-main | 只读参考 |

## 阅读顺序

1. `docs\STATUS.md` — 现状、验证矩阵、审计答复、提交计划
2. `docs\PROOF-INDEX.md` — 53 条证明的 sha256 与 lint 状态
3. `docs\LEAN-PROJECTS.md` — 三个 Lean 工程怎么编译、关键文件
4. `docs\REPOS.md` — 每个 git 仓库的角色、远端、分支、PR 状态
5. `docs\NOTES-GUIDE.md` — notes\、results\、publish\ 里都是什么
6. `docs\ENVIRONMENT.md` — 工具链、代理、踩坑记录
7. `docs\HISTORY.md` — 时间线

## 验证标准

任何一条平台证明必须同时满足：

1. `python -I tools/lint.py proofs/<id>.lean data/catalog.json` 返回 `"ok": true`；
2. `lake env lean <file>.lean` 零 error（Lean 4.33.1，锁定 commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53）；
3. `#print axioms OMA.solution` 只出现 `propext`、`Classical.choice`、`Quot.sound`。

## 目录速查

```
D:\MathResearch\
  README.md        总览（与本文件互补）
  docs\            文档中心（本目录）
  lean\            Lean 工程
  repos\           平台与成果仓库
  notes\           研究笔记、平台快照、脚本、数据
  results\         定理文件副本、验证日志、判据 JSON
  publish\         对外发布包
  .downloads\      Lean 工具链压缩包（约 3.9GB，可删）
  .git-home\       带代理的 git 配置
```
