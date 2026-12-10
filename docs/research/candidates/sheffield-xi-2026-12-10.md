# Sheffield–Xi 三角正则/Cayley 猜想：候选复核（2026-12-10）

## 结论：移出新题候选

这条问题已有公开反例，不是可作为新题提交的开放目标。Haobo Ma 与 Wenlin Zhang 于 2026-11-29 公开了同一结论：正二十面体图实现 `(r,c)=(5,5)`，但任意有限阿贝尔群都不能实现该局部参数。冻结论文 DOI：[10.5281/zenodo.24637600](https://doi.org/10.5281/zenodo.24637600)；[论文仓库](https://github.com/mathesis-papers/sheffield-xi-2025-conjecture-1)。

该结果已有 Lean 反证源码：[`result : ¬ claim`](https://github.com/the-omega-institute/trureturing/blob/a2bcc4dad4c757df3fe82b6f2cf7c7c01cfc2ab4/D5/S3/Combinatorics/Graph/TriangleRegularity/SheffieldXiConjectureOne.lean)，固定提交 `a2bcc4dad4c757df3fe82b6f2cf7c7c01cfc2ab4`。GitHub Actions 的 [CI run 45052403887](https://github.com/the-omega-institute/trureturing/actions/runs/45052403887) 通过，`current` job 执行了 affected Lean/Scribe checks。Mathesis 汇总节点当前仍显示 `preparing` 且没有 receipt；所以这里只能说已有公开源码和 CI 通过，不能说 Mathesis 已验收。

## 我们独立复核了什么

- `work/sheffield-small-r/REPORT.md` 现改为已发表结果的独立复现/来源审计，不主张新颖性。
- `lean/lehmer/SheffieldA4.lean` 证明 12 点有限图的 `(5,5)` 局部性质，并用 `isTriangleRegular_as_stated` 桥接到 REUF2F 语句展开后的 `edgeSet.ncard` 谓词体；不含阿贝尔侧无界排除。
- `work/sheffield-small-r/a4_check.py` 将图表与指定的 `A4` Cayley 构造逐边比较。修复了原检查器对身份元的恒真断言。
- 对阶数 `≤200` 的群枚举得到 0 个 `(5,5)` 实例；这只是辅助复核，不能替代任意阶的证明。全为对合元的结构分支由论文论证排除，并未计入枚举分布。
- 先前草稿的阿贝尔分类有符号错误，已从主报告正文移除；归档副本仅用于追溯，不应作为证明引用。

## 后续处理

不要把本猜想当新题认领、向 REUF2F 或其他平台重复提交同一结论，也不要继续扩充小群随机搜索。若需要对其形式化做独立技术审计，应读取已固定的 Lean 源码和依赖版本，再核对其 `Nat.card`/图定义与 REUF2F 的 `Fintype`/`edgeSet.ncard` 命题是否等价，并检查传递公理和 CI 复现条件。该复核与平台验收是不同事项。

建议回到当前主线 SNC；这一候选筛选的产出是排除重复工作。
