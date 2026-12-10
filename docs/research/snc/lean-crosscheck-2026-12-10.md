# SNC 剪枝引理：讲义—Lean 逐条对照（2026-12-10）

对象：`matching-rank-pruning-2026-12-10.md` 中引用的 Lean 声明。
固定版本：`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`。
方法：在 `repos/openai-snc-adc7f124/lean` 中定位声明并读取签名；本轮**未重新编译**，构建与公理收据沿用 `docs/verification/openai-snc-adc7f124/report.json`。

## 对照表

| 讲义位置 | 讲义主张 | Lean 声明 | 签名要点 | 结果 |
| --- | --- | --- | --- | --- |
| §2 | 最大匹配中最小化原冲突边，迫使 α 最大 | `MatchingAugmented.isMaximumMatching_rightBlock_of_minimum_crossing` | 取 `hmin`（所有最大匹配中原边数 ≥ 当前）推出右块匹配最大 | 一致 |
| §2 | 对称地 β 最大 | `isMaximumMatching_leftBlock_of_minimum_crossing` | 左块版本 | 一致 |
| §2 | 存在同时满足两者的最大匹配 | `exists_maximum_matching_with_maximum_blocks` | 返回 `M`，两个过滤子集都是最大匹配 | 一致 |
| §2 | 用于增广图的三类节点 | `AugmentedMatching.exists_augmented_maximum_matching` | 对 `r,R,C` 给出增广最大匹配 | 一致 |
| §3 | 有限非零多项式族可一次取到共同非零值 | `GenericRank.exists_eval_family_ne_zero` | `∀i, p i ≠ 0 → ∃a, ∀i, eval a (p i) ≠ 0` | 一致 |
| §3 | 每个局部支撑块同时达到最大秩 | `GenericRankFamily.exists_eval_maximal_support_rank` | 标签单射 + 额外非零多项式，一次取值 | 一致 |
| §3 | α、β 子式与局部块放进同一族 | `GenericRankSelection.exists_pruning_rank_coefficients` | 返回 `v`：支撑、`LocalMaximalRanks`、两个子式 det≠0、`rank L=α.card`、`rank Nᵀ=β.card` | 一致 |
| §4 | 最大支撑秩核引理 | `MaxSupportKernel.kernel_support_of_max_rank` | `D x=0`、`Dᵀ y=0`、`(s,j)∈T` ⇒ `x_j y_s=0` | 一致 |
| §4 | 核向量限制到局部块 | `KernelRestriction.restrictFiber_mem_kernelD` | 限制后仍在 `ker D` | 一致 |
| §4 | 冲突边给出乘积为零 | `KernelConflict.conflict_kernel_product_eq_zero` | 冲突 `(left,right)` 下 `u·v` 的坐标乘积为零 | 一致 |
| §4 | k 个 `B u_e` 线性无关 | `KernelIndependence.matrixB_lifts_linearIndependent` | 归一化坐标后提升线性无关 | 一致 |
| §5 | 复合秩损失 ≤ 中间维数 | `CompositeRankBound.matrix_rank_add_rank_le_rank_mul_add_card` | `rank L + rank N ≤ rank (N*L) + card J` | 一致 |
| §5 | `k + rank(NL) ≤ |H|` | `KernelIndependence.card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts` | `E.card + rank(N*L) ≤ |H|` | 一致 |
| §5 | 增广匹配 ≤ 两角之和 | `AugmentedRankBound.augmented_matching_card_le_corners` | `M.card ≤ |Z| + |H|` | 一致 |

## 结论

- 讲义引用的 14 个声明**全部存在**，签名与讲义主张一致。
- 未发现“讲义说了但 Lean 没证”或“Lean 证了但讲义写反”的条目。
- 本轮是**声明级对照**，不是重新编译；证明项的最终可信度仍由固定版本构建与公理审计承担。

## 复现

```
grep -R "exists_pruning_rank_coefficients" repos/openai-snc-adc7f124/lean
```

按行号读取对应文件即可复核签名。


## §6 极值矛盾对照（补充）

| 讲义主张 | Lean 声明 | 签名要点 | 结果 |
| --- | --- | --- | --- |
| 坐标像增长 `|P|+|F₁²P| < 2|F₁P|` | `ExtremalImages.strict_leftImage_growth` | `P.card + (leftImage (leftImage P)).card < 2*(leftImage P).card` | 一致 |
| 行版本 | `ExtremalImages.strict_rightImage_growth` | 对称 | 一致 |
| 组装 (6) | `ExtremalContradiction.complement_gain` | `P.card+Q.card+2*uncovered < |leftCandidate Q|+|rightCandidate P|` | 一致 |
| 费用化为目标严格增大 | `ExtremalCounting.objective_lt_of_pruning` | 用 `deletion_bound` 与增益推出 `objective P Q < objective P' Q'` | 一致 |
| 极值矛盾收尾 | `ExtremalContradiction.no_strictSubsetGrowth_of_pruning` | 与 `exists_maximizing_pair` 的最大性矛盾 | 一致 |
| 费用结构 | `PruningDefinitions.PruningResult` | `deletion_bound : (R\R').card+(C\C').card ≤ |H| + uncoveredZ` | 一致（旧 H + 新未覆盖 Z） |

补充说明：讲义写 `|H| ≤ d`，Lean 中对应 `H_candidates_card_le_uncovered`（在 `no_strictSubsetGrowth_of_pruning` 内部使用），签名一致。
