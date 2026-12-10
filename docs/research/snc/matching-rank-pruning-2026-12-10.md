# SNC 剪枝引理：最大匹配如何变成秩界（2026-12-10）

本文继续复核 OpenAI 预印本第 3 节的匹配—秩论证，并逐项对照固定 Lean 版本 `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`。它解释既有审计里最容易被一句“泛型秩等于匹配数”掩盖的三个细节：为什么先最小化原冲突边数、为什么共享变量仍可一次选定、以及如何从每条冲突边制造一个独立核向量。

这是已知证明的复习与独立账本，不是新定理。43 个模块的固定版本构建及公理审计见 [`report.json`](../../verification/openai-snc-adc7f124/report.json)。

## 1. 增广匹配的三种边

给定任意有限二元关系 `r` 和两族 `R,C ⊆ X×X`。`(p,j)∈R` 与 `(i,s)∈C` 冲突，当且仅当 `p→i` 且 `s→j`。由一对冲突成员形成两个角：

\[
z=(i,j)\in Z,\qquad h=(p,s)\in H.
\]

`Z` 是能分别被 R、C 覆盖的角；`H` 是至少一对冲突成员所对应的另一个角。

构造二部图，左侧为 `R ⊔ Z_L`，右侧为 `C ⊔ Z_R`，边只有三种：

| 边类 | 条件 | 记号 | 数目 |
|---|---|---|---:|
| 原成员到原成员 | `R` 与 `C` 冲突 | `k` | `k` |
| 原 R 成员到右侧角副本 | R 成员覆盖该 `z` | `α` | `ℓ` |
| 左侧角副本到原 C 成员 | C 成员覆盖该 `z` | `β` | `t` |

没有 `Z_L–Z_R` 边。因此任一匹配 `M` 完整分解为这三类，

\[
|M|=k+\ell+t. \tag{1}
\]

在所有最大匹配中，取原冲突边数 `k` 最小的 `M`。此处的次级极小性不是装饰：它确保 `α`、`β` 各自已是其覆盖图里的最大匹配。

## 2. 为什么次级极小性迫使两个辅助匹配最大

先证 `α`。假设有一个更大的 R 到 `Z_R` 匹配 `B`，大小 `ℓ+1`。有限匹配交换引理可令 `B` 饱和当前 `α` 已使用的每个 R 端点。

令 `T=M\\α`，即 M 中的原冲突边和 `Z_L–C` 边。删去 `T` 中所有 R 端点也被 B 使用的边，记为 `D`，并令 `U=T\\D`。由于 B 饱和 α 原有的 ℓ 个 R 端点，而 M 是匹配，`T` 中的原冲突边端点与 α 的 R 端点互不重合；B 只有一个额外 R 端点。因此

\[
|D|\le 1. \tag{2}
\]

把 D 换成 B，得到 `M′=U∪B`。B 的右端点在 `Z_R`，U 的右端点只在 C；D 移除了所有重复的 R 端点，所以 M′ 仍是匹配。计数为

\[
|M′|+|D|=|M|+1. \tag{3}
\]

M 最大，故 `|M′|≤|M|`，由 (3) 得 `|D|≥1`；结合 (2)，`|D|=1`。D 恰含一条原冲突边，而 B 新增的边都属于辅助类。因此 M′ 仍为最大匹配，却比 M 少一条原冲突边，与 M 在最大匹配中令 k 最小矛盾。故 `α` 最大。

把左右两侧对称交换，同理 `β` 最大。

Lean 对照：`MatchingAugmented.exists_maximum_matching_with_maximum_blocks` 先在有限候选集中取最大匹配，再最小化原边费用；`isMaximumMatching_rightBlock_of_minimum_crossing` / `isMaximumMatching_leftBlock_of_minimum_crossing` 实现上面的交换论证；`AugmentedMatching.exists_augmented_maximum_matching` 将它们用于 R、C、Z 三类节点。

## 3. 两个全局匹配子式与所有局部秩的同时选择

矩阵的行列指标和系数标签如下。对每条关系弧分别设系数 `a_{p i}`、`b_{s j}`，非弧位置设 0：

\[
L_{(i,j),(p,j)}=a_{p i},\quad
N_{(i,s),(i,j)}=b_{s j},\quad
B_{(p,s),(p,j)}=b_{s j},\quad
A_{(i,s),(p,s)}=a_{p i}.
\]

这里 `L: ℝ^R→ℝ^Z`、`N: ℝ^Z→ℝ^C`、`B: ℝ^R→ℝ^H`、`A: ℝ^H→ℝ^C`。每个矩阵的支撑由关系 `r` 限制。

```mermaid
flowchart LR
  R[ℝ^R] -->|L| Z[ℝ^Z]
  Z -->|N| C[ℝ^C]
  R -->|B| H[ℝ^H]
  H -->|A| C
```

两条从 `ℝ^R` 到 `ℝ^C` 的复合满足 `N∘L=A∘B`。原冲突匹配的 k 个端点向量先落入 `ℝ^R` 的 `ker L`；经 B 映射后成为 `ker A` 中 k 个独立向量。

每个局部 `(p,i)` 块 `D_{p,i}` 的行是 C 中第二坐标为 i 的成员，列是 R 中第二坐标为 p 的成员；`D_{p,i}(s,j)=b_{s j}`，仅在 `s→j` 时允许非零。

### 每个需要的行列式为何是非零多项式

对 L 选 α 匹配形成的 `ℓ×ℓ` 子式。L 的支撑按第二坐标 j 分块；每个块内部的标签 `(p,i)` 对允许位置是单射，因此匹配置换产生一个不会被其它置换项抵消的单项式，块行列式非零。全子式是这些块行列式的乘积，故也非零。

N 的转置对 β 匹配完全类似，按第一坐标 i 分块。对每个局部 `D_{p,i}`，取其支撑二部图的最大匹配，匹配置换同样给出非零子式。

### 变量共享为什么没有破坏“一次选择”

相同的 `a_{p i}` 或 `b_{s j}` 会在不同块中重复出现，不能假装每个矩阵格都有自己的独立变量。正确论证是：

1. 把两个全局子式和每个局部最大匹配子式看作同一个有限多项式族；每一个已分别证明非零。
2. 即便这些多项式共享变量，它们的乘积仍非零，因为实系数多项式环是整环。
3. 非零多项式在无限域 ℝ 上存在一个非零取值。对乘积取值非零，就同时让族中每一个子式非零。

因此可一次选定同一组 `a,b`，使 `rank L=ℓ`、`rank N=t`，并使所有局部 `D_{p,i}` 都达到其支撑允许的最大秩。每个局部块的上界由其支撑图的最大匹配给出：任意矩阵秩不超过支撑图最大匹配；下界由选出的最大匹配子式给出。

Lean 对照：`GenericRank.exists_eval_family_ne_zero` 用有限乘积和多项式环无零因子选共同取值；`GenericRankFamily.exists_eval_maximal_support_rank` 同时处理每个局部支撑块；`GenericRankSelection.exists_pruning_rank_coefficients` 再把 α、β 两个全局匹配子式加入同一个有限多项式族。矩阵 `matrixD` 的系数确实来自同一个 `selectedB r v`，没有逐块另选系数。

## 4. 每条原冲突边给一个独立的核向量

设原冲突匹配含 k 条边。L 的 α 子式非零，且 `rank L=ℓ=|α|`。所以 L 的像恰由 α 的枢轴列张成；对每个原匹配 R 端点 `q_e`，可从标准坐标向量 `e_{q_e}` 减去 α 枢轴列的线性组合，构成 `u_e∈ker L`。因为 M 是匹配，`q_e` 不在 α 的枢轴列中；消元系数可选到满足

\[
u_e(q_f)=\mathbf 1_{e=f}. \tag{4}
\]

同理，由 N 的 β 子式，为每个原匹配 C 端点 `r_e` 构造 `v_e∈ker N^T`，且 `v_e(r_f)=1` 当且仅当 `e=f`。

对冲突边 e，设端点为 `q_e=(p,j)`、`r_e=(i,s)`。局部块 `D_{p,i}` 的允许格 `(s,j)` 正是第二条关系弧 `s→j`。把 `u=Σ_f c_f u_f` 限制到该局部块列，把 `v_e` 限制到该局部块行，得到 `x∈ker D_{p,i}`、`y∈ker D_{p,i}^T`。最大支撑秩核引理给

\[
x_j y_s=0.
\]

由归一化 (4) 得 `y_s=v_e(r_e)=1`，于是 `u(q_e)=0`；再用 (4) 得 `c_e=0`。对每个 e 都如此，所以 k 个向量 `B u_e` 线性无关。并且

\[
A(Bu_e)=N(Lu_e)=0,
\]

因为 `AB=NL`。故

\[
\dim\ker A\ge k. \tag{5}
\]

局部最大支撑秩核引理本身很短：若 `D x=0`、`D^T y=0`、允许位置 `(s,j)` 上 `x_jy_s≠0`，则 `D+E_{s,j}` 的像严格包含 `im D`；但它仍支撑在原允许集合中，违背 D 的最大秩。Lean 分别在 `MaxSupportKernel.kernel_support_of_max_rank`、`KernelRestriction.restrictFiber_mem_kernelD`、`KernelConflict.conflict_kernel_product_eq_zero` 和 `KernelIndependence.matrixB_lifts_linearIndependent` 中实现。

## 5. 秩—零度的闭合账本

有限维线性代数给

\[
\begin{aligned}
|H|&=\operatorname{rank}(A)+\dim\ker A\\
&\ge k+\operatorname{rank}(A)\\
&\ge k+\operatorname{rank}(AB)\\
&=k+\operatorname{rank}(NL).
\end{aligned}
\]

`rank(NL)` 是 N 限制在 `im L` 上的像维数。`dim im L=ℓ`，被 N 消去的子空间 `im L∩ker N` 至多 `dim ker N=|Z|−t`，因此

\[
\operatorname{rank}(NL)\ge \ell-(|Z|-t)=\ell+t-|Z|.
\]

代回可得

\[
k+\ell+t\le |Z|+|H|,
\]

即增广最大匹配的大小不超过两个“角”集合总数。Lean 对照：`CompositeRankBound.matrix_rank_add_rank_le_rank_mul_add_card` 证明复合映射秩损失至多中间空间维数；`KernelIndependence.card_add_rank_matrixN_mul_matrixL_le_card_H_of_lifts` 加入 k 维核；`AugmentedRankBound.augmented_matching_card_le_corners` 汇总。

最后，有限二部图的最大匹配—最小顶点覆盖定理给大小同为 `≤|Z|+|H|` 的顶点覆盖。删除覆盖中对应的原 R、C 成员即可剪枝；原本无冲突的成员在增广图里是孤点，会自动保留。若 q 个 Z 点删后未被剩余成员覆盖，则至少 `|Z|−q` 个角副本进入顶点覆盖，所以删除的原成员数 ≤ `|H|+q`，正是剪枝引理费用。

## 6. 从角数界闭合到极值矛盾

前面的剪枝结论还要接上论文第 4 节的极值目标。令 `W=X×X`，

\[
d=|W|-|F_1P|-|F_2Q|,
\]

并在包含对角线、且 `F₁P∩F₂Q=∅` 的相容族对中最大化

\[
\operatorname{obj}(P,Q)=|P|+|Q|+d.
\]

把 P 的列、Q 的行分别代入严格子集增长不等式并求和：

\[
|P|+|F_1^2P|<2|F_1P|,\qquad
|Q|+|F_2^2Q|<2|F_2Q|.
\]

取剪枝输入 `R=W\\F_2²Q`、`C=W\\F_1²P`，于是

\[
|R|+|C|=2|W|-|F_2^2Q|-|F_1^2P|>|P|+|Q|+2d. \tag{6}
\]

每条 R–C 冲突 `(p,j),(i,s)` 有 `p→i`、`s→j`。若其另一角 `(p,s)` 在 `F₁P`，沿 `p→i` 会推出 `(i,s)∈F₁²P`，与 `(i,s)∈C` 矛盾；若 `(p,s)∈F₂Q`，沿 `s→j` 会推出 `(p,j)∈F₂²Q`，与 `(p,j)∈R` 矛盾。因此 `H⊆W\\(F₁P∪F₂Q)`，故 `|H|≤d`。

令 `d′` 是剪枝后未覆盖的 Z 点数。剪枝费用 ≤`|H|+d′≤d+d′`，而输出族仍含对角线，故仍是极值问题中的 admissible pair。于是

\[
\begin{aligned}
|P′|+|Q′|+d′
&\ge |R|+|C|-(d+d′)+d′\\
&>|P|+|Q|+2d-d\\
&=|P|+|Q|+d,
\end{aligned}
\]

与极大性矛盾。这样剪枝引理的“未覆盖角”费用并没有丢掉；它恰好在目标函数里抵消，剩余一个严格增益。

Lean 对照：`ExtremalImages.strict_leftImage_growth` / `strict_rightImage_growth` 求和得到坐标像界；`ExtremalContradiction.complement_gain` 组装 (6)；`ExtremalCounting.objective_lt_of_pruning` 把费用不等式化为目标严格增大；`ExtremalContradiction.no_strictSubsetGrowth_of_pruning` 用极值矛盾收尾。

具体接口是 `PruningDefinitions.PruningResult`；其中 `deletion_bound` 显式保留“旧 H 角数 + 新未覆盖 Z 数”这两项费用。

## 可手算检查

这条链最关键的两个计数是：

- **匹配交换**：`|M′|+|D|=|M|+1`，最大性迫使 `|D|≥1`；只有一个新增左端点迫使 `|D|≤1`；因此删去的恰是一条原冲突边，违反最小 k。
- **秩闭合**：`|H|≥k+rank(NL)≥k+ℓ+t−|Z|`；移项就是 `|M|=k+ℓ+t≤|Z|+|H|`。

最常见的误读是把“对每个局部矩阵分别存在一组选值”当成足够。证明真正需要一个共同选值；共同多项式乘积非零才填上这个逻辑缺口。

---

逐条声明对照见 [`lean-crosscheck-2026-12-10.md`](lean-crosscheck-2026-12-10.md)。
