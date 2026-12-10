# OpenAI SNC 证明：极小反例删弧步逐项拆解（2026-12-10）

本页把第 2 节的删弧归约写成可独立复习的集合论与度数账本，并与固定版本的 Lean 声明对照。对象是已知预印本的证明复核；不是新定理或平台提交。Lean 源码在 [`Deletion.lean`](openai-lean/OAI/Combinatorics/SecondNeighborhood/Deletion.lean)、[`SubsetAugmentation.lean`](openai-lean/OAI/Combinatorics/SecondNeighborhood/SubsetAugmentation.lean)、[`SubsetDeficit.lean`](openai-lean/OAI/Combinatorics/SecondNeighborhood/SubsetDeficit.lean)、[`MinimalCounterexample.lean`](openai-lean/OAI/Combinatorics/SecondNeighborhood/MinimalCounterexample.lean) 与 [`TransitiveBlowup.lean`](openai-lean/OAI/Combinatorics/SecondNeighborhood/TransitiveBlowup.lean)。固定版本的构建范围与公理报告见 [audit report](../../verification/openai-snc-adc7f124/report.json)。

## 归约目标与记号

对顶点集上的二元关系 `r`，写

\[
F(A)=\{y:\exists x\in A,\ r(x,y)\},\qquad F^2(A)=F(F(A)).
\]

假设有一个反例（每个点均满足 `|N⁺⁺(v)|<|N⁺(v)|`），先取顶点数最少、再取弧数最少的反例 `D`。极小阶推出每个非空真子集都有出弧到补集；否则该子集诱导子图仍是反例，矛盾。这个“每个割都有出弧”的性质等价于强连通，并推出每个顶点入度为正。

固定任意非空真子集 `S`，定义

\[
I=F(S)\cap S,\qquad E=F(S)\setminus S.
\]

割性质给出 `E≠∅`，且 `F(S)=I\uplus E`。要证的子集亏空是

\[
|F^2(S)\setminus F(S)|<|F(S)\setminus S|=|E|. \tag{1}
\]

## 对每个未加入点集找一批 `Q`

任取 `T⊊E`，从 `D` 删去所有尾点在 `S`、头点在 `E\T` 的弧，所得关系记作 `r_T`：

\[
r_T(x,y)\iff r(x,y)\land\neg(x\in S\land y\in E\setminus T).
\]

至少一条弧被删，因为 `E\T` 非空，且其中每个点都属于 `F(S)`。依弧极小性，`D_T` 不是反例，故存在 `v` 使

\[
d^+_{D_T}(v)\le d^{++}_{D_T}(v). \tag{2}
\]

这样的 `v` 必须属于 `S`：若 `v∉S`，其出邻域没有改变，删弧只会缩小二邻域；原图中严格小于出度的关系就会在 `D_T` 中继续成立，与 (2) 矛盾。

令

\[
Q=N_D^+(v)\cap(E\setminus T).
\]

`Q` 非空。若 `Q=∅`，`v` 的出邻域不变，而 `D_T` 的二邻域包含于 `D` 的二邻域；于是 `D_T` 中的 (2) 会推出 `D` 中 `v` 不是坏点，也与反例性矛盾。显然 `Q⊆E\T`，所以 `Q` 与 `T` 不交。

定义势函数

\[
g(T)=|F(T)\setminus(I\cup T)|. \tag{3}
\]

关键任务是从这个局部删弧见证推出

\[
g(T\cup Q)-g(T)<|Q|. \tag{4}
\]

## 势函数差额与度数差额

把势函数变化拆成两个有限集。记

\[
B=Q\cap F(T),\qquad
C=F(Q)\setminus(I\cup T\cup Q\cup F(T)).
\]

由于 `Q∩(I∪T)=∅` 且 `F(T∪Q)=F(T)∪F(Q)`，按新增元素与从差集扣除的元素分割，得到精确等式

\[
g(T\cup Q)+|B|=g(T)+|C|,
\quad\text{即}\quad g(T\cup Q)-g(T)=|C|-|B|. \tag{5}
\]

`C` 中每个点均是 `D` 中 `v` 的二邻点：先由 `v→q`（`q∈Q`），再由 `q→x`；排除 `I∪T∪Q∪F(T)` 保证它不是 `v` 本人、不是 `v` 的一步出邻点，也不可能在 `D_T` 中经另一条保留路径计入对应的损失集合。因而 `C` 是从 `D` 到 `D_T` 的二邻域损失的一部分；`C` 与 `D_T` 中的二邻域不交。集合核算还给出：若有 `D_T` 中新增而原图没有的二邻点，它只能落在 `B`，所以

\[
d^{++}_{D_T}(v)+|C|\le d^{++}_{D}(v)+|B|. \tag{6}
\]

注意：虽然 `r_T⊆r`，精确第二邻域并不随删弧单调缩小。原本的一步邻点可能因直达弧被删而变为精确二邻点；这些新增点恰是这里必须用 `B` 控制的对象。只有在 `v` 的一步出邻域不变时，删弧后的精确第二邻域才包含于原来的精确第二邻域。

另一方面，删去的出邻点恰是 `Q`，所以

\[
d^+_{D_T}(v)=d^+_D(v)-|Q|. \tag{7}
\]

合并 (2)、(6)、(7)：

\[
|C|-|B|\le d^{++}_D(v)-d^+_D(v)+|Q|<|Q|,
\]

最后一个严格不等号用原图反例条件 `d^{++}_D(v)<d^+_D(v)`。再用 (5) 即得 (4)。

## 从局部步到整块亏空

每个严格子集 `T⊊E` 都有非空 `Q⊆E\T` 使 (4) 成立。不要把这句话误读成预先给定的一条固定路径；选择的 `Q` 可以依赖当前 `T`。Lean 证明 `strict_deficit_of_augmentation` 用有限幂集上的最大性把它整理成全局结论：在所有满足 `T=∅` 或 `g(T)<|T|` 的 `T⊆E` 中选基数最大的一个。若它不是 `E`，加上步骤给出的非空 `Q`；由于 `T∩Q=∅`，有

\[
g(T\cup Q)<g(T)+|Q|\le |T|+|Q|=|T\cup Q|,
\]

这产生一个更大的可行集，矛盾。因此最大者是 `E`，且 `E≠∅` 排除空集分支，得到 `g(E)<|E|`。

最后，`I∪E=F(S)`。若 `x∈F(F(S))\setminus F(S)`，取 `u∈F(S)` 且 `u→x`；若 `u∈S`，则 `x∈F(S)`，矛盾，所以 `u∈E`。反向包含由 `E⊆F(S)` 直接成立。因此

\[
g(E)=|F(E)\setminus F(S)|=|F^2(S)\setminus F(S)|,
\]

而 `|E|=|F(S)\setminus S|`，即得 (1)。

## Lean 对照表

| 数学步骤 | 固定版本 Lean 声明 / 局部事实 |
|---|---|
| 先最小化顶点数、再最小化弧数 | `exists_minimal_counterexample`；诱导闭子图反例推出 `NonemptyBoundary`，进而 `PositiveIndegree` |
| 删除 `S→E\T` 并取到 `v∈S` | `deficitPotential_step` 中构造 `s`、`hnotCounter`、`hgood`、`hlost`、`hcut` |
| 第一出度恰损失 `Q` | `hfirstEq` 与 `hfirstCard` |
| 新增的二步像落入势函数的 `C`；损失由 `C` 计量 | `hpathCover`、`hgain`、`hloss`、`hlossDisjoint`、`hsecondCard` |
| 势函数差为 `C−B` | `image_sdiff_union_card_balance` 与 `hbalance` |
| 局部严格步推出 `g(E)<|E|` | `strict_deficit_of_augmentation` |
| 端点势与 `F²(S)\F(S)` 相同 | `deficitPotential_terminal`；组装为 `subsetDeficit_of_minimal` |
| 再用传递锦标赛 blow-up 得到严格子集增长 | `counterexample_reduction`、`blowup_strictSubsetGrowth` |

## blow-up：用三个集合界代替省略的块求和

设原图顶点数 `n`，取整数 `m>n`，将每个顶点替换为 `m` 点传递锦标赛。块间弧全部照原图复制；块内按编号严格递增连弧。记新图像算子为 `F_G`。对任意非空真子集 `U`，令

\[
S=\pi_1(U),\qquad X=F_G(U),\qquad Y=F_G(X).
\]

若 `S=V(D)`，每块中有一个 `U` 的顶点；原图每个顶点正入度，所以每个块从某个被 `U` 命中的前驱块获得全部出像，故 `X=V(G)`。于是 `|U|<|V(G)|` 与 `|Y|≤|V(G)|` 立刻推出 `|U|+|Y|<2|X|`。

若 `S` 是非空真子集，置 `a=|F(S)\S|`、`b=|F²(S)\F(S)|`。已有子集亏空给出整数关系 `b+1≤a`。三个界分别是

\[
|X\setminus U|\ge ma,\qquad |Y\setminus X|\le mb,\qquad |U\setminus X|\le n. \tag{8}
\]

第一项：`F(S)\S` 中每个块都被 `X` 填满，而该块不含 `U` 的点，恰贡献 `m` 个点。

第二项：若 `z∈Y\X`，两步路径不能只有一次块间移动。若先跨块再在块内移动，或先块内再跨块，其所在块都属于 `F(S)`，从而 `z∈X`，矛盾；若两步都在同一块内，则传递性也给出从原起点直接到 `z` 的弧，仍矛盾。所以两步都跨块，且 `z` 所在原顶点属于 `F²(S)\F(S)`。总点数至多 `mb`。

第三项：每块中至多一个 `U` 的点不属于 `X`。若同块中有两个这样的点，编号较小者直接指向较大者，后者便属于 `X`，矛盾。这也是 Lean 证明中 `Prod.fst` 在 `U\X` 上单射的原因。

由 (8) 得

\[
|U\setminus X|+|Y\setminus X|\le n+mb<m+mb\le ma\le|X\setminus U|.
\]

再利用 `|U|−|X|=|U\X|−|X\U|` 和 `|Y|−|X|≤|Y\X|`，推出

\[
|U|+|Y|-2|X|<0,
\]

正是严格子集增长 `|U|+|F_G²(U)|<2|F_G(U)|`。这解释了为何必须取 `m>n`、以及非空真支撑与全支撑必须分开处理。对应 Lean 声明依次为 `blowup_boundary_product_subset`、`blowup_second_sdiff_subset`、`blowup_fst_injOn_sdiff` / `blowup_source_sdiff_card_le`、`card_add_card_lt_twice_of_sdiff`，最终由 `blowup_strictSubsetGrowth` 收束。

## 剪枝与极值如何接住归约结论

为便于回看全证明，这里把第 3–4 节的接口也列清；详细的匹配–矩阵秩论证仍见主讲义第 18–21 节。
本轮把该论证继续拆成可逐项复核的交换、系数选择、核提升和秩—零度账本，见[续篇](matching-rank-pruning-2026-12-10.md)。

设 `W=V(G)×V(G)`，`F₁`、`F₂` 分别沿弧移动第一、第二坐标。选相容的两个族 `P,Q⊆W`，都包含对角线 `Δ`，并使

\[
M+d=|P|+|Q|+|W\setminus(F_1P\cup F_2Q)|
\]

最大。`Δ` 与自身相容，因为冲突要求一对反向弧；所以候选非空。每列 `P_j` 与每行 `Q_i` 都含相应的对角点，因此非空。它们也不能是全体顶点：例如若 `P_j=V`，由正入度找 `p→w→j`，则 `(p,j)∈P` 与 `(w,w)∈Q` 冲突。对 `Q_i` 对称。

于是每列、每行都适用上一节得到的严格子集增长不等式，逐列、逐行求和得

\[
|P|+|F_1^2P|<2|F_1P|,\qquad
|Q|+|F_2^2Q|<2|F_2Q|.
\]

置 `R=W\F₂²Q`、`C=W\F₁²P`。由相容性 `F₁P∩F₂Q=∅`，可换算为

\[
|R|+|C|>M+2d. \tag{9}
\]

候选 `R,C` 可能冲突，但对角线成员仍在候选中且与对侧候选无冲突；剪枝引理保留这些成员，故输出族 `P′,Q′` 仍可参与同一极值问题。

若 `(p,j)∈R` 和 `(i,s)∈C` 冲突，则有 `p→i`、`s→j`，其另一个角为 `h=(p,s)`。这个 `h` 不在旧覆盖中：若 `h∈F₁P`，再沿 `p→i` 便有 `(i,s)∈F₁²P`，与 `C` 的定义矛盾；若 `h∈F₂Q`，再沿 `s→j` 便有 `(p,j)∈F₂²Q`，与 `R` 的定义矛盾。因此 `H⊆W\(F₁P∪F₂Q)`，即 `|H|≤d`。

剪枝定理的完整费用是

\[
|R\setminus P'|+|C\setminus Q'|
\le |H|+|Z\setminus(F_1P'\cup F_2Q')|\le d+d',
\]

其中 `d′=|W\(F₁P′∪F₂Q′)|`。结合 (9) 得 `|P′|+|Q′|+d′>M+d`，矛盾。不能省掉费用中的第二项，也不能把它误认为旧未覆盖数 `d`。

### 剪枝引理的机器接口

匹配—秩这一步可以进一步拆成一个短的线性代数链。令 `k` 是增广最大匹配中原始 `R–C` 冲突边的条数；`ℓ,t` 分别是两个辅助块 `Z–R`、`Z–C` 的最大匹配大小。增广图中没有 `Z–Z` 边，因此 `|M|=k+ℓ+t`。

1. **分别取到 `ℓ,t` 的矩阵秩。** `L` 的支撑关系是左覆盖，`Nᵀ` 的支撑关系是右覆盖。最大匹配给出相应的非零子式。论文使用由弧决定的系数变量；按不变坐标分块后，每个匹配块的行列式是非零多项式，块间即使复用变量，非零多项式的乘积仍非零。再对所有这些有限多个行列式和局部最大秩条件一起选取实数系数，得到 `rank(L)=ℓ`、`rank(N)=t`，同时每个局部矩阵 `D_{p,i}` 在其支撑上达到最大秩。
2. **每条原冲突边造一个独立的核向量。** 对匹配边 `e`，由 `L` 的可逆匹配子式把坐标向量延拓为 `u_e∈ker L`，并令其在匹配左端点上的坐标为 Kronecker delta；对 `Nᵀ` 对称造 `v_e∈ker Nᵀ`，并归一化匹配右端点坐标为 1。
3. **冲突迫使这些向量的配对乘积为零。** 若原边对应 `p→i` 与 `s→j`，则 `D_{p,i}` 的允许支撑含 `(s,j)`。最大支撑秩核引理断言：`x∈ker D` 且 `y∈ker Dᵀ` 时 `x_j y_s=0`。否则把允许位置 `(s,j)` 的矩阵单位加到 `D` 上会严格增大像空间，违背局部最大秩。这个事实保证 `B u_e` 在匹配坐标处被 `v_f` 的归一化读出；线性组合若为零，逐个代入 `f` 坐标就强迫每个系数为零。因此得到 `k` 个线性无关的 `ker A` 向量，`dim ker A≥k`。
4. **秩—零度闭合。** 坐标复合恒等式 `N L=A B` 给出 `rank(A)≥rank(AB)=rank(NL)`；限制 `N` 到 `im L` 并用零化度，得到 `rank(NL)≥rank(L)+rank(N)-|Z|=ℓ+t-|Z|`。于是

   \[
   |H|=\operatorname{rank}(A)+\dim\ker A
   \ge (\ell+t-|Z|)+k,
   \]

   即 `k+ℓ+t≤|H|+|Z|`。

源码把这条证明拆在 `MaxSupportKernel.lean`（单个局部矩阵的补秩矛盾）、`KernelRestriction.lean` / `KernelConflict.lean`（限制到冲突纤维并推出核乘积为零）、`KernelBasisLifts.lean` / `KernelIndependence.lean`（归一化核向量和独立性）、`CompositeRankBound.lean`（`NL=AB` 与秩—零度）以及 `RankBoundFromMinors.lean`（汇总到 `|Z|+|H|`）。这也说明所谓“匹配等于一般秩”在此不是一个不加条件的口号：需要分别处理两个覆盖支撑的匹配子式，再用局部最大秩条件完成冲突部分。

| 人工证明中的对象 | 固定版本 Lean 模块/声明 |
|---|---|
| 冲突、覆盖、`Z`、另一个角 `H`、删除费用 | `PruningDefinitions.lean`：`PruningResult`、`PruningStatement` |
| 增广二部图 `R⊔Z` 对 `C⊔Z` | `AugmentedGraph.lean`：`AugmentedEdge`，`Z` 副本间无边 |
| 同时控制两类辅助匹配 | `AugmentedMatching.lean`：`exists_augmented_maximum_matching` |
| 匹配规模不超过 `|Z|+|H|` | `AugmentedRankBound.lean`：`augmented_matching_card_le_corners`；其依赖经过泛型子式、复合映射秩界和最大秩核引理 |
| 小顶点覆盖转换为保留族 | `CoverPruning.lean`：`exists_pruning_of_augmented_matching_bound`，保留原本无冲突成员 |
| 对任意二元关系成立的剪枝定理 | `Pruning.lean`：`pruning`，此处不假设图定向或无环 |
| 极值族、补集增益、矛盾 | `ExtremalCounting.lean`：`exists_maximizing_pair`、`objective_lt_of_pruning`；`ExtremalContradiction.lean`：`complement_gain`、`no_strictSubsetGrowth_of_pruning` |
| 三部分组合成根定理 | `Main.lean`：`exists_goodVertex`，显式假设有限非空顶点集与定向关系 |

## 范围说明

上述删弧与 blow-up 完成反例到严格子集增长的归约；这个接口再交给论文第 3–4 节的一般二元关系剪枝与极值矛盾，而不是单靠归约就证完 SNC。固定 Lean 工程独立构建通过；本页是便于人工检查的解释，不能替代官方原文或同行审阅。
