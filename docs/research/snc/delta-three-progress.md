---
类型: 附录
课程: 数学前沿
---

# 第06讲 附录：δ=3 的 Lean 进展（部分）

文件：`D:/MathResearch/lean/lehmer/DeltaThree.lean`（Lean 4.36 + Mathlib）
验证：`lake env lean DeltaThree.lean`，exit 0、0 errors。

## 已完成的三条引理

### 1. 桥引理

```lean
theorem delta_three_bridge (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V) :
    ∀ a ∈ univ.filter (G.Adj s), univ.filter (G.Adj a) ⊆
      (univ.filter (G.Adj s)) ∪ (univ.filter (second-neighbour condition))
```

内容：a 是 s 的出邻点，则 a 的每个出邻点要么是 s 的出邻点，要么是 s 的第二邻点。
证明用定向性排除 x=s，再二分。

### 2. 出度上界

```lean
theorem delta_three_bound ... (ha : a ∈ ...) :
    outdeg G a ≤ (univ.filter (G.Adj s)).card - 1 + secondOutdeg G s
```

内容：d⁺(a) ≤ (|A|−1) + |B|。
证明：由桥引理 N⁺(a)⊆A∪B，且 a∉N⁺(a)，故 N⁺(a)⊆(A.erase a)∪B，再卡基数。

### 3. |B|≥3 的情形

```lean
theorem delta_three_high_case (hs : outdeg G s = 3) (hB : 3 ≤ secondOutdeg G s) :
    ∃ v, outdeg G v = 3 ∧ outdeg G v ≤ secondOutdeg G v
```

内容：|B|≥3 时 s 本身就是 Seymour 顶点。

## 已完成补充：|B|=0 与 |B|=1

后续两轮又补了两条：

- delta_three_B_zero：若 secondOutdeg s = 0，由 d⁺(a) ≤ 2 与最小出度 3 矛盾；
- delta_three_B_one：若 secondOutdeg s = 1，则每个 a∈A 的 d⁺=3 且 N⁺(a)=(A\{a})∪B，
  于是 A 中任意两点互相指向，与定向性矛盾。

两条均编译通过（status 0、0 errors）。

## 新增：三元素集合内至多三条弧

```lean
theorem arcs_in_le_three (hOr) (A : Finset V) (hA : A.card = 3) :
    ((A.product A).filter (fun p => G.Adj p.1 p.2)).card ≤ 3
```

证明：把每条弧 (a,b) 映到二元子集 {a,b}，落进 A.powersetCard 2（基数 3）；
同一二元子集的原像至多一条弧（否则 (a,b) 与 (b,a) 同时出现，违反定向性）。
于是弧数 ≤ 二元子集数 = 3。

编译通过（status 0、0 errors）。

## 新增：双重计数恒等式

```lean
theorem sum_outdeg_eq_card_arcs (A T : Finset V)
    (hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ T) :
    A.sum (fun a => (univ.filter (G.Adj a)).card) =
      ((A.product T).filter (fun p => G.Adj p.1 p.2)).card
```

证明：先说明 univ 上的滤波可换成 T 上的滤波（因为出邻点都在 T 内）；
再用 `card_filter` 把两侧都化成 0/1 求和，`sum_product` 把乘积和拆成二重和。

编译通过（status 0、0 errors）。

## 新增：|B|=2 时的求和上界

```lean
theorem delta_three_sum_bound (hOr) (s)
    (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2) :
    (univ.filter (G.Adj s)).sum (fun a => (univ.filter (G.Adj a)).card) ≤ 9
```

证明链条：

1. 双重计数：Σ d⁺(a) = |(A×(A∪B)).filter Adj|
2. A∪B 拆分：弧集 = (A×A 的弧) ∪ (A×B 的弧)，两者不交
3. e(A) ≤ 3（arcs_in_le_three），e(A,B) ≤ |A|·|B| = 6
4. 相加 ≤ 9

编译通过（status 0、0 errors）。

## 早期进度记录（已被后续结果推进）

这份附录前面记录了「只剩 |B|=2」的旧状态。第 19 轮以后，求和上界已与最小出度下界拼成等式；
第 20 轮又把等号条件推进到每个一邻点的出度为 3、以及所有 A→B 弧均成立。详见下面。

## 第 20 轮：|B|=2 的等号条件 Lean 化

新增三条定理，均在 `DeltaThree.lean` 中：

```lean
theorem delta_three_sum_eq_nine ...
    (hmin : ∀ v, 3 ≤ outdeg G v) :
    (univ.filter (fun w => G.Adj s w)).sum
      (fun a => (univ.filter (fun x => G.Adj a x)).card) = 9

theorem delta_three_each_A_outdeg_eq_three ...
    {a : V} (ha : a ∈ univ.filter (fun w => G.Adj s w)) :
    outdeg G a = 3

theorem delta_three_all_A_to_B ...
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) : G.Adj a b
```

逻辑是：上一轮已证总和 ≤ e(A)+e(A,B) ≤ 3+6=9；最小出度 3 且 |A|=3 给总和 ≥9，
故每一处都取等。把三个 A 中顶点的度数下界逐项相加可得每个 d⁺(a)=3。弧数方面，
e(A)+e(A,B)=9 且两项分别至多 3、6，故 e(A,B)=6=|A×B|，于是所有 a∈A、b∈B 都有 a→b。

以上新增代码已用 `lake env lean DeltaThree.lean` 编译；无错误。现有 linter 仍提示文件中早先的未使用 section variables/参数，不影响检查。

### 随后的收尾（同轮完成）

为了得到 d⁺⁺(a)≥d⁺(a)=3，不需要先形式化 A 是三环，也不需要证明更强的 d⁺⁺(a)≥4。
只要选 B 中没有指向 B 内部的顶点 b，就有 N⁺(b)⊆N⁺⁺(a)（每个 a∈A 都适用）。
这是足够收尾、且更短的 Lean 路线。

## 已完成：δ=3 的完整存在性定理

```lean
theorem delta_three_seymour
    (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 3)
    (hmin : ∀ v, 3 ≤ outdeg G v) :
    ∃ v, outdeg G v = 3 ∧ outdeg G v ≤ secondOutdeg G v
```

该定理对任意有限顶点类型、可判定邻接关系成立；不要求图为锦标赛。
`hOr` 的不对称性同时排除了自环和双向弧。

收尾的辅助引理：

- `two_set_has_sink`：两个顶点的定向图必有一点 b 在这两点内出度为 0。
- `delta_three_B_two_each`：|B|=2 时，A 中每个点都满足 d⁺(a)=3≤d⁺⁺(a)。

证明 N⁺(b)⊆N⁺⁺(a)：先有 a→b，故每个 b→x 给出长度为 2 的路。
若 x=a，则出现 a↔b；若 a→x，则桥引理说明 x∈A∪B。
x∈A 时 x→b（因为全部 A→B），与 b→x 矛盾；x∈B 时与 b 在 B 内无出边矛盾。
因此 x 不是 a，且不是 a 的直接出邻点，恰是精确二邻点。

最小出度给 |N⁺(b)|≥3，所以 d⁺⁺(a)≥3=d⁺(a)。|B|=0/1 不可能，|B|≥3 时直接取 s，所有情形闭合。

验证：`lake env lean DeltaThree.lean` exit 0；主定理和所有新增引理的 `#print axioms` 输出保存在仓库
`docs/verification/snc-2026-12-09/`。更强的 d⁺⁺(a)≥4 仍只在手工证明中推导，未当作 Lean 已证结论。



## 同日后续：δ=4 的首个排除引理

`DeltaFour.lean` 的 `delta_four_second_degree_ge_three` 证明：当 `d⁺(s)=δ=4` 时，`d⁺⁺(s)≥3`；
`delta_four_only_obstruction` 把情况精确分成 |B|=3 或 s 自己 Seymour。证明对 |B|≤2 用度数和下界 16 与弧数上界
`6+4|B|≤14` 矛盾。`lake env lean DeltaFour.lean` exit 0，公理审计见 SNC round audit。
尚未完成的是 |B|=3 分支。

### δ=4 后续：四点诱导图的可计算分类

`lean/SmallFour.lean` 用六个无序点对、每对三态（无弧/正向/反向）编码 A 上的全部 3⁶=729 个定向图，并由 `decide` 让 Lean 内核检查：

1. 若每个 A 点在 A 内至少有一个出邻点，则至少两个点满足局部 `d⁺⁺_A ≥ d⁺_A`；若恰好两个，这两个点的 A 内出度都等于 1。
2. 若每行缺失的 A→B 弧数 `m(a)` 总和至多 2，且由全图最小出度得到 `d⁺_A(a) ≥ 1+m(a)`，则存在 `m(a)=0` 且局部满足 Seymour 不等式的 a。

两条声明均编译并通过公理审计，只依赖标准三公理。这是有限局部分类，不是 δ=4 完整证明：需要继续利用 B 的出度≥4，证明该 a 在全图的第二邻域也足够大。
