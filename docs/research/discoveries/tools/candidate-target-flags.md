# 13 条候选的 Lean 目标抽查（2026-12-10）

由 `target_flags.py --csv ... --md` 生成。`short` 标签是启发式，需人工复核。

| id | flags | target |
| --- | --- | --- |
| mse-1688329 | - | theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]     (G : Si |
| wp-erdos-gyarfas-conjecture-on-cycles-with-power-of-two-lengths-in-cubic-graphs | - | theorem main :     ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G. |
| mse-4941096 | - | theorem main : ¬ ∃ out : ℤ → Finset ℤ, exampleGraph out |
| oeis-a354568 | - | theorem main : ∀ n k : ℕ, 1 ≤ k → 2 * k < n → (n, k) ≠ (5, 2) → (kneser n k).IsH |
| mse-4781908 | - | theorem main : ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V) (k : ℕ),     (∃  |
| Erdos723.erdos_723.variants.leq_11 | - | theorem erdos_723.variants.leq_11 {P L : Type} [Membership P L] [Fintype P] [Fin |
| Erdos23.erdos_23.variants.n5 | - | theorem erdos_23.variants.n5 :     ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3  |
| Erdos827.erdos_827.variants.n_five_le | - | theorem erdos_827.variants.n_five_le : n 5 ≤ 37 |
| Erdos366.erdos_366.variants.weaker | - | theorem erdos_366.variants.weaker :     ∃ n > 0, (3).Full n ∧ (3).Full (n + 1) |
| Erdos1182.erdos_1182.variants.small_values | - | theorem erdos_1182.variants.small_values :     (F 2 = 1 ∧ F 3 = 2 ∧ F 4 = 5 ∧ F  |
| Green14.W_3_15 | short | theorem W_3_15 : W 3 15 = 218 |
| Green14.W_3_21_eq | short | theorem W_3_21_eq : W 3 21 = 416 |
| Green14.W_3_31_lower | short |  |
