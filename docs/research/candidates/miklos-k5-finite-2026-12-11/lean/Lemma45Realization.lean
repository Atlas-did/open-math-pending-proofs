import Mathlib
import MiklosK5.CaterpillarSubdivision
import MiklosK5.Lemma43ReindexedDeletion

/-!
Bridge interface between the degree-matrix deletion and caterpillar
realisations. The two realisations are data, not constructed here: this file
records exactly what a completed Lemma 4.5 wrapper must supply.
-/

namespace MiklosK5

/-- A family of edge-disjoint caterpillar-tree realisations of a k by n matrix. -/
structure CaterpillarRealization {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  G : Fin k → SimpleGraph (Fin n)
  degree_eq : ∀ i j, Nat.card ((G i).neighborSet j) = D i j
  tree : ∀ i, (G i).IsTree
  caterpillar : ∀ i, IsCaterpillar (G i)
  edge_disjoint : ∀ i j, i ≠ j → ∀ u v, ¬ ((G i).Adj u v ∧ (G j).Adj u v)

/-- The inductive input for Lemma 4.5: deletion data and a caterpillar
realisation of the reduced matrix. The larger realisation must be constructed
by the eventual lift theorem. -/
structure Lemma45Input {k n : ℕ} (D : Fin k → Fin (n + 1) → ℕ) where
  deletion : LeafColumnDeletion D
  reduced : CaterpillarRealization deletion.reindexed

theorem Lemma45Input.matrix_noCommonLeaves {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) : NoCommonLeaves D :=
  X.deletion.hno

theorem Lemma45Input.reduced_noCommonLeaves {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) :
    NoCommonLeaves X.deletion.reindexed :=
  X.deletion.noCommonLeaves_reindexed

theorem Lemma45Input.reduced_rows_sum_to_treeDegrees {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D) (i : Fin k)
    (hrow : rowSum D i = 2 * (n + 1) - 2) :
    rowSum X.deletion.reindexed i = 2 * n - 2 :=
  X.deletion.rowSum_reindexed_treeDegree i hrow

theorem Lemma45Input.reduced_entries_positive {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Input D)
    (hpositive : ∀ i j, 0 < D i j) (i : Fin k) (r : Fin n) :
    0 < X.deletion.reindexed i r :=
  X.deletion.positive_reindexed hpositive i r

theorem attachLeafGraph_neighborSet_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    (attachLeafGraph G x).neighborSet none = {some x} := by
  ext y
  constructor
  · intro hy
    rw [attachLeafGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj] at hy
    rcases hy with hmap | hedge
    · rw [SimpleGraph.map_adj] at hmap
      rcases hmap with ⟨u', v', _, hu, _⟩
      have hu' : some u' = none := hu
      exact absurd hu' (Option.some_ne_none u')
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge with ⟨h | h, _⟩
      · simpa using h
      · simp at h
  · intro hy
    subst y
    rw [attachLeafGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj]
    right
    simp [SimpleGraph.edge_adj]

theorem attachLeafGraph_degree_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    Nat.card ((attachLeafGraph G x).neighborSet none) = 1 := by
  rw [attachLeafGraph_neighborSet_none]
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨some x, by simp⟩, ?_⟩
  intro y
  apply Subtype.ext
  exact Set.mem_singleton_iff.mp y.2

theorem attachLeafGraph_neighborSet_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x v : V) :
    (attachLeafGraph G x).neighborSet (some v) =
      some '' (G.neighborSet v) ∪ (if v = x then {none} else ∅) := by
  ext y
  constructor
  · intro hy
    rw [attachLeafGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj] at hy
    rcases hy with hmap | hedge
    · rw [SimpleGraph.map_adj] at hmap
      rcases hmap with ⟨a, b, hab, ha, hb⟩
      have hav : a = v := Option.some.inj ha
      subst a
      left
      refine ⟨b, ?_, hb⟩
      simpa [SimpleGraph.mem_neighborSet] using hab
    · rw [SimpleGraph.edge_adj] at hedge
      rcases hedge with ⟨hends, hne⟩
      rcases hends with hbad | hgood
      · rcases hbad with ⟨hbad, _⟩
        exact absurd hbad (Option.some_ne_none v)
      right
      rcases hgood with ⟨hveq, hyeq⟩
      have hvx : v = x := Option.some.inj hveq
      subst x
      subst y
      simp
  · intro hy
    rcases hy with hy | hy
    · rcases hy with ⟨b, hb, rfl⟩
      rw [attachLeafGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj]
      left
      rw [SimpleGraph.map_adj]
      exact ⟨v, b, hb, rfl, rfl⟩
    · by_cases hv : v = x
      · simp [hv] at hy
        subst y
        rw [attachLeafGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj]
        right
        simp [SimpleGraph.edge_adj, hv]
      · simp [hv] at hy

#print axioms attachLeafGraph_neighborSet_none
#print axioms attachLeafGraph_degree_none
#print axioms attachLeafGraph_neighborSet_some

theorem attachLeafGraph_ncard_neighborSet_some {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (x v : V) :
    ((attachLeafGraph G x).neighborSet (some v)).ncard =
      (G.neighborSet v).ncard + (if v = x then 1 else 0) := by
  rw [attachLeafGraph_neighborSet_some]
  have himg : (some '' G.neighborSet v).ncard = (G.neighborSet v).ncard :=
    Set.ncard_image_of_injective _ (fun a b h => Option.some.inj h)
  have himgx : (some '' G.neighborSet x).ncard = (G.neighborSet x).ncard :=
    Set.ncard_image_of_injective _ (fun a b h => Option.some.inj h)
  by_cases hv : v = x
  · simp only [hv, ite_true]
    have hdisj : (some '' G.neighborSet x) ∩ ({none} : Set (Option V)) = ∅ := by
      ext y
      simp
    have h := Set.ncard_union_add_ncard_inter (some '' G.neighborSet x)
      ({none} : Set (Option V))
    rw [hdisj, Set.ncard_empty, Set.ncard_singleton, himgx] at h
    omega
  · simp [hv, himg]

theorem attachLeafGraph_degree_some {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (x v : V) :
    Nat.card ((attachLeafGraph G x).neighborSet (some v)) =
      Nat.card (G.neighborSet v) + (if v = x then 1 else 0) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact attachLeafGraph_ncard_neighborSet_some G x v

theorem subdivideGraph_neighborSet_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    (subdivideGraph G u v).neighborSet none = {some u, some v} := by
  ext y
  constructor
  · intro hy
    simp [subdivideGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj,
      SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj] at hy
    rcases hy with (hmap | hu) | hv
    · rcases hmap with ⟨u', v', _, hu', _⟩
      exact absurd hu' (Option.some_ne_none u')
    · exact Or.inl hu.1
    · exact Or.inr hv.1
  · intro hy
    simp [subdivideGraph, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj,
      SimpleGraph.map_adj, SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj]
    rcases hy with rfl | rfl
    · exact Or.inl (Or.inr ⟨rfl, by simp⟩)
    · exact Or.inr ⟨rfl, by simp⟩

theorem subdivideGraph_ncard_neighborSet_none {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    ((subdivideGraph G u v).neighborSet none).ncard = 2 := by
  rw [subdivideGraph_neighborSet_none G u v huv]
  change (insert (some u) ({some v} : Set (Option V))).ncard = 2
  rw [Set.ncard_insert_of_notMem (by simp [huv]), Set.ncard_singleton]

theorem subdivideGraph_degree_none {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    Nat.card ((subdivideGraph G u v).neighborSet none) = 2 := by
  rw [Nat.card_coe_set_eq]
  exact subdivideGraph_ncard_neighborSet_none G u v huv

theorem subdivideGraph_neighborSet_some_of_ne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v s : V) (hsu : s ≠ u) (hsv : s ≠ v) :
    (subdivideGraph G u v).neighborSet (some s) = some '' (G.neighborSet s) := by
  ext y
  simp [subdivideGraph, SimpleGraph.mem_neighborSet, SimpleGraph.map_adj,
    SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj, hsu, hsv]
  constructor
  · rintro ⟨u', v', hadj, hu, hv⟩
    have hu' : u' = s := Option.some.inj (by change some u' = some s at hu; exact hu)
    subst u'
    exact ⟨v', hadj, by change some v' = y at hv; exact hv⟩
  · rintro ⟨x, hadj, hxy⟩
    exact ⟨s, x, hadj, by change some s = some s; rfl, by change some x = y at hxy; exact hxy⟩

theorem subdivideGraph_degree_some_of_ne {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v s : V) (hsu : s ≠ u) (hsv : s ≠ v) :
    Nat.card ((subdivideGraph G u v).neighborSet (some s)) =
      Nat.card (G.neighborSet s) := by
  rw [subdivideGraph_neighborSet_some_of_ne G u v s hsu hsv]
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_image_of_injective _ (fun a b h => Option.some.inj h)

theorem subdivideGraph_adj_some_u_some_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x : V) (huv : u ≠ v) :
    (subdivideGraph G u v).Adj (some u) (some x) ↔ G.Adj u x ∧ x ≠ v := by
  constructor
  · intro h
    simp [subdivideGraph, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj] at h
    rcases h with ⟨⟨u', v', hadj, hu, hv⟩, hxv, _⟩
    have hu' : u' = u := Option.some.inj (by change some u' = some u at hu; exact hu)
    have hv' : v' = x := Option.some.inj (by change some v' = some x at hv; exact hv)
    subst u'
    subst v'
    exact ⟨hadj, hxv⟩
  · rintro ⟨hadj, hxv⟩
    apply subdivideGraph_adj_some_some_of_ne G u v u x hadj
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxv h
    · exact huv h

theorem subdivideGraph_neighborSet_some_u {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    (subdivideGraph G u v).neighborSet (some u) =
      some '' (G.neighborSet u \ {v}) ∪ {none} := by
  ext y
  cases y with
  | none =>
      simp [SimpleGraph.mem_neighborSet, subdivideGraph_adj_some_none]
  | some x =>
      rw [SimpleGraph.mem_neighborSet, subdivideGraph_adj_some_u_some_iff G u v x huv]
      simp [SimpleGraph.mem_neighborSet]

theorem subdivideGraph_ncard_neighborSet_some_u {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) (hadj : G.Adj u v) :
    ((subdivideGraph G u v).neighborSet (some u)).ncard =
      (G.neighborSet u).ncard := by
  rw [subdivideGraph_neighborSet_some_u G u v huv]
  have hdisj : (some '' (G.neighborSet u \ {v})) ∩ ({none} : Set (Option V)) = ∅ := by
    ext y
    simp
  have h := Set.ncard_union_add_ncard_inter (some '' (G.neighborSet u \ {v}))
    ({none} : Set (Option V))
  rw [hdisj, Set.ncard_empty, Set.ncard_singleton] at h
  have himg : (some '' (G.neighborSet u \ {v})).ncard =
      (G.neighborSet u \ {v}).ncard :=
    Set.ncard_image_of_injective _ (fun a b h => Option.some.inj h)
  have hv : v ∈ G.neighborSet u := by
    simpa [SimpleGraph.mem_neighborSet] using hadj
  have hdiff := Set.ncard_sdiff_singleton_add_one hv
  rw [himg] at h
  omega

theorem subdivideGraph_degree_some_u {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) (hadj : G.Adj u v) :
    Nat.card ((subdivideGraph G u v).neighborSet (some u)) =
      Nat.card (G.neighborSet u) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact subdivideGraph_ncard_neighborSet_some_u G u v huv hadj

theorem subdivideGraph_adj_some_v_some_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x : V) (huv : u ≠ v) :
    (subdivideGraph G u v).Adj (some v) (some x) ↔ G.Adj v x ∧ x ≠ u := by
  constructor
  · intro h
    simp [subdivideGraph, SimpleGraph.sup_adj, SimpleGraph.map_adj,
      SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj] at h
    rcases h with ⟨⟨u', v', hadj, hu, hv⟩, _, hxu⟩
    have hu' : u' = v := Option.some.inj (by change some u' = some v at hu; exact hu)
    have hv' : v' = x := Option.some.inj (by change some v' = some x at hv; exact hv)
    subst u'
    subst v'
    exact ⟨hadj, hxu⟩
  · rintro ⟨hadj, hxu⟩
    apply subdivideGraph_adj_some_some_of_ne G u v v x hadj
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨_, h⟩
    · exact huv h.symm
    · exact hxu h

theorem subdivideGraph_neighborSet_some_v {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    (subdivideGraph G u v).neighborSet (some v) =
      some '' (G.neighborSet v \ {u}) ∪ {none} := by
  ext y
  cases y with
  | none =>
      simp [SimpleGraph.mem_neighborSet, (subdivideGraph_adj_none_some G u v).symm]
  | some x =>
      rw [SimpleGraph.mem_neighborSet, subdivideGraph_adj_some_v_some_iff G u v x huv]
      simp [SimpleGraph.mem_neighborSet]

theorem subdivideGraph_ncard_neighborSet_some_v {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) (hadj : G.Adj u v) :
    ((subdivideGraph G u v).neighborSet (some v)).ncard =
      (G.neighborSet v).ncard := by
  rw [subdivideGraph_neighborSet_some_v G u v huv]
  have hdisj : (some '' (G.neighborSet v \ {u})) ∩ ({none} : Set (Option V)) = ∅ := by
    ext y
    simp
  have h := Set.ncard_union_add_ncard_inter (some '' (G.neighborSet v \ {u}))
    ({none} : Set (Option V))
  rw [hdisj, Set.ncard_empty, Set.ncard_singleton] at h
  have himg : (some '' (G.neighborSet v \ {u})).ncard =
      (G.neighborSet v \ {u}).ncard :=
    Set.ncard_image_of_injective _ (fun a b h => Option.some.inj h)
  have hu : u ∈ G.neighborSet v := by
    simpa [SimpleGraph.mem_neighborSet] using hadj.symm
  have hdiff := Set.ncard_sdiff_singleton_add_one hu
  rw [himg] at h
  omega

theorem subdivideGraph_degree_some_v {V : Type*} [DecidableEq V] [Finite V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v) (hadj : G.Adj u v) :
    Nat.card ((subdivideGraph G u v).neighborSet (some v)) =
      Nat.card (G.neighborSet v) := by
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact subdivideGraph_ncard_neighborSet_some_v G u v huv hadj

/-- The full data of a completed Lemma 4.5 step: a source realisation of the
larger matrix, and the deletion plus reduced realisation. -/
structure Lemma45Package {k n : ℕ} (D : Fin k → Fin (n + 1) → ℕ) where
  source : CaterpillarRealization D
  input : Lemma45Input D

theorem Lemma45Package.source_noCommonLeaves {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Package D) :
    NoCommonLeaves D :=
  X.input.matrix_noCommonLeaves

theorem Lemma45Package.reduced_noCommonLeaves {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Package D) :
    NoCommonLeaves X.input.deletion.reindexed :=
  X.input.reduced_noCommonLeaves

theorem Lemma45Package.reindexed_row_drop {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Package D) (i : Fin k) :
    rowSum X.input.deletion.reindexed i = rowSum D i - 2 :=
  X.input.deletion.rowSum_reindexed_drop i

theorem Lemma45Package.reindexed_totalDegree_eq {k n : ℕ}
    {D : Fin k → Fin (n + 1) → ℕ} (X : Lemma45Package D) :
    totalDegree X.input.deletion.reindexed + 2 * k = totalDegree D :=
  totalDegree_deleteLowerColumnReindexed D X.input.deletion.j
    X.input.deletion.j1 X.input.deletion.i0 X.input.deletion.h1
    X.input.deletion.h2 X.input.deletion.hj1 X.input.deletion.hgt
    X.input.deletion.hge

theorem CaterpillarRealization.attachLeaf_tree {k n : ℕ}
    {D : Fin k → Fin n → ℕ} (R : CaterpillarRealization D) (i : Fin k) (x : Fin n) :
    (attachLeafGraph (R.G i) x).IsTree :=
  isTree_attachLeafGraph_of_isTree (R.G i) x (R.tree i)

theorem CaterpillarRealization.subdivide_tree {k n : ℕ}
    {D : Fin k → Fin n → ℕ} (R : CaterpillarRealization D) (i : Fin k)
    (u v : Fin n) (huv : u ≠ v) (hadj : (R.G i).Adj u v) :
    (subdivideGraph (R.G i) u v).IsTree :=
  isTree_subdivideGraph_of_isTree (R.G i) u v huv (R.tree i) hadj

theorem edge_disjoint_attachLeaf_map {k n : ℕ}
    {D : Fin k → Fin n → ℕ} (R : CaterpillarRealization D)
    (i0 : Fin k) (x : Fin n) (j : Fin k) (hj : j ≠ i0) :
    ∀ u v : Option (Fin n),
      ¬ ((attachLeafGraph (R.G i0) x).Adj u v ∧
         ((R.G j).map (oldVertexEmbedding (Fin n))).Adj u v) := by
  intro u v h
  rcases h with ⟨h1, h2⟩
  cases u with
  | none =>
      rw [SimpleGraph.map_adj] at h2
      rcases h2 with ⟨a, b, _, ha, _⟩
      exact Option.some_ne_none a ha
  | some a =>
      cases v with
      | none =>
          rw [SimpleGraph.map_adj] at h2
          rcases h2 with ⟨p, q, _, _, hq⟩
          exact Option.some_ne_none q hq
      | some b =>
          rw [SimpleGraph.map_adj] at h2
          rcases h2 with ⟨p, q, hadj, hp, hq⟩
          have hp' : p = a := Option.some.inj (by change some p = some a at hp; exact hp)
          have hq' : q = b := Option.some.inj (by change some q = some b at hq; exact hq)
          subst p
          subst q
          have h1' : (R.G i0).Adj a b :=
            (attachLeafGraph_adj_some_some (R.G i0) x a b).1 h1
          have hj' : i0 ≠ j := fun h => hj h.symm
          exact R.edge_disjoint i0 j hj' a b ⟨h1', hadj⟩

private theorem subdivideGraph_adj_some_some_implies_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V)
    (h : (subdivideGraph G u v).Adj (some a) (some b)) : G.Adj a b := by
  simp only [subdivideGraph, SimpleGraph.sup_adj] at h
  rcases h with h | h
  · rcases h with h | h
    · have hMap := (SimpleGraph.deleteEdges_adj.mp h).1
      rw [SimpleGraph.map_adj] at hMap
      rcases hMap with ⟨a', b', hab, ha, hb⟩
      have ha' : a' = a := Option.some.inj (by
        change some a' = some a at ha
        exact ha)
      have hb' : b' = b := Option.some.inj (by
        change some b' = some b at hb
        exact hb)
      subst a'
      subst b'
      exact hab
    · simp [SimpleGraph.edge_adj] at h
  · simp [SimpleGraph.edge_adj] at h

private theorem attachLeafGraph_adj_none_some_eq {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x y : V)
    (h : (attachLeafGraph G x).Adj none (some y)) : y = x := by
  have hmem : some y ∈ (attachLeafGraph G x).neighborSet none := by
    simpa [SimpleGraph.mem_neighborSet] using h
  rw [attachLeafGraph_neighborSet_none] at hmem
  exact Option.some.inj (Set.mem_singleton_iff.mp hmem)

private theorem subdivideGraph_adj_none_some_endpoints {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v y : V) (huv : u ≠ v)
    (h : (subdivideGraph G u v).Adj none (some y)) : y = u ∨ y = v := by
  have hmem : some y ∈ (subdivideGraph G u v).neighborSet none := by
    simpa [SimpleGraph.mem_neighborSet] using h
  rw [subdivideGraph_neighborSet_none G u v huv] at hmem
  simpa using hmem

theorem edge_disjoint_attachLeafGraph_subdivideGraph {V : Type*} [DecidableEq V]
    (G H : SimpleGraph V) (x u v : V) (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : u ≠ v)
    (hdisjoint : ∀ a b, ¬ (G.Adj a b ∧ H.Adj a b)) :
    ∀ a b : Option V,
      ¬ ((attachLeafGraph G x).Adj a b ∧ (subdivideGraph H u v).Adj a b) := by
  intro a b h
  rcases h with ⟨hAttach, hSubdivide⟩
  cases a with
  | none =>
      cases b with
      | none => exact (attachLeafGraph G x).loopless.irrefl none hAttach
      | some y =>
          have hyx := attachLeafGraph_adj_none_some_eq G x y hAttach
          have hyuv := subdivideGraph_adj_none_some_endpoints H u v y huv hSubdivide
          rcases hyuv with hyu | hyv
          · exact hxu (hyx.symm.trans hyu)
          · exact hxv (hyx.symm.trans hyv)
  | some y =>
      cases b with
      | none =>
          have hyx := attachLeafGraph_adj_none_some_eq G x y hAttach.symm
          have hyuv := subdivideGraph_adj_none_some_endpoints H u v y huv hSubdivide.symm
          rcases hyuv with hyu | hyv
          · exact hxu (hyx.symm.trans hyu)
          · exact hxv (hyx.symm.trans hyv)
      | some z =>
          have hOldG : G.Adj y z :=
            (attachLeafGraph_adj_some_some G x y z).1 hAttach
          have hOldH : H.Adj y z :=
            subdivideGraph_adj_some_some_implies_adj H u v y z hSubdivide
          exact hdisjoint y z ⟨hOldG, hOldH⟩

theorem edge_disjoint_subdivideGraphs {V : Type*} [DecidableEq V]
    (G H : SimpleGraph V) (u v p q : V)
    (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q)
    (hdisjoint : ∀ a b, ¬ (G.Adj a b ∧ H.Adj a b)) :
    ∀ a b : Option V,
      ¬ ((subdivideGraph G u v).Adj a b ∧ (subdivideGraph H p q).Adj a b) := by
  intro a b h
  rcases h with ⟨hG, hH⟩
  cases a with
  | none =>
      cases b with
      | none => exact (subdivideGraph G u v).loopless.irrefl none hG
      | some z =>
          have hzuv := subdivideGraph_adj_none_some_endpoints G u v z huv hG
          have hzwq := subdivideGraph_adj_none_some_endpoints H p q z hpq hH
          rcases hzuv with hzu | hzv <;> rcases hzwq with hzp | hzq
          · exact hup (hzu.symm.trans hzp)
          · exact huq (hzu.symm.trans hzq)
          · exact hvp (hzv.symm.trans hzp)
          · exact hvq (hzv.symm.trans hzq)
  | some z =>
      cases b with
      | none =>
          have hzuv := subdivideGraph_adj_none_some_endpoints G u v z huv hG.symm
          have hzwq := subdivideGraph_adj_none_some_endpoints H p q z hpq hH.symm
          rcases hzuv with hzu | hzv <;> rcases hzwq with hzp | hzq
          · exact hup (hzu.symm.trans hzp)
          · exact huq (hzu.symm.trans hzq)
          · exact hvp (hzv.symm.trans hzp)
          · exact hvq (hzv.symm.trans hzq)
      | some w =>
          have hOldG := subdivideGraph_adj_some_some_implies_adj G u v z w hG
          have hOldH := subdivideGraph_adj_some_some_implies_adj H p q z w hH
          exact hdisjoint z w ⟨hOldG, hOldH⟩

theorem CaterpillarRealization.edge_disjoint_attachLeaf_subdivide
    {k n : ℕ} {D : Fin k → Fin n → ℕ} (R : CaterpillarRealization D)
    (i0 j : Fin k) (hij : i0 ≠ j) (x u v : Fin n)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u ≠ v) :
    ∀ a b : Option (Fin n),
      ¬ ((attachLeafGraph (R.G i0) x).Adj a b ∧
         (subdivideGraph (R.G j) u v).Adj a b) := by
  exact edge_disjoint_attachLeafGraph_subdivideGraph (R.G i0) (R.G j) x u v
    hxu hxv huv (R.edge_disjoint i0 j hij)

theorem CaterpillarRealization.edge_disjoint_subdivide
    {k n : ℕ} {D : Fin k → Fin n → ℕ} (R : CaterpillarRealization D)
    (i j : Fin k) (hij : i ≠ j) (u v p q : Fin n)
    (huv : u ≠ v) (hpq : p ≠ q)
    (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p) (hvq : v ≠ q) :
    ∀ a b : Option (Fin n),
      ¬ ((subdivideGraph (R.G i) u v).Adj a b ∧
         (subdivideGraph (R.G j) p q).Adj a b) := by
  exact edge_disjoint_subdivideGraphs (R.G i) (R.G j) u v p q huv hpq
    hup huq hvp hvq (R.edge_disjoint i j hij)

#print axioms edge_disjoint_attachLeafGraph_subdivideGraph
#print axioms edge_disjoint_subdivideGraphs
#print axioms CaterpillarRealization.edge_disjoint_attachLeaf_subdivide
#print axioms CaterpillarRealization.edge_disjoint_subdivide

end MiklosK5
