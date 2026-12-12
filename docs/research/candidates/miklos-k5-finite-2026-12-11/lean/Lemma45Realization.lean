import Mathlib
import MiklosK5.CaterpillarSubdivision
import MiklosK5.Lemma43Deletion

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

/-- Package source and reduced realisations as premises for the Lemma 4.5 edit.
This is a data bundle, not a construction of the target from the source. The
current deletion arithmetic still retains the removed column as a zero
placeholder, so the target vertex type has not yet been changed to `Fin (n-1)`. -/
structure Lemma45Realization {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  deletion : LeafColumnDeletion D
  source : CaterpillarRealization D
  target : CaterpillarRealization deletion.D'

theorem Lemma45Realization.source_noCommonLeaves {k n : ℕ} {D : Fin k → Fin n → ℕ}
    (X : Lemma45Realization D) : NoCommonLeaves D :=
  X.deletion.hno

theorem Lemma45Realization.target_noCommonLeaves {k n : ℕ} {D : Fin k → Fin n → ℕ}
    (X : Lemma45Realization D) : NoCommonLeaves X.deletion.D' :=
  X.deletion.noCommonLeaves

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

end MiklosK5
