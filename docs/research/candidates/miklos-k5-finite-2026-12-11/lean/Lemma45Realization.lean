import Mathlib
import MiklosK5.CaterpillarSubdivision
import MiklosK5.Lemma43Deletion

/-!
Bridge interface between the degree-matrix deletion and caterpillar
realisations. The two realisations are data, not constructed here: this file
records exactly what a completed Lemma 4.5 wrapper must supply.
-/

namespace MiklosK5

/-- A caterpillar realisation of a k by n degree matrix. -/
structure CaterpillarRealization {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  G : Fin k → SimpleGraph (Fin n)
  degree_eq : ∀ i j, Nat.card ((G i).neighborSet j) = D i j
  caterpillar : ∀ i, IsCaterpillar (G i)

/-- Source and target caterpillar realisations for one leaf-column deletion. -/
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
      simp at hedge
      right
      have hedge' : v = x ∧ y = none := hedge.1
      rcases hedge' with ⟨hveq, hyeq⟩
      cases hveq
      cases hyeq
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

end MiklosK5
