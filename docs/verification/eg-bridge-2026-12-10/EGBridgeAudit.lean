import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Face-bridge lemma: 2 + 2 > 3

If a vertex has degree at most 3, two different pairs of incident edges
cannot be disjoint.  This is the small bridge used to pass from
"faces use disjoint edge sets" to "faces use disjoint vertex sets".
-/

namespace EGBridge

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two 2-element subsets of a set of size at most 3 must intersect. -/
theorem two_subsets_inter_of_card_le_three {α : Type*} [DecidableEq α]
    {S A B : Finset α} (hA : A ⊆ S) (hB : B ⊆ S)
    (hAc : A.card = 2) (hBc : B.card = 2) (hS : S.card ≤ 3) :
    (A ∩ B).Nonempty := by
  by_contra h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    exact Finset.not_nonempty_iff_eq_empty.mp h
  have hunion : (A ∪ B).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]
  have hle : (A ∪ B).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset hA hB)
  omega

/-- At a vertex of degree at most 3, two 2-element sets of incident edges
must share an edge. -/
theorem incident_pairs_share_of_degree_le_three (G : SimpleGraph V) (v : V)
    [Fintype (G.neighborSet v)]
    (hdeg : G.degree v ≤ 3)
    (E₁ E₂ : Finset (Sym2 V))
    (h₁ : E₁ ⊆ G.incidenceFinset v) (h₂ : E₂ ⊆ G.incidenceFinset v)
    (h₁c : E₁.card = 2) (h₂c : E₂.card = 2) :
    (E₁ ∩ E₂).Nonempty := by
  classical
  have hcard : (G.incidenceFinset v).card = G.degree v :=
    SimpleGraph.card_incidenceFinset_eq_degree G v
  have hS : (G.incidenceFinset v).card ≤ 3 := by omega
  exact two_subsets_inter_of_card_le_three h₁ h₂ h₁c h₂c hS

end EGBridge

#print axioms EGBridge.two_subsets_inter_of_card_le_three
#print axioms EGBridge.incident_pairs_share_of_degree_le_three
