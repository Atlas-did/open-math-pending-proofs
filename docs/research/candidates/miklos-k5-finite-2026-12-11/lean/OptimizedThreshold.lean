import Mathlib

/-!
Arithmetic and finite-set fragment for the optimized large-n threshold.
It does not formalize the graph lemmas or the Palmer extension.
-/

namespace MiklosK5Optimized

/-- Multiplying the degree-sum inequality by 6 and rearranging. -/
theorem concentration_arith (k H n : ℤ) (hH : 5 < H)
    (h : (H + 1) * n + 6 * (n - (H + 1)) * (2 * k - 1) ≤ 6 * k * (2 * n - 2)) :
    n * (H - 5) ≤ 6 * ((H + 1) * (2 * k - 1) - 2 * k) := by
  nlinarith

/-- From a set B and a forbidden set F, if |F| <= 3(H-1) and |B| >= 3H+1,
there are at least three candidates in B \ F. -/
theorem three_candidates {α : Type*} [DecidableEq α]
    (B F : Finset α) (H : ℕ) (hH : 6 ≤ H)
    (hF : F.card ≤ 3 * (H - 1)) (hB : 3 * H + 1 ≤ B.card) :
    ∃ C : Finset α, C ⊆ B \ F ∧ C.card = 3 := by
  have hcard : (B \ F).card + (B ∩ F).card = B.card :=
    Finset.card_sdiff_add_card_inter B F
  have hsub : (B ∩ F).card ≤ F.card := Finset.card_le_card (Finset.inter_subset_right)
  have h3 : 3 ≤ (B \ F).card := by omega
  exact Finset.exists_subset_card_eq h3

/-- Among three candidates, two can be chosen with at most one endpoint. -/
theorem two_with_one_nonendpoint {α : Type*} [DecidableEq α]
    (C : Finset α) (hC : 3 ≤ C.card) (s t : α) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧
      ((u ≠ s ∧ u ≠ t) ∨ (v ≠ s ∧ v ≠ t)) := by
  classical
  have hne : (C \ ({s, t} : Finset α)).Nonempty := by
    by_contra h
    have hsub : C ⊆ ({s, t} : Finset α) := by
      intro x hx
      by_contra hx'
      exact h ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx'⟩⟩
    have : C.card ≤ 2 := by
      calc C.card ≤ ({s, t} : Finset α).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨u, hu⟩ := hne
  have huC : u ∈ C := (Finset.mem_sdiff.mp hu).1
  have hu' : u ≠ s ∧ u ≠ t := by
    have := (Finset.mem_sdiff.mp hu).2
    simpa using this
  have hC2 : 2 ≤ (C.erase u).card := by
    have := Finset.card_erase_add_one huC
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase u).card)
  have hvC : v ∈ C := Finset.mem_of_mem_erase hv
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  exact ⟨u, huC, v, hvC, hvu.symm, Or.inl hu'⟩

/-- k=5, H=7 gives N=252: the concentration threshold is 187 and the
capping threshold is 252. -/
theorem N5_value : max (187 : ℕ) (36 * 7) = 252 := by norm_num

end MiklosK5Optimized

#print axioms MiklosK5Optimized.concentration_arith
#print axioms MiklosK5Optimized.three_candidates
#print axioms MiklosK5Optimized.two_with_one_nonendpoint
#print axioms MiklosK5Optimized.N5_value
