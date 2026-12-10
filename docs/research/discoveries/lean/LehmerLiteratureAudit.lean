import Mathlib

/-! A counterexample to the general lower bound in Lemma 2.1 of arXiv:2106.11781v1.
The group is written additively: C2 × C2 × C5. This does not refute the paper's
main number-theoretic conclusion; it refutes a stated lemma used in its proof. -/

namespace LehmerLiteratureAudit

abbrev A := ZMod 2 × ZMod 2 × ZMod 5
abbrev V4 := ZMod 2 × ZMod 2

noncomputable def psi : ℕ := ∑ x : A, addOrderOf x
noncomputable def psiV4 : ℕ := ∑ x : V4, addOrderOf x

theorem psiV4_sum_orders : psiV4 = 7 := by
  have h2 (x : ZMod 2) : addOrderOf x = 2 / Nat.gcd 2 x.val := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.addOrderOf_coe x.val (by decide : 2 ≠ 0))
  simp only [psiV4, Fintype.sum_prod_type, Prod.addOrderOf, h2]
  decide

theorem psiV4_normalized :
    (psiV4 : ℚ) / (Fintype.card V4 : ℚ) ^ 2 = 7 / 16 := by
  rw [psiV4_sum_orders]
  norm_num [V4]

/-- The quoted `1/2` lower bound for the order-four Sylow subgroup fails. -/
theorem paper_V4_lower_bound_false :
    ¬ ((1 : ℚ) / 2 < (psiV4 : ℚ) / (Fintype.card V4 : ℚ) ^ 2) := by
  rw [psiV4_normalized]
  norm_num

theorem group_card : Fintype.card A = 20 := by decide

theorem group_nilpotent : AddGroup.IsNilpotent A := inferInstance

theorem group_not_cyclic : ¬ IsAddCyclic A := by
  intro h
  rw [IsAddCyclic.iff_exponent_eq_card] at h
  norm_num [A, AddMonoid.exponent_prod, Nat.card_prod, Nat.card_zmod,
    lcm_eq_nat_lcm, Nat.lcm] at h

theorem sum_orders : psi = 147 := by
  have h2 (x : ZMod 2) : addOrderOf x = 2 / Nat.gcd 2 x.val := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.addOrderOf_coe x.val (by decide : 2 ≠ 0))
  have h5 (x : ZMod 5) : addOrderOf x = 5 / Nat.gcd 5 x.val := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.addOrderOf_coe x.val (by decide : 5 ≠ 0))
  simp only [psi, Fintype.sum_prod_type, Prod.addOrderOf, h2, h5]
  decide

theorem normalized_sum : (psi : ℚ) / (Fintype.card A : ℚ) ^ 2 = 147 / 400 := by
  rw [sum_orders, group_card]
  norm_num

theorem lower_bound_fails :
    ¬ ((Nat.totient 5 : ℚ) / (2 * 5) < (psi : ℚ) / (Fintype.card A : ℚ) ^ 2) := by
  rw [normalized_sum]
  rw [Nat.totient_prime (by decide : Nat.Prime 5)]
  norm_num

theorem lemma_2_1_counterexample :
    Odd (5 : ℕ) ∧ Squarefree (5 : ℕ) ∧ Fintype.card A = 4 * 5 ∧
      AddGroup.IsNilpotent A ∧ ¬ IsAddCyclic A ∧
      ¬ ((Nat.totient 5 : ℚ) / (2 * 5) < (psi : ℚ) / (Fintype.card A : ℚ) ^ 2) := by
  exact ⟨by decide, (by decide : Nat.Prime 5).squarefree, group_card, group_nilpotent, group_not_cyclic,
    lower_bound_fails⟩

#print axioms lemma_2_1_counterexample
#print axioms paper_V4_lower_bound_false

end LehmerLiteratureAudit
