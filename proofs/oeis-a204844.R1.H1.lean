import OMAReductions.R_oeis_a204844_R1

-- A204844: 999331 is circular (all rotations prime) but not absolute:
-- the digit permutation [1,3,9,3,9,9] gives 993931 = 37 * 26863.
theorem OMA.solution : OMA.R_oeis_a204844_R1.H1 := by
  unfold OMA.R_oeis_a204844_R1.H1 OMA.S_oeis_a204844.S
  refine ⟨by norm_num, ?_, ?_⟩
  · intro i hi
    have h6 : (Nat.digits 10 999331).length = 6 := by decide
    rw [h6] at hi
    interval_cases i
    · change Nat.Prime 999331; norm_num
    · change Nat.Prime 199933; norm_num
    · change Nat.Prime 319993; norm_num
    · change Nat.Prime 331999; norm_num
    · change Nat.Prime 933199; norm_num
    · change Nat.Prime 993319; norm_num
  · intro h
    have hp : Nat.Prime (Nat.ofDigits 10 [1, 3, 9, 3, 9, 9]) := h [1, 3, 9, 3, 9, 9] (by decide)
    have hc : ¬ Nat.Prime (Nat.ofDigits 10 [1, 3, 9, 3, 9, 9]) := by
      change ¬ Nat.Prime 993931
      norm_num
    exact hc hp
