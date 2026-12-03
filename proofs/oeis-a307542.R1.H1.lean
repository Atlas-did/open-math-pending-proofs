import OMAReductions.R_oeis_a307542_R1

-- A307542: 63274 = 293 + 62981 with both prime, 293 is the least such p, and 62981 < 293^2.
theorem OMA.solution : OMA.R_oeis_a307542_R1.H1 := by
  unfold OMA.R_oeis_a307542_R1.H1 OMA.S_oeis_a307542.S OMA.S_oeis_a307542.goldbachPrimes
  refine ⟨by norm_num, 293, ?_, by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro y hy
  by_contra hlt
  push_neg at hlt
  interval_cases y <;> norm_num at hy
