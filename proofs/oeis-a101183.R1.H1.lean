import OMAReductions.R_oeis_a101183_R1

/-- A101183, single-digit case: f(n) = 2n for 1 ≤ n < 10, so one step already gives a multiple. -/
theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  intro n h0 h9
  refine ⟨1, by norm_num, ?_⟩
  show n ∣ OMA.S_oeis_a101183.f n
  unfold OMA.S_oeis_a101183.f
  interval_cases n <;> decide
