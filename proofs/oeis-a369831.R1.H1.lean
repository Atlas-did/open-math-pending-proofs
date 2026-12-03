import OMAReductions.R_oeis_a369831_R1

-- A369831: among the 24 first rows of order 4, the permanents take 23 distinct values.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a369831_R1.H1 := by
  unfold OMA.R_oeis_a369831_R1.H1 OMA.S_oeis_a369831.a OMA.S_oeis_a369831.toeplitz
  decide
