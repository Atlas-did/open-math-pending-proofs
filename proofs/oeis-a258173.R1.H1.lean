import OMAReductions.R_oeis_a258173_R1

-- A258173: the empty walk has weight one.
theorem OMA.solution : OMA.R_oeis_a258173_R1.H1 := by
  unfold OMA.R_oeis_a258173_R1.H1 OMA.S_oeis_a258173.a OMA.S_oeis_a258173.walk
  decide
