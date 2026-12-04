import OMAReductions.R_oeis_a077391_R1

/-! A077391: the two smallest terms a(1) and a(2) are nonzero (finite search). -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a077391_R1.H1 := by
  unfold OMA.R_oeis_a077391_R1.H1
  decide
