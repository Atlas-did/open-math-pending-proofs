import OMAReductions.R_oeis_a188861_R1

-- A188861: for n = 1 all 16 binary arrays avoid the forbidden pattern.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a188861_R1.H1 := by
  unfold OMA.R_oeis_a188861_R1.H1 OMA.S_oeis_a188861.a
  decide
