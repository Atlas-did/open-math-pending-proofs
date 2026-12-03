import OMAReductions.R_oeis_a362018_R1

-- A362018: the digits of 327^2 are not a subsequence of the digits of 2^327.
theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  unfold OMA.R_oeis_a362018_R1.H1 OMA.S_oeis_a362018.IsTerm
  decide
