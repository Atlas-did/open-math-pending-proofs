import OMAReductions.R_oeis_a214495_R1

-- oeis-a214495: explicit twin-prime witnesses for the finite range.
theorem OMA.solution : OMA.R_oeis_a214495_R1.H1 := by
  unfold OMA.R_oeis_a214495_R1.H1
  intro n h8 h0
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
