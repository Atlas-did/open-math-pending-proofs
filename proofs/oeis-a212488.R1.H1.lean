import OMAReductions.R_oeis_a212488_R1

-- oeis-a212488: explicit twin-prime witnesses for the finite range.
theorem OMA.solution : OMA.R_oeis_a212488_R1.H1 := by
  unfold OMA.R_oeis_a212488_R1.H1
  intro n h6 h1
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
