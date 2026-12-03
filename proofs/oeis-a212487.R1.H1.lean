import OMAReductions.R_oeis_a212487_R1

-- oeis-a212487: explicit twin-prime witnesses for the finite range.
theorem OMA.solution : OMA.R_oeis_a212487_R1.H1 := by
  unfold OMA.R_oeis_a212487_R1.H1
  intro n h6 h0
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
