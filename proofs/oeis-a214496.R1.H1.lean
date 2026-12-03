import OMAReductions.R_oeis_a214496_R1

-- oeis-a214496: explicit twin-prime witnesses for the finite range.
theorem OMA.solution : OMA.R_oeis_a214496_R1.H1 := by
  unfold OMA.R_oeis_a214496_R1.H1
  intro n h8 h0
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
