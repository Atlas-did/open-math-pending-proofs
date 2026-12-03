import OMAReductions.R_oeis_a005843_R2

-- a005843: explicit witnesses for the finite range.
theorem OMA.solution : OMA.R_oeis_a005843_R2.H1 := by
  unfold OMA.R_oeis_a005843_R2.H1
  intro n h1 h2
  interval_cases n
  · exact ⟨3, by decide, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, 97, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, 97, by decide, by norm_num, by norm_num, by norm_num⟩
