import OMAReductions.R_oeis_a228144_R1

-- A228144: for 1 <= n <= 6, small (k, j, m) make j * 10^k + m * 10^n - 1 prime.
theorem OMA.solution : OMA.R_oeis_a228144_R1.H1 := by
  unfold OMA.R_oeis_a228144_R1.H1
  intro n h6 h1
  interval_cases n
  · exact ⟨2, 1, 1, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨3, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨4, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨5, 1, 4, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨6, 1, 2, by norm_num, by simp, by simp, by norm_num⟩
  · exact ⟨7, 1, 7, by norm_num, by simp, by simp, by norm_num⟩
