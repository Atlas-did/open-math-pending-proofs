import OMAReductions.R_oeis_a213883_R1

-- A213883: for 1 <= n <= 6, k = 1 and small j make (10^k - j) * 10^n - 1 prime.
theorem OMA.solution : OMA.R_oeis_a213883_R1.H1 := by
  unfold OMA.R_oeis_a213883_R1.H1
  intro n h6 h1
  interval_cases n
  · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, by norm_num, by norm_num, by norm_num⟩
