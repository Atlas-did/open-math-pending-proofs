import OMAReductions.R_oeis_a205321_R1

-- A205321: for 1 <= n <= 12, a small k makes (2^n + k) * 2^n - 1 and + 1 twin primes.
theorem OMA.solution : OMA.R_oeis_a205321_R1.H1 := by
  unfold OMA.R_oeis_a205321_R1.H1
  intro n h12 h1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨116, by norm_num, by norm_num⟩
  · exact ⟨34, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num⟩
