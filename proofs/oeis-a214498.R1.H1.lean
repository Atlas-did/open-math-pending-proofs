import OMAReductions.R_oeis_a214498_R1

-- A214498: for 1 <= n <= 10, a small k makes (3^n + k) * 2^n - 1 and + 1 twin primes.
theorem OMA.solution : OMA.R_oeis_a214498_R1.H1 := by
  unfold OMA.R_oeis_a214498_R1.H1
  intro n h10 h0
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨141, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num⟩
