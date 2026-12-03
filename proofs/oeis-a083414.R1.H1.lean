import OMAReductions.R_oeis_a083414_R1

/-! A083414: for 2 <= n <= 30 and k coprime to n there is i < n with i*n+k prime. -/

theorem OMA.solution : OMA.R_oeis_a083414_R1.H1 := by
  unfold OMA.R_oeis_a083414_R1.H1
  intro n h30
  interval_cases n
  · intro h; omega
  · intro h; omega
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
  · intro _ k hk1 hkn hcop
    interval_cases k
    · exact ⟨1, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact absurd hcop (by decide)
    · exact ⟨0, by norm_num, by norm_num⟩
    · exact absurd hcop (by decide)
