import OMAReductions.R_oeis_a063793_R1

/-! A063793: for odd primes p <= 100 there is a prime gap of size p+1. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a063793_R1.H1 := by
  unfold OMA.R_oeis_a063793_R1.H1
  intro p h100 hp h2
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact absurd rfl h2
  · exact ⟨7, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨23, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨89, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨199, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨113, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨523, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨887, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨1669, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨4297, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨5591, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨30593, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨16141, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨15683, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨28229, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨35617, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨43331, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨34061, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨134513, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨31397, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · exact ⟨404597, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨542603, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨461717, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨404851, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨604073, by norm_num, by norm_num, fun r h1 h2' => by interval_cases r <;> norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
