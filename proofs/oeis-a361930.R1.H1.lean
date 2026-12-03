import OMAReductions.R_oeis_a361930_R1

/-! A361930: every prime P with 5 <= P <= 100 is p + q^2 + r^3 with p,q,r prime. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  unfold OMA.R_oeis_a361930_R1.H1
  intro P h100 hP h5
  interval_cases P
  · exact ⟨613, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨2389, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨14629, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨28549, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨83227, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨130171, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨279707, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨707131, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨923509, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨1873867, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨2825749, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨3418627, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨4879669, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨7890347, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨12116707, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨13843507, 47, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨20150467, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨25411387, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · exact ⟨28398229, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨38949947, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨47458027, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨62740267, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
  · exact ⟨88529269, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hP
  · norm_num at hP
  · norm_num at hP
