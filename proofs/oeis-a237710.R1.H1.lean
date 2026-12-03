import OMAReductions.R_oeis_a237710_R1

/-! A237710: for 3 <= n <= 100 some prime p < n makes pi(n-p) a square. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a237710_R1.H1 := by
  unfold OMA.R_oeis_a237710_R1.H1
  intro n h2 h100
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, ⟨0, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨1, by decide⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨1, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨0, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨1, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨0, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨2, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨19, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨19, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨3, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨3, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨5, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨7, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨11, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨13, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨17, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨19, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨19, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨23, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨29, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨31, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨31, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨37, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨41, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨41, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨41, by norm_num, by norm_num, ⟨4, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨5, by decide⟩⟩
  · exact ⟨2, by norm_num, by norm_num, ⟨5, by decide⟩⟩
