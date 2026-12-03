import OMAReductions.R_oeis_a234429_R1_H2_R1

/-! A234429, finite range: witnesses for m ≡ 4 (mod 9). -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a234429_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a234429_R1_H2_R1.H1
  intro m h10 hm hmax
  interval_cases m
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨7, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨43, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨83, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨313, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨1667, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨6833, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨22133, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨89417, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨191833, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨1728583, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨3143167, by norm_num, by decide⟩
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · norm_num at hm
  · exact ⟨13747687, by norm_num, by decide⟩
