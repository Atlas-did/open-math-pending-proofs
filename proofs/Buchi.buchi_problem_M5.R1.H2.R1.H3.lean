import OMAReductions.R_Buchi_buchi_problem_M5_R1_H2_R1

/-! Buchi M5: finite check on the smallest normalized half-drop. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3 := by
  unfold OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3
  intro a b c hc h6 hcb hba hab hbc
  interval_cases c <;> interval_cases b <;> interval_cases a <;> (intro hd; norm_num at hd ⊢)
