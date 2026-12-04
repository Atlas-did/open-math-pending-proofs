import OMAReductions.R_OeisA255916_conjecture_1_R2
import Mathlib

/-! A255916 finite range: positivity for n <= 40. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA255916_conjecture_1_R2.H1 := by
  unfold OMA.R_OeisA255916_conjecture_1_R2.H1
  intro n h40
  interval_cases n <;> decide +kernel
