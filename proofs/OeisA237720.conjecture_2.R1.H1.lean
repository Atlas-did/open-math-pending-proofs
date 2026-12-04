import OMAReductions.R_OeisA237720_conjecture_2_R1
import Mathlib

/-! A237720 finite direction: the thirteen listed indices have count one. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_2_R1.H1 := by
  unfold OMA.R_OeisA237720_conjecture_2_R1.H1
  intro n h
  rcases h with h | h | h | h
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · rw [h]; decide +kernel
  · obtain ⟨h1, h2⟩ := h
    interval_cases n <;> decide +kernel
