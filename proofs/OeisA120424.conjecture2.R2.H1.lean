import OMAReductions.R_OeisA120424_conjecture2_R2
import Mathlib

/-! A120424 finite range: n = 14 witnesses the unit gap for every M < 14. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA120424_conjecture2_R2.H1 := by
  unfold OMA.R_OeisA120424_conjecture2_R2.H1
  intro M hM
  exact ⟨14, by omega, by norm_num, Or.inr (by decide +kernel)⟩
