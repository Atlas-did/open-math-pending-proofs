import OMAReductions.R_OeisA93818_conjecture_R1
import Mathlib

/-! A93818 finite range: explicit witnesses for the odd primes p <= 13. -/

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA93818_conjecture_R1.H1 := by
  unfold OMA.R_OeisA93818_conjecture_R1.H1
  intro p hp hpne hp13
  have h2 : 2 ≤ p := hp.two_le
  interval_cases p
  · exact absurd rfl hpne
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exfalso; norm_num at hp
  · exact ⟨20, by norm_num, by decide +kernel⟩
  · exfalso; norm_num at hp
  · exact ⟨42, by norm_num, by decide +kernel⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨77, by norm_num, by decide +kernel⟩
  · exfalso; norm_num at hp
  · exact ⟨156, by norm_num, by decide +kernel⟩
