import OMAReductions.R_oeis_a240232_R1
import Mathlib

/-! A240232: for each prime p <= 300 an explicit a with p + a and p + a^2 prime. -/

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  unfold OMA.R_oeis_a240232_R1.H1
  intro p hp300 hp
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
