import OMAReductions.R_oeis_a032448_R1
import Mathlib

/-! A032448: for every prime p <= 300 a prime q <= p^2 - 1 with p | q + 1. -/

theorem OMA.solution : OMA.R_oeis_a032448_R1.H1 := by
  unfold OMA.R_oeis_a032448_R1.H1
  intro p hp300 hp
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨281, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨211, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨353, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨487, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨401, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨283, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1021, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨331, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1423, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨617, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨641, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨653, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨677, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨761, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨523, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨547, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨277, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1489, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1811, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨313, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨977, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1669, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨691, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1789, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1447, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4201, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1543, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨787, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨397, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨421, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨1783, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨907, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3727, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1433, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨3373, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3011, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3083, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1051, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1613, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨541, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3323, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1123, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1697, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1171, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
