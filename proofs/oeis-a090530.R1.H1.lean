import OMAReductions.R_oeis_a090530_R1
import Mathlib

/-! A090530: for prime p <= 300, an explicit multiple k with k-1 and k+1 prime. -/

theorem OMA.solution : OMA.R_oeis_a090530_R1.H1 := by
  unfold OMA.R_oeis_a090530_R1.H1
  intro p hp300 hp
  interval_cases p
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨312, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨348, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1998, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨6360, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1062, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨15738, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1608, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6132, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨10428, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4482, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4272, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨11058, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4242, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨618, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨642, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨5232, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨2712, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨18288, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3930, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨822, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1668, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨11778, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3768, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨5868, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨5010, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨9342, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨23628, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨3258, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨17190, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6948, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨13002, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨3582, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8862, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6690, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨27240, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨6870, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨8388, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨10038, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨4338, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨4518, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨13878, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨22092, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨16140, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨3252, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨58170, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨3372, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exact ⟨1698, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exact ⟨17580, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
