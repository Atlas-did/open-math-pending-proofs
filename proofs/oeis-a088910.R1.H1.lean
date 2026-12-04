import OMAReductions.R_oeis_a088910_R1
import Mathlib

/-! A088910: every n <= 100 is a signed sum of at most five distinct prime squares. -/

theorem OMA.solution : OMA.R_oeis_a088910_R1.H1 := by
  unfold OMA.R_oeis_a088910_R1.H1
  intro n hn
  interval_cases n
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,11,17,19], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,11,13], ?_, ?_, ![(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,17,19], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2], ?_, ?_, ![(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,11,13], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,17,19], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3], ?_, ?_, ![(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11,13], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,11,13], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,11,19,23], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,11,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5], ?_, ?_, ![(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,11,13], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11,19,23], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,11,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,11,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11,13,17], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,13,17], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![11,13], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨1, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7], ?_, ?_, ![(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,11,13,17], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,13,17], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7,11], ?_, ?_, ![(1:ℤ),(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11,13], ?_, ?_, ![(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,13,17], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,13,17], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,11], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,11,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7], ?_, ?_, ![(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7,13,17], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,11], ?_, ?_, ![(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,13,17], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11,13], ?_, ?_, ![(1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,7,11], ?_, ?_, ![(1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,5,7,11], ?_, ?_, ![(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![3,7,11,17,19], ?_, ?_, ![(-1:ℤ),(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,7,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,3,5,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,11], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7,11], ?_, ?_, ![(-1:ℤ),(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,11,17], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,13], ?_, ?_, ![(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨2, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,11], ?_, ?_, ![(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![5,7,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![7,11,17,19], ?_, ?_, ![(1:ℤ),(1:ℤ),(1:ℤ),(-1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨4, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,7,13], ?_, ?_, ![(1:ℤ),(-1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
  · refine ⟨3, by norm_num, by norm_num, ?_⟩
    unfold OMA.S_oeis_a088910.Rep
    refine ⟨![2,5,11], ?_, ?_, ![(1:ℤ),(-1:ℤ),(1:ℤ)], ?_, ?_⟩
    · decide
    · decide
    · decide
    · decide
