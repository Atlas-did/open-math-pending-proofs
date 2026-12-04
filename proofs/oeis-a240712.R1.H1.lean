import OMAReductions.R_oeis_a240712_R1
import Mathlib

/-! A240712: each 2n with 4 < n <= 300 is a sum of two A240710 terms. -/

theorem OMA.solution : OMA.R_oeis_a240712_R1.H1 := by
  unfold OMA.R_oeis_a240712_R1.H1
  intro n hn h4
  interval_cases n
  · refine ⟨5, 5, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 7, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 7, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 11, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 13, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 13, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 17, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 19, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 19, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 23, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 23, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 19, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 29, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 31, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 31, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 29, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 37, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 37, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 41, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 43, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 43, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 47, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 47, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 43, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 53, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 53, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨19, 43, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 59, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 61, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 61, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 59, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 67, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 67, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 71, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 73, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 73, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 71, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 79, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 79, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 83, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 83, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 79, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 89, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 89, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨19, 79, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 89, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 97, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 97, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 101, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 103, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 103, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 107, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 109, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 109, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 113, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 113, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 109, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 113, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 113, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨19, 109, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨17, 113, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 127, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 127, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 131, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 131, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 127, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 137, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 139, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 139, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 137, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 139, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 139, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 149, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 151, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 151, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 149, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 157, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 157, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨17, 149, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 163, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 163, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 167, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 167, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 163, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 173, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 173, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨19, 163, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 179, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 181, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 181, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 179, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 181, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 181, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 191, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 193, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 193, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 197, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 199, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 199, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 197, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 199, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 199, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨17, 197, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 211, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 211, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨23, 197, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 211, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 211, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨29, 197, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 223, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 223, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 227, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 229, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 229, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 233, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 233, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 229, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 239, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨11, 239, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨13, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 251, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 251, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨19, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 257, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 257, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨37, 229, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 263, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 263, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨31, 241, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 269, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 271, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 271, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 269, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 277, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 277, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 281, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 283, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 283, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 281, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 283, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 283, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 293, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 293, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨19, 283, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 293, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨13, 293, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨31, 277, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨17, 293, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 307, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 307, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 311, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 313, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 313, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 313, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨19, 313, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨17, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 331, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 331, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨23, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 337, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 337, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨29, 317, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 337, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 337, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 347, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 349, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 349, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 353, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 353, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 349, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 359, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 359, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨19, 349, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨11, 359, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 367, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 367, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨17, 359, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 373, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 373, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨23, 359, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 379, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 379, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 383, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 383, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 379, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 389, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 389, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨19, 379, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 389, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 397, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 397, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 401, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 401, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨13, 397, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 401, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 409, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 409, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨17, 401, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨11, 409, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 409, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 419, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 421, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 421, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 419, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 421, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 421, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 431, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 433, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 433, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 431, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 439, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 439, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 443, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 443, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 439, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 449, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 449, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨19, 439, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 449, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 457, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 457, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 461, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 463, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 463, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 467, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 467, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 463, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 467, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 467, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨19, 463, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 479, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 479, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨31, 457, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 479, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 487, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 487, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 491, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 491, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 487, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 491, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 503, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 503, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨13, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 509, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨7, 509, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨19, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨11, 509, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨13, 509, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨37, 487, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨5, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨7, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨31, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨11, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨13, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨37, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨17, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨19, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨43, 499, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨23, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 541, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 541, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨29, 521, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inr (by norm_num)))⟩
  · refine ⟨5, 547, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 547, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨47, 509, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
  · refine ⟨11, 547, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 547, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 557, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 557, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨19, 547, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 563, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 563, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨31, 541, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨5, 569, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 571, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 571, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨11, 569, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 577, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨7, 577, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨17, 569, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨11, 577, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨13, 577, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 587, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 587, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨19, 577, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inl (by norm_num))⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inr (Or.inr (Or.inl (by norm_num)))⟩
  · refine ⟨5, 593, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
  · refine ⟨7, 593, ?_, ?_, by norm_num, by norm_num⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
    · unfold OMA.S_oeis_a240712.IsA240710
      exact ⟨by norm_num, Or.inl (by norm_num)⟩
