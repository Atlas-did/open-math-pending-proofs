import OMAReductions.R_oeis_a240708_R1
import Mathlib

/-! A240708: each 3 <= n <= 300 has 2n as a sum of two A240699 terms. -/

theorem OMA.solution : OMA.R_oeis_a240708_R1.H1 := by
  unfold OMA.R_oeis_a240708_R1.H1
  intro n hn h3
  interval_cases n
  · refine ⟨3, 3, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 5, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 7, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 7, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 11, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 13, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 13, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 17, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 19, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 19, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 23, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 23, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 23, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 29, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 31, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 31, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 31, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 37, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 37, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 41, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 43, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 43, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 47, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 47, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 47, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 53, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 53, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 53, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 59, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 61, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 61, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 61, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 67, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 67, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 71, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 73, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 73, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 73, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 79, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 79, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 83, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 83, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 83, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 89, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 89, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 89, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 79, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 97, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 97, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 101, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 103, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 103, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 107, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 109, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 109, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 113, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 113, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 113, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 109, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 113, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 113, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 109, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 127, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 127, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 131, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 131, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 131, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 137, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 139, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 139, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 139, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 137, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 139, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 149, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 151, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 151, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 151, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 157, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 157, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 157, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 163, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 163, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 167, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 167, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 167, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 173, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 173, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 173, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 179, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 181, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 181, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 181, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 179, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 181, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 191, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 193, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 193, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 197, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 197, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨17, 197, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨17, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨23, 197, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨23, 199, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨31, 193, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 223, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 223, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 227, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 229, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 229, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 233, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 233, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 233, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 239, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 241, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 241, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 241, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 239, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 241, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 251, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 251, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 251, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 257, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 257, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 257, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 263, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 263, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 263, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 269, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 271, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 271, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 271, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 277, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 277, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 281, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 281, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨17, 281, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨17, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨23, 281, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨23, 283, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨31, 277, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 307, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 307, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 311, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 313, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 313, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 313, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 313, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 331, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 331, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 331, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 337, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 337, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 337, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨29, 317, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 337, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 347, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 349, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 349, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 353, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 353, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 353, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 359, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 359, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 359, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 349, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 367, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 367, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 367, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 373, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 373, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 373, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 379, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 379, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 383, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 383, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 383, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 389, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 389, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 389, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 379, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 397, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 397, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 397, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 397, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨17, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 401, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 419, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 421, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 421, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 421, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 419, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 421, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 431, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 433, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 433, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 433, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 439, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 439, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 443, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 443, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 443, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 449, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 449, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 449, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 439, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 457, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 457, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 461, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 463, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 463, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 463, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 463, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨17, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 467, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨31, 457, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 487, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 487, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 491, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 491, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 491, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 487, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 499, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 499, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 503, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 503, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 503, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 499, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 521, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 521, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨13, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨17, 521, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨17, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨19, 523, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 541, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 541, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 541, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 547, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 547, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 547, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨47, 509, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨4, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨11, 547, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 557, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 557, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 557, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 563, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 563, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 563, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 569, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 571, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 571, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 571, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 577, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨5, 577, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨7, 577, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨17, 569, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨11, 577, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
  · refine ⟨3, 587, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 587, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 587, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨3, 593, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨5, 593, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inl (by norm_num)⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
  · refine ⟨7, 593, ?_, ?_, by norm_num⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨2, by decide, Or.inr ⟨by norm_num, by norm_num⟩⟩⟩
    · unfold OMA.S_oeis_a240708.IsA240699
      exact ⟨by norm_num, ⟨6, by decide, Or.inl (by norm_num)⟩⟩
