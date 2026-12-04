import OMAReductions.R_oeis_a083396_R1
import Mathlib

/-! A083396: for every k <= 150 an explicit n with n and n + 2k brilliant. -/

theorem OMA.solution : OMA.R_oeis_a083396_R1.H1 := by
  unfold OMA.R_oeis_a083396_R1.H1
  intro k hk150 hk1
  have h1 : 1 ≤ k := hk1
  interval_cases k
  · refine ⟨4, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 2, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨6, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨4, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 2, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 5, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨6, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨4, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 2, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨2, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨289, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨253, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨247, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨253, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨341, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨323, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨437, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨319, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨187, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨299, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨649, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨253, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨377, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨247, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨391, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨299, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨187, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨377, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨253, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨187, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨391, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨323, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨533, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨187, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨169, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨319, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨319, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨187, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨473, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨323, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 43, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨247, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨391, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨143, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨289, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨323, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨209, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 37, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨253, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨23, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨15, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨121, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 37, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨35, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨9, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨49, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨25, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨221, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨21, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩
  · refine ⟨289, ?_, ?_⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨17, 17, by norm_num, by norm_num, by norm_num, by decide⟩
    · unfold OMA.S_oeis_a083396.IsBrilliant
      exact ⟨19, 31, by norm_num, by norm_num, by norm_num, by decide⟩
