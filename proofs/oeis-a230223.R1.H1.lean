import OMAReductions.R_oeis_a230223_R1
import Mathlib

/-! A230223: every even n with 35 < n <= 300 is a sum of four terms of the sequence. -/

theorem OMA.solution : OMA.R_oeis_a230223_R1.H1 := by
  unfold OMA.R_oeis_a230223_R1.H1
  intro n hn h35 hev
  interval_cases n
  · refine ⟨7, 7, 11, 11, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 17, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 19, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 17, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 19, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 17, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 17, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 19, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 31, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 19, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 31, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 31, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 31, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 31, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 31, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 37, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 31, 31, 37, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 47, 47, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 59, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 19, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨11, 17, 19, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 37, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨11, 11, 17, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 17, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 19, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 31, 37, 79, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 19, 37, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 19, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 59, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 17, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 79, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 59, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 31, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 79, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 59, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 47, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 19, 37, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 47, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 59, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 31, 31, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 107, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 59, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 107, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 59, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 19, 59, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 107, 107, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 59, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 19, 59, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 79, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨11, 19, 59, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 79, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 7, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 107, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 11, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 107, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 11, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 17, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 19, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 17, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 19, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 31, 79, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 17, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 107, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 31, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 131, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 107, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 37, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 107, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 37, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 131, 131, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 17, 107, 157, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 47, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 19, 37, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 47, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 7, 131, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 31, 31, 229, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
  · exfalso; obtain ⟨k, hk⟩ := hev; omega
  · refine ⟨7, 11, 131, 151, ?_, ?_, ?_, ?_, by norm_num⟩ <;> (unfold OMA.S_oeis_a230223.IsTerm; repeat' constructor <;> norm_num)
