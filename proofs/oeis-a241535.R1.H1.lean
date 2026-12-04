import OMAReductions.R_oeis_a241535_R1
import Mathlib

/-! A241535: every even semiprime n with 22 < n <= 600 is a sum of two semiprimes. -/

theorem OMA.solution : OMA.R_oeis_a241535_R1.H1 := by
  unfold OMA.R_oeis_a241535_R1.H1
  intro n hn hsem hev h22
  obtain ⟨p, q, hp, hq, hpq⟩ := hsem
  have h2 : ∃ r, r.Prime ∧ n = 2 * r := by
    rcases hp.eq_two_or_odd with rfl | hpodd
    · exact ⟨q, hq, hpq⟩
    · rcases hq.eq_two_or_odd with rfl | hqodd
      · exact ⟨p, hp, by rw [hpq]; ring⟩
      · exfalso
        have hm : (p*q) % 2 = 1 := by rw [Nat.mul_mod, hpodd, hqodd]
        have he : (p*q) % 2 = 0 := by rw [← hpq]; exact Nat.even_iff.mp hev
        omega
  obtain ⟨r, hr, hn2⟩ := h2
  subst hn2
  have hr300 : r ≤ 300 := by omega
  have hr11 : 11 < r := by omega
  interval_cases r
  · exfalso; norm_num at hr
  · refine ⟨4, 22, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 11, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 25, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 5, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 34, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨21, 25, ?_, ?_, by ring⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 5, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 49, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 7, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 58, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 29, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 65, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 13, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨25, 57, ?_, ?_, by ring⟩
    · exact ⟨5, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨3, 19, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 82, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 41, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 85, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 91, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 13, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨25, 93, ?_, ?_, by ring⟩
    · exact ⟨5, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨3, 31, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 118, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 59, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 119, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 133, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 19, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 142, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 71, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 143, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 13, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨21, 145, ?_, ?_, by ring⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 29, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 169, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨13, 13, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 185, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 37, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 187, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 202, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 101, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 205, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 41, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 214, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 107, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 217, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 31, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨33, 221, ?_, ?_, by ring⟩
    · exact ⟨3, 11, by norm_num, by norm_num, by ring⟩
    · exact ⟨13, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 253, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 23, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 265, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 53, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 274, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 137, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 289, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨17, 17, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 298, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 149, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 305, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 61, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨21, 305, ?_, ?_, by ring⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 61, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 319, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 29, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨25, 321, ?_, ?_, by ring⟩
    · exact ⟨5, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨3, 107, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨35, 323, ?_, ?_, by ring⟩
    · exact ⟨5, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨17, 19, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 358, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 179, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨21, 361, ?_, ?_, by ring⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨19, 19, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 382, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 191, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨33, 361, ?_, ?_, by ring⟩
    · exact ⟨3, 11, by norm_num, by norm_num, by ring⟩
    · exact ⟨19, 19, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 394, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 197, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 413, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 59, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 437, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨19, 23, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 445, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 89, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 454, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 227, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨15, 451, ?_, ?_, by ring⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 41, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 469, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 67, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 478, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 239, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 493, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨17, 29, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 505, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 101, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 517, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨11, 47, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 529, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨23, 23, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 538, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 269, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 545, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 109, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨9, 553, ?_, ?_, by ring⟩
    · exact ⟨3, 3, by norm_num, by norm_num, by ring⟩
    · exact ⟨7, 79, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · refine ⟨4, 562, ?_, ?_, by ring⟩
    · exact ⟨2, 2, by norm_num, by norm_num, by ring⟩
    · exact ⟨2, 281, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · refine ⟨21, 565, ?_, ?_, by ring⟩
    · exact ⟨3, 7, by norm_num, by norm_num, by ring⟩
    · exact ⟨5, 113, by norm_num, by norm_num, by ring⟩
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
  · exfalso; norm_num at hr
