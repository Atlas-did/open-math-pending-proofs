import OMAReductions.R_oeis_a216539_R1

-- A216539: 37 is prime and admits no 3-term prime AP ending at it.
theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  unfold OMA.R_oeis_a216539_R1.H1 OMA.S_oeis_a216539.NoAPPrimes OMA.S_oeis_a216539.HasAP
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  have hp2 := h 2 (by norm_num)
  have hle : 2 ≤ 37 - d * 2 := hp2.two_le
  have hd17 : d ≤ 17 := by omega
  interval_cases d
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 2 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 2 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 2 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
  · exact absurd (h 1 (by norm_num)) (by norm_num)
