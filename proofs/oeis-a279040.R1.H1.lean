import OMAReductions.R_oeis_a279040_R1

-- A279040: 503222 = 2 * 251611, and 523 is the least prime p with 503222 - p prime;
-- also 251611 <= 523^2 = 273529.
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a279040_R1.H1 := by
  unfold OMA.R_oeis_a279040_R1.H1 OMA.S_oeis_a279040.T
  refine ⟨251611, 523, by norm_num, ?_, by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  intro y hy
  by_contra hlt
  push_neg at hlt
  interval_cases y <;> norm_num at hy
