import OMAReductions.R_oeis_a005563_R1

/-! A005563: n^2 = k! + 1 for k <= 7 only at the three known solutions. -/

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := by
  unfold OMA.R_oeis_a005563_R1.H1
  intro n k hk h
  interval_cases k
  · exfalso
    norm_num at h
    have hsplit : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases hsplit with hm | hm
    · have hle : n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsplit : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases hsplit with hm | hm
    · have hle : n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsplit : n ≤ 1 ∨ 2 ≤ n := by omega
    rcases hsplit with hm | hm
    · have hle : n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsplit : n ≤ 2 ∨ 3 ≤ n := by omega
    rcases hsplit with hm | hm
    · have hle : n ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · norm_num at h
    have hn : n = 5 := by nlinarith [Nat.zero_le n]
    subst hn
    norm_num
  · norm_num at h
    have hn : n = 11 := by nlinarith [Nat.zero_le n]
    subst hn
    norm_num
  · exfalso
    norm_num at h
    have hsplit : n ≤ 26 ∨ 27 ≤ n := by omega
    rcases hsplit with hm | hm
    · have hle : n ^ 2 ≤ 26 ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 27 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm 2
      linarith
  · norm_num at h
    have hn : n = 71 := by nlinarith [Nat.zero_le n]
    subst hn
    norm_num
