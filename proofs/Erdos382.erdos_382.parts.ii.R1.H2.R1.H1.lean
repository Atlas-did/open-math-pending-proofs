import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

/-! Erdős 382 (ii), gaps 9 through 12: an explicit interval certificate.
Every integer in [436502026483, 436502026495] is factored into primes.
The largest prime factor is 660683, whose square is the interval's centre.
All arithmetic and primality certificates are checked by the Lean kernel. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1
  intro k _h9 h12
  refine ⟨436502026483, 436502026495, ?_, by omega⟩
  unfold Erdos382.LargestPrimeRepeated
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  have hproduct : (∏ m ∈ Finset.Icc 436502026483 436502026495, m) = 436502026483 * 436502026484 * 436502026485 * 436502026486 * 436502026487 * 436502026488 * 436502026489 * 436502026490 * 436502026491 * 436502026492 * 436502026493 * 436502026494 * 436502026495 := by decide
  rw [hproduct]
  have hmax : Nat.maxPrimeFac (436502026483 * 436502026484 * 436502026485 * 436502026486 * 436502026487 * 436502026488 * 436502026489 * 436502026490 * 436502026491 * 436502026492 * 436502026493 * 436502026494 * 436502026495) = 660683 := by
    repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
    have h0 : Nat.maxPrimeFac 436502026483 = 76493 := by
      rw [show (436502026483 : ℕ) = 193 * 29567 * 76493 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 193),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 29567),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 76493)]
      norm_num
    have h1 : Nat.maxPrimeFac 436502026484 = 53441 := by
      rw [show (436502026484 : ℕ) = 2 ^ 2 * 191 * 10691 * 53441 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 191),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 10691),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 53441)]
      norm_num
    have h2 : Nat.maxPrimeFac 436502026485 = 132137 := by
      rw [show (436502026485 : ℕ) = 3 ^ 2 * 5 * 7 * 10487 * 132137 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 5),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 7),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 10487),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 132137)]
      norm_num
    have h3 : Nat.maxPrimeFac 436502026486 = 278413 := by
      rw [show (436502026486 : ℕ) = 2 * 61 * 71 * 181 * 278413 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 61),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 71),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 181),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 278413)]
      norm_num
    have h4 : Nat.maxPrimeFac 436502026487 = 19289 := by
      rw [show (436502026487 : ℕ) = 3359 * 6737 * 19289 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3359),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 6737),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 19289)]
      norm_num
    have h5 : Nat.maxPrimeFac 436502026488 = 55057 := by
      rw [show (436502026488 : ℕ) = 2 ^ 3 * 3 * 11 * 59 * 509 * 55057 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (3 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 11),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 59),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 509),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 55057)]
      norm_num
    have h6 : Nat.maxPrimeFac 436502026489 = 660683 := by
      rw [show (436502026489 : ℕ) = 660683 ^ 2 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 660683)]
    have h7 : Nat.maxPrimeFac 436502026490 = 614333 := by
      rw [show (436502026490 : ℕ) = 2 * 5 * 41 * 1733 * 614333 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 5),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 41),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 1733),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 614333)]
      norm_num
    have h8 : Nat.maxPrimeFac 436502026491 = 73483 := by
      rw [show (436502026491 : ℕ) = 3 * 1217 * 1627 * 73483 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 1217),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 1627),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 73483)]
      norm_num
    have h9 : Nat.maxPrimeFac 436502026492 = 43177 := by
      rw [show (436502026492 : ℕ) = 2 ^ 2 * 7 * 19 * 31 * 613 * 43177 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (2 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 7),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 19),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 31),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 613),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 43177)]
      norm_num
    have h10 : Nat.maxPrimeFac 436502026493 = 3049 := by
      rw [show (436502026493 : ℕ) = 13 * 29 * 433 * 877 * 3049 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 13),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 29),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 433),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 877),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3049)]
      norm_num
    have h11 : Nat.maxPrimeFac 436502026494 = 273929 := by
      rw [show (436502026494 : ℕ) = 2 * 3 ^ 3 * 23 * 1283 * 273929 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      simp only [Nat.maxPrimeFac_pow (by norm_num : (3 : ℕ) ≠ 0)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 2),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 3),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 23),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 1283),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 273929)]
      norm_num
    have h12 : Nat.maxPrimeFac 436502026495 = 171553 := by
      rw [show (436502026495 : ℕ) = 5 * 73 * 6971 * 171553 by norm_num]
      repeat rw [Nat.maxPrimeFac_mul (by norm_num) (by norm_num)]
      rw [Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 5),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 73),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 6971),
          Nat.Prime.maxPrimeFac_eq_self (by norm_num : Nat.Prime 171553)]
      norm_num
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    norm_num
  rw [hmax]
  norm_num [Nat.dvd_iff_mod_eq_zero]
