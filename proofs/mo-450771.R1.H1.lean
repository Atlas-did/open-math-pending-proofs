import OMAReductions.R_mo_450771_R1
import Mathlib

/-! MO 450771: n! + 1 is triangular only for n = 2, for n <= 100. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_mo_450771_R1.H1 := by
  unfold OMA.R_mo_450771_R1.H1
  intro n k hn h
  interval_cases n
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4 ∨ 5 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4 ∨ 5 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · norm_num
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*6 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (6 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((6:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(6:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 7 ∨ 8 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 7^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 8^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*24 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (24 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((24:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(24:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 14 ∨ 15 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 14^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 15^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*120 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (120 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((120:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(120:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 31 ∨ 32 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 31^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 32^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*720 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (720 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((720:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(720:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 75 ∨ 76 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 75^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 76^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*5040 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (5040 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((5040:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(5040:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 200 ∨ 201 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 200^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 201^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*40320 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (40320 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((40320:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(40320:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 567 ∨ 568 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 567^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 568^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*362880 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (362880 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((362880:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(362880:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1703 ∨ 1704 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1703^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1704^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*3628800 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (3628800 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((3628800:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(3628800:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 5387 ∨ 5388 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 5387^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5388^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*39916800 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (39916800 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((39916800:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(39916800:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 17869 ∨ 17870 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 17869^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 17870^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*479001600 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (479001600 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((479001600:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(479001600:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 61903 ∨ 61904 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 61903^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 61904^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*6227020800 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (6227020800 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((6227020800:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(6227020800:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 223195 ∨ 223196 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 223195^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 223196^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*87178291200 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (87178291200 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((87178291200:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(87178291200:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 835120 ∨ 835121 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 835120^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 835121^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1307674368000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1307674368000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1307674368000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1307674368000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 3234407 ∨ 3234408 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 3234407^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3234408^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*20922789888000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (20922789888000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((20922789888000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(20922789888000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 12937631 ∨ 12937632 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 12937631^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 12937632^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*355687428096000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (355687428096000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((355687428096000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(355687428096000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 53343222 ∨ 53343223 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 53343222^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 53343223^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*6402373705728000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (6402373705728000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((6402373705728000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(6402373705728000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 226316127 ∨ 226316128 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 226316127^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 226316128^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*121645100408832000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (121645100408832000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((121645100408832000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(121645100408832000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 986489129 ∨ 986489130 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 986489129^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 986489130^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*2432902008176640000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (2432902008176640000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((2432902008176640000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(2432902008176640000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4411713506 ∨ 4411713507 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4411713506^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4411713507^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*51090942171709440000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (51090942171709440000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((51090942171709440000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(51090942171709440000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 20217011089 ∨ 20217011090 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 20217011089^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 20217011090^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1124000727777607680000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1124000727777607680000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1124000727777607680000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1124000727777607680000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 94826187428 ∨ 94826187429 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 94826187428^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 94826187429^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*25852016738884976640000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (25852016738884976640000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((25852016738884976640000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(25852016738884976640000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 454770418905 ∨ 454770418906 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 454770418905^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 454770418906^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*620448401733239439360000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (620448401733239439360000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((620448401733239439360000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(620448401733239439360000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2227910952858 ∨ 2227910952859 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2227910952858^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2227910952859^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*15511210043330985984000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (15511210043330985984000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((15511210043330985984000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(15511210043330985984000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 11139554764291 ∨ 11139554764292 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 11139554764291^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 11139554764292^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*403291461126605635584000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (403291461126605635584000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((403291461126605635584000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(403291461126605635584000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 56800807115857 ∨ 56800807115858 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 56800807115857^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 56800807115858^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*10888869450418352160768000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (10888869450418352160768000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((10888869450418352160768000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(10888869450418352160768000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 295145651506754 ∨ 295145651506755 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 295145651506754^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 295145651506755^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*304888344611713860501504000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (304888344611713860501504000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((304888344611713860501504000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(304888344611713860501504000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1561763988858019 ∨ 1561763988858020 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1561763988858019^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1561763988858020^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*8841761993739701954543616000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (8841761993739701954543616000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((8841761993739701954543616000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(8841761993739701954543616000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 8410356469848208 ∨ 8410356469848209 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 8410356469848208^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 8410356469848209^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*265252859812191058636308480000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (265252859812191058636308480000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((265252859812191058636308480000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(265252859812191058636308480000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 46065419551953811 ∨ 46065419551953812 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 46065419551953811^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 46065419551953812^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*8222838654177922817725562880000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (8222838654177922817725562880000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((8222838654177922817725562880000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(8222838654177922817725562880000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 256481401340181745 ∨ 256481401340181746 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 256481401340181745^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 256481401340181746^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*263130836933693530167218012160000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (263130836933693530167218012160000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((263130836933693530167218012160000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(263130836933693530167218012160000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1450877905086967764 ∨ 1450877905086967765 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1450877905086967764^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1450877905086967765^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*8683317618811886495518194401280000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (8683317618811886495518194401280000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((8683317618811886495518194401280000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(8683317618811886495518194401280000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 8334659018249942297 ∨ 8334659018249942298 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 8334659018249942297^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 8334659018249942298^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*295232799039604140847618609643520000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (295232799039604140847618609643520000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((295232799039604140847618609643520000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(295232799039604140847618609643520000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 48598995795353972795 ∨ 48598995795353972796 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 48598995795353972795^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 48598995795353972796^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*10333147966386144929666651337523200000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (10333147966386144929666651337523200000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((10333147966386144929666651337523200000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(10333147966386144929666651337523200000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 287515536503836883415 ∨ 287515536503836883416 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 287515536503836883415^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 287515536503836883416^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*371993326789901217467999448150835200000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (371993326789901217467999448150835200000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((371993326789901217467999448150835200000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(371993326789901217467999448150835200000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1725093219023021300492 ∨ 1725093219023021300493 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1725093219023021300492^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1725093219023021300493^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*13763753091226345046315979581580902400000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (13763753091226345046315979581580902400000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((13763753091226345046315979581580902400000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(13763753091226345046315979581580902400000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 10493332393944773937298 ∨ 10493332393944773937299 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 10493332393944773937298^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10493332393944773937299^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*523022617466601111760007224100074291200000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (523022617466601111760007224100074291200000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((523022617466601111760007224100074291200000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(523022617466601111760007224100074291200000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 64685245147041136448188 ∨ 64685245147041136448189 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 64685245147041136448188^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 64685245147041136448189^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*20397882081197443358640281739902897356800000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (20397882081197443358640281739902897356800000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((20397882081197443358640281739902897356800000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(20397882081197443358640281739902897356800000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 403959226469181598353927 ∨ 403959226469181598353928 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 403959226469181598353927^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 403959226469181598353928^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*815915283247897734345611269596115894272000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (815915283247897734345611269596115894272000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((815915283247897734345611269596115894272000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(815915283247897734345611269596115894272000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2554862474964784063330776 ∨ 2554862474964784063330777 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2554862474964784063330776^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2554862474964784063330777^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*33452526613163807108170062053440751665152000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (33452526613163807108170062053440751665152000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((33452526613163807108170062053440751665152000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(33452526613163807108170062053440751665152000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 16359101836754683423831183 ∨ 16359101836754683423831184 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 16359101836754683423831183^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 16359101836754683423831184^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1405006117752879898543142606244511569936384000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1405006117752879898543142606244511569936384000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1405006117752879898543142606244511569936384000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1405006117752879898543142606244511569936384000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 106019097062854856160463279 ∨ 106019097062854856160463280 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 106019097062854856160463279^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 106019097062854856160463280^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*60415263063373835637355132068513997507264512000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (60415263063373835637355132068513997507264512000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((60415263063373835637355132068513997507264512000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(60415263063373835637355132068513997507264512000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 695213711391677519681016314 ∨ 695213711391677519681016315 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 695213711391677519681016314^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 695213711391677519681016315^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*2658271574788448768043625811014615890319638528000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (2658271574788448768043625811014615890319638528000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((2658271574788448768043625811014615890319638528000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(2658271574788448768043625811014615890319638528000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4611526059593243819182012374 ∨ 4611526059593243819182012375 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4611526059593243819182012374^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4611526059593243819182012375^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*119622220865480194561963161495657715064383733760000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (119622220865480194561963161495657715064383733760000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((119622220865480194561963161495657715064383733760000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(119622220865480194561963161495657715064383733760000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 30935057247786718076799529360 ∨ 30935057247786718076799529361 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 30935057247786718076799529360^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 30935057247786718076799529361^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*5502622159812088949850305428800254892961651752960000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (5502622159812088949850305428800254892961651752960000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((5502622159812088949850305428800254892961651752960000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(5502622159812088949850305428800254892961651752960000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 209811766301360495454731302365 ∨ 209811766301360495454731302366 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 209811766301360495454731302365^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 209811766301360495454731302366^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*258623241511168180642964355153611979969197632389120000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (258623241511168180642964355153611979969197632389120000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((258623241511168180642964355153611979969197632389120000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(258623241511168180642964355153611979969197632389120000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1438397000862190843140086426499 ∨ 1438397000862190843140086426500 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1438397000862190843140086426499^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1438397000862190843140086426500^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*12413915592536072670862289047373375038521486354677760000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (12413915592536072670862289047373375038521486354677760000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((12413915592536072670862289047373375038521486354677760000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(12413915592536072670862289047373375038521486354677760000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 9965506747792034954069104550801 ∨ 9965506747792034954069104550802 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 9965506747792034954069104550801^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 9965506747792034954069104550802^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*608281864034267560872252163321295376887552831379210240000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (608281864034267560872252163321295376887552831379210240000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((608281864034267560872252163321295376887552831379210240000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(608281864034267560872252163321295376887552831379210240000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 69758547234544244678483731855609 ∨ 69758547234544244678483731855610 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 69758547234544244678483731855609^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 69758547234544244678483731855610^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*30414093201713378043612608166064768844377641568960512000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (30414093201713378043612608166064768844377641568960512000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((30414093201713378043612608166064768844377641568960512000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(30414093201713378043612608166064768844377641568960512000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 493267417952683171490826080741006 ∨ 493267417952683171490826080741007 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 493267417952683171490826080741006^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 493267417952683171490826080741007^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1551118753287382280224243016469303211063259720016986112000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1551118753287382280224243016469303211063259720016986112000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1551118753287382280224243016469303211063259720016986112000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1551118753287382280224243016469303211063259720016986112000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 3522633961441219376610567684448921 ∨ 3522633961441219376610567684448922 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 3522633961441219376610567684448921^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3522633961441219376610567684448922^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*80658175170943878571660636856403766975289505440883277824000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (80658175170943878571660636856403766975289505440883277824000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((80658175170943878571660636856403766975289505440883277824000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(80658175170943878571660636856403766975289505440883277824000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 25402074745334307605159622036935364 ∨ 25402074745334307605159622036935365 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 25402074745334307605159622036935364^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 25402074745334307605159622036935365^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*4274883284060025564298013753389399649690343788366813724672000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (4274883284060025564298013753389399649690343788366813724672000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((4274883284060025564298013753389399649690343788366813724672000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(4274883284060025564298013753389399649690343788366813724672000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 184929895561751195497136102263653945 ∨ 184929895561751195497136102263653946 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 184929895561751195497136102263653945^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 184929895561751195497136102263653946^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*230843697339241380472092742683027581083278564571807941132288000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (230843697339241380472092742683027581083278564571807941132288000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((230843697339241380472092742683027581083278564571807941132288000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(230843697339241380472092742683027581083278564571807941132288000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1358951646937421774497038417128141255 ∨ 1358951646937421774497038417128141256 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1358951646937421774497038417128141255^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1358951646937421774497038417128141256^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*12696403353658275925965100847566516959580321051449436762275840000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (12696403353658275925965100847566516959580321051449436762275840000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((12696403353658275925965100847566516959580321051449436762275840000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(12696403353658275925965100847566516959580321051449436762275840000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 10078255148053466869408035157357569996 ∨ 10078255148053466869408035157357569997 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 10078255148053466869408035157357569996^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 10078255148053466869408035157357569997^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*710998587804863451854045647463724949736497978881168458687447040000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (710998587804863451854045647463724949736497978881168458687447040000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((710998587804863451854045647463724949736497978881168458687447040000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(710998587804863451854045647463724949736497978881168458687447040000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 75418755641013513176755842127749682128 ∨ 75418755641013513176755842127749682129 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 75418755641013513176755842127749682128^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 75418755641013513176755842127749682129^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*40526919504877216755680601905432322134980384796226602145184481280000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (40526919504877216755680601905432322134980384796226602145184481280000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((40526919504877216755680601905432322134980384796226602145184481280000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(40526919504877216755680601905432322134980384796226602145184481280000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 569399118403793925337969421568030031121 ∨ 569399118403793925337969421568030031122 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 569399118403793925337969421568030031121^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 569399118403793925337969421568030031122^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*2350561331282878571829474910515074683828862318181142924420699914240000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (2350561331282878571829474910515074683828862318181142924420699914240000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((2350561331282878571829474910515074683828862318181142924420699914240000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(2350561331282878571829474910515074683828862318181142924420699914240000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4336414492442232922788625959388850167743 ∨ 4336414492442232922788625959388850167744 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4336414492442232922788625959388850167743^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4336414492442232922788625959388850167744^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*138683118545689835737939019720389406345902876772687432540821294940160000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (138683118545689835737939019720389406345902876772687432540821294940160000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((138683118545689835737939019720389406345902876772687432540821294940160000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(138683118545689835737939019720389406345902876772687432540821294940160000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 33308631739618466139722714855602428955015 ∨ 33308631739618466139722714855602428955016 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 33308631739618466139722714855602428955015^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 33308631739618466139722714855602428955016^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*8320987112741390144276341183223364380754172606361245952449277696409600000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (8320987112741390144276341183223364380754172606361245952449277696409600000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((8320987112741390144276341183223364380754172606361245952449277696409600000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(8320987112741390144276341183223364380754172606361245952449277696409600000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 258007552024996200796451724427683382739547 ∨ 258007552024996200796451724427683382739548 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 258007552024996200796451724427683382739547^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 258007552024996200796451724427683382739548^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*507580213877224798800856812176625227226004528988036003099405939480985600000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (507580213877224798800856812176625227226004528988036003099405939480985600000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((507580213877224798800856812176625227226004528988036003099405939480985600000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(507580213877224798800856812176625227226004528988036003099405939480985600000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2015103399584695849908837670645104149591086 ∨ 2015103399584695849908837670645104149591087 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2015103399584695849908837670645104149591086^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2015103399584695849908837670645104149591087^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*31469973260387937525653122354950764088012280797258232192163168247821107200000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (31469973260387937525653122354950764088012280797258232192163168247821107200000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((31469973260387937525653122354950764088012280797258232192163168247821107200000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(31469973260387937525653122354950764088012280797258232192163168247821107200000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 15866940035277863877997184682273568520809651 ∨ 15866940035277863877997184682273568520809652 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 15866940035277863877997184682273568520809651^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 15866940035277863877997184682273568520809652^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1982608315404440064116146708361898137544773690227268628106279599612729753600000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 125939932202758948892468761658996392939834254 ∨ 125939932202758948892468761658996392939834255 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 125939932202758948892468761658996392939834254^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 125939932202758948892468761658996392939834255^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(126886932185884164103433389335161480802865516174545192198801894375214704230400000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1007519457622071591139750093271971143518674037 ∨ 1007519457622071591139750093271971143518674038 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1007519457622071591139750093271971143518674037^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1007519457622071591139750093271971143518674038^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(8247650592082470666723170306785496252186258551345437492922123134388955774976000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 8122881553775098925302806524272261807379917580 ∨ 8122881553775098925302806524272261807379917581 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 8122881553775098925302806524272261807379917580^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 8122881553775098925302806524272261807379917581^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(544344939077443064003729240247842752644293064388798874532860126869671081148416000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 65990601699177925528970878557293289624029355649 ∨ 65990601699177925528970878557293289624029355650 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 65990601699177925528970878557293289624029355649^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 65990601699177925528970878557293289624029355650^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(36471110918188685288249859096605464427167635314049524593701628500267962436943872000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 540156354535896839620268032668419223994817115148 ∨ 540156354535896839620268032668419223994817115149 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 540156354535896839620268032668419223994817115148^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 540156354535896839620268032668419223994817115149^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(2480035542436830599600990418569171581047399201355367672371710738018221445712183296000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4454243408200167589580440850105752554328832074314 ∨ 4454243408200167589580440850105752554328832074315 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4454243408200167589580440850105752554328832074314^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4454243408200167589580440850105752554328832074315^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(171122452428141311372468338881272839092270544893520369393648040923257279754140647424000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 36999724585801047432365705460308401688530214399475 ∨ 36999724585801047432365705460308401688530214399476 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 36999724585801047432365705460308401688530214399475^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 36999724585801047432365705460308401688530214399476^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(11978571669969891796072783721689098736458938142546425857555362864628009582789845319680000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 309561905537097917587934627641306466422881921165217 ∨ 309561905537097917587934627641306466422881921165218 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 309561905537097917587934627641306466422881921165217^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 309561905537097917587934627641306466422881921165218^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(850478588567862317521167644239926010288584608120796235886430763388588680378079017697280000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2608414980125458975119365630901530568170590710435605 ∨ 2608414980125458975119365630901530568170590710435606 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2608414980125458975119365630901530568170590710435605^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2608414980125458975119365630901530568170590710435606^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(61234458376886086861524070385274672740778091784697328983823014963978384987221689274204160000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 22133135047143427550360348904168393101865727935726001 ∨ 22133135047143427550360348904168393101865727935726002 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 22133135047143427550360348904168393101865727935726001^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 22133135047143427550360348904168393101865727935726002^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(4470115461512684340891257138125051110076800700282905015819080092370422104067183317016903680000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 189105588738412156762595359821447224225762918807927086 ∨ 189105588738412156762595359821447224225762918807927087 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 189105588738412156762595359821447224225762918807927086^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 189105588738412156762595359821447224225762918807927087^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(330788544151938641225953028221253782145683251820934971170611926835411235700971565459250872320000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1626747784143414510342758980513594151166542787430632833 ∨ 1626747784143414510342758980513594151166542787430632834 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1626747784143414510342758980513594151166542787430632833^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1626747784143414510342758980513594151166542787430632834^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(24809140811395398091946477116594033660926243886570122837795894512655842677572867409443815424000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 14088049066182413915349808382625029048473456180414636985 ∨ 14088049066182413915349808382625029048473456180414636986 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 14088049066182413915349808382625029048473456180414636985^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 14088049066182413915349808382625029048473456180414636986^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1885494701666050254987932260861146558230394535379329335672487982961844043495537923117729972224000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 122816764382263393187017027724477402357711467100560942427 ∨ 122816764382263393187017027724477402357711467100560942428 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 122816764382263393187017027724477402357711467100560942427^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 122816764382263393187017027724477402357711467100560942428^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(145183092028285869634070784086308284983740379224208358846781574688061991349156420080065207861248000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 1077712733629090492371871895243619650475110437321461398199 ∨ 1077712733629090492371871895243619650475110437321461398200 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 1077712733629090492371871895243619650475110437321461398199^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 1077712733629090492371871895243619650475110437321461398200^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(11324281178206297831457521158732046228731749579488251990048962825668835325234200766245086213177344000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 9518101146008608299762025620263963148868996494825988398288 ∨ 9518101146008608299762025620263963148868996494825988398289 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 9518101146008608299762025620263963148868996494825988398288^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 9518101146008608299762025620263963148868996494825988398289^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(894618213078297528685144171539831652069808216779571907213868063227837990693501860533361810841010176000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 84598733469398820719607588445564231676710898372949584200488 ∨ 84598733469398820719607588445564231676710898372949584200489 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 84598733469398820719607588445564231676710898372949584200488^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 84598733469398820719607588445564231676710898372949584200489^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(71569457046263802294811533723186532165584657342365752577109445058227039255480148842668944867280814080000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 756674075391849551079800242332903554322665461670042513055310 ∨ 756674075391849551079800242332903554322665461670042513055311 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 756674075391849551079800242332903554322665461670042513055310^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 756674075391849551079800242332903554322665461670042513055311^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(5797126020747367985879734231578109105412357244731625958745865049716390179693892056256184534249745940480000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 6810066678526645959718202180996131988903989155030382617497796 ∨ 6810066678526645959718202180996131988903989155030382617497797 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 6810066678526645959718202180996131988903989155030382617497796^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 6810066678526645959718202180996131988903989155030382617497797^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(475364333701284174842138206989404946643813294067993328617160934076743994734899148613007131808479167119360000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 61667776590455029950325784914597211091566617241219216059001072 ∨ 61667776590455029950325784914597211091566617241219216059001073 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 61667776590455029950325784914597211091566617241219216059001072^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 61667776590455029950325784914597211091566617241219216059001073^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(39455239697206586511897471180120610571436503407643446275224357528369751562996629334879591940103770870906880000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 561820182600850226962974048340174666855876016362853699004681403 ∨ 561820182600850226962974048340174666855876016362853699004681404 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 561820182600850226962974048340174666855876016362853699004681403^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 561820182600850226962974048340174666855876016362853699004681404^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(3314240134565353266999387579130131288000666286242049487118846032383059131291716864129885722968716753156177920000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 5149167027444616321706805740360086451573615872593951345443928225 ∨ 5149167027444616321706805740360086451573615872593951345443928226 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 5149167027444616321706805740360086451573615872593951345443928225^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 5149167027444616321706805740360086451573615872593951345443928226^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(281710411438055027694947944226061159480056634330574206405101912752560026159795933451040286452340924018275123200000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 47472974327552304962704370147823510314141325919432651512532202305 ∨ 47472974327552304962704370147823510314141325919432651512532202306 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 47472974327552304962704370147823510314141325919432651512532202305^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 47472974327552304962704370147823510314141325919432651512532202306^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(24227095383672732381765523203441259715284870552429381750838764496720162249742450276789464634901319465571660595200000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 440246252760181774899298693789313677237454729039471501779566238607 ∨ 440246252760181774899298693789313677237454729039471501779566238608 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 440246252760181774899298693789313677237454729039471501779566238607^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 440246252760181774899298693789313677237454729039471501779566238608^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(2107757298379527717213600518699389595229783738061356212322972511214654115727593174080683423236414793504734471782400000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 4106343676196163410662162519140361468607661122871290646246286010532 ∨ 4106343676196163410662162519140361468607661122871290646246286010533 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 4106343676196163410662162519140361468607661122871290646246286010532^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 4106343676196163410662162519140361468607661122871290646246286010533^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(185482642257398439114796845645546284380220968949399346684421580986889562184028199319100141244804501828416633516851200000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 38520918188163525561785189196734381762919687277068328848099095391293 ∨ 38520918188163525561785189196734381762919687277068328848099095391294 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 38520918188163525561785189196734381762919687277068328848099095391293^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 38520918188163525561785189196734381762919687277068328848099095391294^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(16507955160908461081216919262453619309839666236496541854913520707833171034378509739399912570787600662729080382999756800000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 363405615376630756665502577929622716402797204597238480758225409415191 ∨ 363405615376630756665502577929622716402797204597238480758225409415192 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 363405615376630756665502577929622716402797204597238480758225409415191^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 363405615376630756665502577929622716402797204597238480758225409415192^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1485715964481761497309522733620825737885569961284688766942216863704985393094065876545992131370884059645617234469978112000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 3447568377255785767901936453732796058487640521996199698375575126546632 ∨ 3447568377255785767901936453732796058487640521996199698375575126546633 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 3447568377255785767901936453732796058487640521996199698375575126546632^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3447568377255785767901936453732796058487640521996199698375575126546633^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(135200152767840296255166568759495142147586866476906677791741734597153670771559994765685283954750449427751168336768008192000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 32887706246296994831125084966897726398563478945309027905271574403828968 ∨ 32887706246296994831125084966897726398563478945309027905271574403828969 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 32887706246296994831125084966897726398563478945309027905271574403828968^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 32887706246296994831125084966897726398563478945309027905271574403828969^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(12438414054641307255475324325873553077577991715875414356840239582938137710983519518443046123837041347353107486982656753664000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 315447796690879516505621881536218700947059749749956366957897219849726770 ∨ 315447796690879516505621881536218700947059749749956366957897219849726771 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 315447796690879516505621881536218700947059749749956366957897219849726770^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 315447796690879516505621881536218700947059749749956366957897219849726771^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(1156772507081641574759205162306240436214753229576413535186142281213246807121467315215203289516844845303838996289387078090752000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 3042068384611551200043576408336122578120327258437901051074954455763640838 ∨ 3042068384611551200043576408336122578120327258437901051074954455763640839 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 3042068384611551200043576408336122578120327258437901051074954455763640838^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 3042068384611551200043576408336122578120327258437901051074954455763640839^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(108736615665674308027365285256786601004186803580182872307497374434045199869417927630229109214583415458560865651202385340530688000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 29493947265928893706575552164163285656970392273156968227117027604149658247 ∨ 29493947265928893706575552164163285656970392273156968227117027604149658248 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 29493947265928893706575552164163285656970392273156968227117027604149658247^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 29493947265928893706575552164163285656970392273156968227117027604149658248^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(10329978488239059262599702099394727095397746340117372869212250571234293987594703124871765375385424468563282236864226607350415360000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 287471438417649543893759760718371359962274165923422883874260888631891805587 ∨ 287471438417649543893759760718371359962274165923422883874260888631891805588 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 287471438417649543893759760718371359962274165923422883874260888631891805587^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 287471438417649543893759760718371359962274165923422883874260888631891805588^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(991677934870949689209571401541893801158183648651267795444376054838492222809091499987689476037000748982075094738965754305639874560000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2816633358988634415778862831367620439924879230942809270743494765656111792383 ∨ 2816633358988634415778862831367620439924879230942809270743494765656111792384 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2816633358988634415778862831367620439924879230942809270743494765656111792383^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2816633358988634415778862831367620439924879230942809270743494765656111792384^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(96192759682482119853328425949563698712343813919172976158104477319333745612481875498805879175589072651261284189679678167647067832320000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 27740621432474380652699474295483655884121790361412744104462279717744472349159 ∨ 27740621432474380652699474295483655884121790361412744104462279717744472349160 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 27740621432474380652699474295483655884121790361412744104462279717744472349159^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 27740621432474380652699474295483655884121790361412744104462279717744472349160^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(9426890448883247745626185743057242473809693764078951663494238777294707070023223798882976159207729119823605850588608460429412647567360000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 274618141409241173906153467706220096153700894771546177069187092770426227245361 ∨ 274618141409241173906153467706220096153700894771546177069187092770426227245362 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 274618141409241173906153467706220096153700894771546177069187092770426227245361^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 274618141409241173906153467706220096153700894771546177069187092770426227245362^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(933262154439441526816992388562667004907159682643816214685929638952175999932299156089414639761565182862536979208272237582511852109168640000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 2732416007037642175460751898443976215306105910330004392896546164043969189698484 ∨ 2732416007037642175460751898443976215306105910330004392896546164043969189698485 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 2732416007037642175460751898443976215306105910330004392896546164043969189698484^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 2732416007037642175460751898443976215306105910330004392896546164043969189698485^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
  · exfalso
    norm_num at h
    have hsq : (2*k+1)^2 = 8*93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 + 9 := by
      have heven : Even (k * (k + 1)) := Nat.even_mul_succ_self k
      have hdiv : k * (k + 1) / 2 * 2 = k * (k + 1) := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
      have h2 : 2 * (93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 + 1) = k * (k + 1) := by linarith
      have h2z : (2:ℤ) * ((93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000:ℤ) + 1) = (k:ℤ) * ((k:ℤ) + 1) := by exact_mod_cast h2
      have hgz : ((2*(k:ℤ)+1))^2 = 8*(93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000:ℤ) + 9 := by nlinarith [h2z]
      exact_mod_cast hgz
    have hsplit : 2*k+1 ≤ 27324160070376421754607518984439762153061059103300043928965461640439691896984844 ∨ 27324160070376421754607518984439762153061059103300043928965461640439691896984845 ≤ 2*k+1 := by omega
    rcases hsplit with hm | hm
    · have hle : (2*k+1)^2 ≤ 27324160070376421754607518984439762153061059103300043928965461640439691896984844^2 := Nat.pow_le_pow_left hm 2
      linarith
    · have hle : 27324160070376421754607518984439762153061059103300043928965461640439691896984845^2 ≤ (2*k+1)^2 := Nat.pow_le_pow_left hm 2
      linarith
