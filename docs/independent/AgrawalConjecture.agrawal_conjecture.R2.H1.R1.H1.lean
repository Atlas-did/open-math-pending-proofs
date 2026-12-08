import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1

/-!
# Agrawal congruence: the finite base `r ≤ 4`

For every composite squarefree `n` and every `r ≤ 4` coprime to `n`, `n ^ 2 ≡ 1 (mod r)`.
-/

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H1_R1.H1 := by
  intro n r hn hcomp hsq hr hcop hr4
  interval_cases r
  · exact Subsingleton.elim _ _
  · have hodd : Odd n := (Nat.coprime_two_left).mp hcop.symm
    push_cast
    rw [← ZMod.natCast_mod n 2, Nat.odd_iff.mp hodd]
    norm_num
  · have hnot : ¬ 3 ∣ n := by
      have hc : Nat.Coprime 3 n := hcop.symm
      exact (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 3)).mp hc
    have hne : n % 3 ≠ 0 := fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hres : n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hres with h | h
    · push_cast; rw [← ZMod.natCast_mod n 3, h]; decide
    · push_cast; rw [← ZMod.natCast_mod n 3, h]; decide
  · have hcop2 : Nat.Coprime 2 n := Nat.Coprime.coprime_dvd_left (by norm_num : 2 ∣ 4) hcop.symm
    have hodd : Odd n := Nat.coprime_two_left.mp hcop2
    have h2 : n % 2 = 1 := Nat.odd_iff.mp hodd
    have hlt : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hres : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hres with h | h
    · push_cast; rw [← ZMod.natCast_mod n 4, h]; decide
    · push_cast; rw [← ZMod.natCast_mod n 4, h]; decide

