import OMAReductions.R_oeis_a108068_R1

/-! A108068: a(720) = 6, witnessed by the six factorizations of 720 as i! * j!. -/

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  unfold OMA.R_oeis_a108068_R1.H1
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108068.a
  have hbound : ∀ i j : ℕ, Nat.factorial i * Nat.factorial j = 720 → i < 7 ∧ j < 7 := by
    intro i j he
    have hmain : ∀ a b : ℕ, Nat.factorial a * Nat.factorial b = 720 → a < 7 := by
      intro a b hab
      by_contra h
      have ha7 : 7 ≤ a := by omega
      have h7 : Nat.factorial 7 ≤ Nat.factorial a := Nat.factorial_le ha7
      norm_num at h7
      have hpos : 1 ≤ Nat.factorial b := Nat.factorial_pos b
      have hle : Nat.factorial a ≤ Nat.factorial a * Nat.factorial b := by
        calc Nat.factorial a = Nat.factorial a * 1 := (Nat.mul_one _).symm
          _ ≤ Nat.factorial a * Nat.factorial b := Nat.mul_le_mul_left _ hpos
      omega
    exact ⟨hmain i j he, by rw [Nat.mul_comm] at he; exact hmain j i he⟩
  have hfilter : (Finset.range 721 ×ˢ Finset.range 721).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)
      = (Finset.range 7 ×ˢ Finset.range 7).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, he⟩
      exact ⟨hbound p.1 p.2 he, he⟩
    · rintro ⟨⟨h1, h2⟩, he⟩
      exact ⟨⟨by omega, by omega⟩, he⟩
  change ((Finset.range (720 + 1) ×ˢ Finset.range (720 + 1)).filter (fun p => Nat.factorial p.1 * Nat.factorial p.2 = 720)).card = 6
  rw [show (720 + 1) = 721 by norm_num]
  rw [hfilter]
  decide
