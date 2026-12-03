import OMAReductions.R_oeis_a261176_R1

-- A261176: layouts attaining the listed minimal costs for n = 1..6.
theorem OMA.solution : OMA.R_oeis_a261176_R1.H1 := by
  unfold OMA.R_oeis_a261176_R1.H1
  intro n h1 h6
  interval_cases n
  · refine ⟨fun p => (![1] : Fin (1 * 1) → ℕ) ⟨p.1.val * 1 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
  · refine ⟨fun p => (![1, 2, 3, 4] : Fin (2 * 2) → ℕ) ⟨p.1.val * 2 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
  · refine ⟨fun p => (![3, 9, 7, 8, 6, 5, 4, 2, 1] : Fin (3 * 3) → ℕ) ⟨p.1.val * 3 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
  · refine ⟨fun p => (![13, 2, 14, 7, 8, 16, 10, 5, 4, 12, 6, 15, 1, 9, 3, 11] : Fin (4 * 4) → ℕ) ⟨p.1.val * 4 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
  · refine ⟨fun p => (![11, 13, 19, 17, 23, 22, 4, 16, 14, 7, 2, 8, 24, 6, 21, 10, 20, 12, 18, 9, 5, 25, 15, 3, 1] : Fin (5 * 5) → ℕ) ⟨p.1.val * 5 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
  · refine ⟨fun p => (![29, 17, 34, 4, 16, 13, 7, 14, 28, 8, 32, 26, 35, 21, 20, 12, 24, 2, 5, 10, 30, 36, 6, 22, 25, 15, 27, 18, 33, 11, 31, 23, 3, 9, 1, 19] : Fin (6 * 6) → ℕ) ⟨p.1.val * 6 + p.2.val, by omega⟩, ?_, ?_, ?_⟩
    · decide
    · intro p
      fin_cases p <;> simp
    · decide
