import OMAReductions.R_mo_258197_R1

/-! MO 258197: rows 2..100 of the odd-number triangle contain at least two primes. -/

theorem OMA.solution : OMA.R_mo_258197_R1.H1 := by
  unfold OMA.R_mo_258197_R1.H1
  intro n h2 h100
  interval_cases n
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 1, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨4, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 7, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨4, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨14, ?_, 17, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 11, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨4, ?_, 7, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 20, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨4, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 10, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 12, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 14, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 13, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 7, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 20, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 18, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 14, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 15, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 2, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 4, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 10, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨5, ?_, 10, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨6, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨4, ?_, 10, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 7, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 8, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨1, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 6, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨3, ?_, 5, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨2, ?_, 7, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨8, ?_, 9, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
  · refine Finset.one_lt_card.mpr ⟨0, ?_, 3, ?_, by norm_num⟩
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
    · simp only [Finset.mem_filter, Finset.mem_range]; norm_num
