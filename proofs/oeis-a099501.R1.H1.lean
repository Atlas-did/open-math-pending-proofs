import OMAReductions.R_oeis_a099501_R1

-- A099501: for n <= 30, an explicit subset of {n^2+1, ..., (n+1)^2-1} with product twice a square.
theorem OMA.solution : OMA.R_oeis_a099501_R1.H1 := by
  unfold OMA.R_oeis_a099501_R1.H1
  intro n h30 h1
  interval_cases n
  · refine ⟨({2} : Finset ℕ), by simp, ?_, by simp, 1, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({8} : Finset ℕ), by simp, ?_, by simp, 2, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({10, 12, 15} : Finset ℕ), by simp, ?_, by simp, 30, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({18} : Finset ℕ), by simp, ?_, by simp, 3, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({32} : Finset ℕ), by simp, ?_, by simp, 4, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({40, 45} : Finset ℕ), by simp, ?_, by simp, 30, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({50} : Finset ℕ), by simp, ?_, by simp, 5, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({72} : Finset ℕ), by simp, ?_, by simp, 6, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({98} : Finset ℕ), by simp, ?_, by simp, 7, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({104, 117} : Finset ℕ), by simp, ?_, by simp, 78, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({128} : Finset ℕ), by simp, ?_, by simp, 8, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({162} : Finset ℕ), by simp, ?_, by simp, 9, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({171, 180, 190} : Finset ℕ), by simp, ?_, by simp, 1710, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({200} : Finset ℕ), by simp, ?_, by simp, 10, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({242} : Finset ℕ), by simp, ?_, by simp, 11, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({288} : Finset ℕ), by simp, ?_, by simp, 12, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({294, 300} : Finset ℕ), by simp, ?_, by simp, 210, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({338} : Finset ℕ), by simp, ?_, by simp, 13, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({392} : Finset ℕ), by simp, ?_, by simp, 14, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({406, 420, 435} : Finset ℕ), by simp, ?_, by simp, 6090, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({450} : Finset ℕ), by simp, ?_, by simp, 15, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({512} : Finset ℕ), by simp, ?_, by simp, 16, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({539, 550} : Finset ℕ), by simp, ?_, by simp, 385, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({578} : Finset ℕ), by simp, ?_, by simp, 17, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({648} : Finset ℕ), by simp, ?_, by simp, 18, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({722} : Finset ℕ), by simp, ?_, by simp, 19, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({735, 750} : Finset ℕ), by simp, ?_, by simp, 525, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
  · refine ⟨({800} : Finset ℕ), by simp, ?_, by simp, 20, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({882} : Finset ℕ), by simp, ?_, by simp, 21, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl <;> norm_num
    · norm_num
  · refine ⟨({931, 950} : Finset ℕ), by simp, ?_, by simp, 665, ?_⟩
    · intro x hx
      simp at hx ⊢
      rcases hx with rfl | rfl <;> norm_num
    · norm_num
