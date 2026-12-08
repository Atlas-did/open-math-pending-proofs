import OMAStatements.S_mo_457782

/-!
# Langlands dual of a split torus (mo-457782)

For a split torus with cocharacter lattice `L`, the dual torus is the group algebra `k[L]`;
its characters are the counit-one grouplike elements, and these are exactly the monomials
`single l 1`. This file proves the canonical equivalence and its two structural equations.
-/

open AddMonoidAlgebra
open OMA.S_mo_457782

theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  classical
  intro k L _ _ _ _
  have hcoeff : ∀ (l i : L), (AddMonoidAlgebra.single l (1 : k)).coeff i = if i = l then 1 else 0 := by
    intro l i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : i = l
    · subst h; simp
    · have h' : ¬ l = i := fun hh => h hh.symm
      simp [h, h']
  let toFun : L → Characters k L := fun l =>
    ⟨AddMonoidAlgebra.single l (1 : k), by
      rw [AddMonoidAlgebra.coeff_single]
      simp [Finsupp.sum_single_index], by
      intro i j
      rw [hcoeff, hcoeff]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = l <;> simp [hi]
      · by_cases hi : i = l
        · by_cases hj : j = l
          · exact absurd (hi.trans hj.symm) hij
          · have hjl : ¬ l = j := fun h => hj h.symm
            simp [hi, hj, hjl, hij]
        · simp [hi, hij]⟩
  have hinj : Function.Injective toFun := by
    intro a b h
    have h' : (AddMonoidAlgebra.single a (1 : k)) = (AddMonoidAlgebra.single b (1 : k)) := by
      simpa [toFun] using congrArg Subtype.val h
    have hc : (AddMonoidAlgebra.single a (1 : k)).coeff a = (AddMonoidAlgebra.single b (1 : k)).coeff a := by rw [h']
    rw [hcoeff, hcoeff] at hc
    by_cases hab : a = b
    · exact hab
    · simp [hab] at hc
  have hsurj : Function.Surjective toFun := by
    intro f
    obtain ⟨g, hsum, hmul⟩ := f
    have hidem : ∀ i, g.coeff i * g.coeff i = g.coeff i := by
      intro i
      simpa using hmul i i
    have h01 : ∀ i, g.coeff i = 0 ∨ g.coeff i = 1 := by
      intro i
      have h : g.coeff i * (g.coeff i - 1) = 0 := by
        have hh : g.coeff i * (g.coeff i - 1) = g.coeff i * g.coeff i - g.coeff i * 1 := by ring
        rw [hh, hidem i, mul_one, sub_self]
      rcases mul_eq_zero.mp h with h1 | h1
      · exact Or.inl h1
      · right
        linear_combination h1
    have hne : ∃ i, g.coeff i ≠ 0 := by
      by_contra h
      have hall : ∀ i ∈ g.coeff.support, g.coeff i = 0 := by
        intro i _
        by_contra hi
        exact h ⟨i, hi⟩
      have hzero : g.coeff.sum (fun _ c => c) = 0 := by
        simp only [Finsupp.sum]
        exact Finset.sum_eq_zero (fun i hi => hall i hi)
      rw [hsum] at hzero
      exact one_ne_zero hzero
    obtain ⟨l, hl⟩ := hne
    have hl1 : g.coeff l = 1 := (h01 l).resolve_left hl
    have hsingle : g = AddMonoidAlgebra.single l (1 : k) := by
      rw [← AddMonoidAlgebra.coeff_inj]
      ext i
      rw [hcoeff]
      by_cases hi : i = l
      · subst hi; simp [hl1]
      · have hmul' : g.coeff i * g.coeff l = 0 := by
          have := hmul i l
          rwa [if_neg hi] at this
        rw [hl1, mul_one] at hmul'
        simp [hi, hmul']
    refine ⟨l, ?_⟩
    apply Subtype.ext
    exact hsingle.symm
  let e : L ≃ Characters k L := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  have happ : ∀ l, e l = toFun l := fun l => Equiv.ofBijective_apply toFun ⟨hinj, hsurj⟩ l
  refine ⟨e, ?_, ?_⟩
  · intro l
    show (e l).1 = AddMonoidAlgebra.single l 1
    rw [happ l]
  · intro i j
    show (e (i + j)).1 = (e i).1 * (e j).1
    rw [happ (i+j), happ i, happ j]
    change AddMonoidAlgebra.single (i + j) (1 : k) = AddMonoidAlgebra.single i (1 : k) * AddMonoidAlgebra.single j (1 : k)
    simpa using (AddMonoidAlgebra.single_mul_single i j (1 : k) (1 : k)).symm
