import Mathlib

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def outdeg (v : V) : ℕ := (univ.filter (fun w => G.Adj v w)).card

def secondOutdeg (v : V) : ℕ :=
  (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)).card

theorem delta_two_seymour
    (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 2) (hmin : ∀ x, 2 ≤ outdeg G x) :
    2 ≤ secondOutdeg G s := by
  by_contra hcon
  have hB : secondOutdeg G s ≤ 1 := by omega
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 2 := by simpa [A, outdeg] using hs
  have hBcard : B.card = secondOutdeg G s := rfl
  obtain ⟨a1, a2, h12, hAeq⟩ := Finset.card_eq_two.mp hAcard
  have ha1 : a1 ∈ A := by rw [hAeq]; simp
  have ha2 : a2 ∈ A := by rw [hAeq]; simp
  have hs_a1 : G.Adj s a1 := by simpa [A] using ha1
  have hs_a2 : G.Adj s a2 := by simpa [A] using ha2
  have incl : ∀ a ∈ A, univ.filter (fun x => G.Adj a x) ⊆ (A.erase a) ∪ B := by
    intro a ha x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hax : G.Adj a x := hx
    have has : G.Adj s a := by simpa [A] using ha
    have hxne_s : x ≠ s := by
      intro h
      rw [h] at hax
      exact hOr s a has hax
    by_cases hxs : G.Adj s x
    · rw [mem_union]
      refine Or.inl ?_
      refine mem_erase.mpr ⟨?_, ?_⟩
      · intro h
        rw [h] at hax
        exact hOr a a hax hax
      · change x ∈ univ.filter (fun w => G.Adj s w)
        simp only [mem_filter, mem_univ, true_and]
        exact hxs
    · rw [mem_union]
      refine Or.inr ?_
      change x ∈ univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hxne_s, hxs, ⟨a, has, hax⟩⟩
  have hbound : ∀ a ∈ A, outdeg G a ≤ 1 + B.card := by
    intro a ha
    have hsub := incl a ha
    have hc := card_le_card hsub
    have herase : (A.erase a).card = 1 := by rw [card_erase_of_mem ha, hAcard]
    have hu : ((A.erase a) ∪ B).card ≤ 1 + B.card := by
      calc ((A.erase a) ∪ B).card ≤ (A.erase a).card + B.card := card_union_le _ _
        _ = 1 + B.card := by rw [herase]
    have hle : (univ.filter (fun x => G.Adj a x)).card ≤ 1 + B.card := le_trans hc hu
    exact by simpa [outdeg] using hle
  by_cases hB0 : B.card = 0
  · have hbnd := hbound a1 ha1
    have hbnd1 : outdeg G a1 ≤ 1 := by
      rw [hB0] at hbnd
      simpa using hbnd
    have hmin1 := hmin a1
    omega
  · have hB1 : B.card = 1 := by
      have hb : B.card ≤ 1 := by omega
      omega
    have hdisj : ∀ a ∈ A, Disjoint (A.erase a) B := by
      intro a ha
      rw [disjoint_left]
      intro x hx hxB
      have hxA : x ∈ A := (mem_erase.mp hx).2
      have hsx : G.Adj s x := by simpa [A] using hxA
      have hnot : ¬ G.Adj s x := (mem_filter.mp hxB).2.2.1
      exact hnot hsx
    have heq : ∀ a ∈ A, univ.filter (fun x => G.Adj a x) = (A.erase a) ∪ B := by
      intro a ha
      have hsub := incl a ha
      have herase : (A.erase a).card = 1 := by rw [card_erase_of_mem ha, hAcard]
      have hcardR : ((A.erase a) ∪ B).card = 2 := by
        rw [card_union_of_disjoint (hdisj a ha), herase, hB1]
      have hge : 2 ≤ (univ.filter (fun x => G.Adj a x)).card := by
        have := hmin a
        simpa [outdeg] using this
      have hle2 : ((A.erase a) ∪ B).card ≤ (univ.filter (fun x => G.Adj a x)).card := by
        rw [hcardR]
        exact hge
      exact Finset.eq_of_subset_of_card_le hsub hle2
    have hA2 : a2 ∈ (A.erase a1) ∪ B := by
      rw [mem_union]
      exact Or.inl (mem_erase.mpr ⟨Ne.symm h12, ha2⟩)
    have hA1 : a1 ∈ (A.erase a2) ∪ B := by
      rw [mem_union]
      exact Or.inl (mem_erase.mpr ⟨h12, ha1⟩)
    have hadj12 : G.Adj a1 a2 := by
      have h := heq a1 ha1
      rw [← h] at hA2
      simpa using hA2
    have hadj21 : G.Adj a2 a1 := by
      have h := heq a2 ha2
      rw [← h] at hA1
      simpa using hA1
    exact hOr a1 a2 hadj12 hadj21

#print axioms delta_two_seymour
