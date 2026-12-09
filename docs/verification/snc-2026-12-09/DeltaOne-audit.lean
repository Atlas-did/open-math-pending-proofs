import Mathlib

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

/-- Outdegree of a vertex. -/
def outdeg (v : V) : ℕ := (univ.filter (fun w => G.Adj v w)).card

/-- Second outdegree: vertices at directed distance exactly two. -/
def secondOutdeg (v : V) : ℕ :=
  (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)).card

/-- If a vertex has outdegree one and every outdegree is at least one, that vertex is a
Seymour vertex. -/
theorem delta_one_seymour
    (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 1) (hmin : ∀ x, 1 ≤ outdeg G x) :
    1 ≤ secondOutdeg G s := by
  have hpos : 0 < outdeg G s := by omega
  have hne_s : (univ.filter (fun w => G.Adj s w)).Nonempty := by
    have h : 0 < (univ.filter (fun w => G.Adj s w)).card := by simpa [outdeg] using hpos
    exact card_pos.mp h
  obtain ⟨a, ha⟩ := hne_s
  simp only [mem_filter, mem_univ, true_and] at ha
  have hloop : ¬ G.Adj a a := fun h => hOr a a h h
  have hne_a : (univ.filter (fun w => G.Adj a w)).Nonempty := by
    have hposa : 0 < outdeg G a := by
      have := hmin a
      omega
    exact card_pos.mp (by simpa [outdeg] using hposa)
  obtain ⟨b, hb⟩ := hne_a
  simp only [mem_filter, mem_univ, true_and] at hb
  have hbs : b ≠ s := by
    intro h
    rw [h] at hb
    exact hOr s a ha hb
  have hab : a ≠ b := by
    intro h
    rw [h] at hb
    exact hOr b b hb hb
  have hnsb : ¬ G.Adj s b := by
    intro hsb
    have hsub : ({a, b} : Finset V) ⊆ univ.filter (fun w => G.Adj s w) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hsb
    have hc := card_le_card hsub
    rw [card_pair hab] at hc
    have : outdeg G s = (univ.filter (fun w => G.Adj s w)).card := rfl
    omega
  have hmem : b ∈ univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w) := by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hbs, hnsb, ⟨a, ha, hb⟩⟩
  have hpos2 : 0 < secondOutdeg G s := card_pos.mpr ⟨b, hmem⟩
  omega

#print axioms delta_one_seymour
