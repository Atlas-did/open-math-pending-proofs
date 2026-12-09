import Mathlib

open Finset

namespace SNC.DeltaFour

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def outdeg (v : V) : ℕ := (univ.filter (fun w => G.Adj v w)).card

def secondOutdeg (v : V) : ℕ :=
  (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)).card

theorem delta_four_bridge (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V) :
    ∀ a ∈ univ.filter (fun w => G.Adj s w),
      univ.filter (fun x => G.Adj a x) ⊆
        (univ.filter (fun w => G.Adj s w)) ∪
        (univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)) := by
  intro a ha x hx
  simp only [mem_filter, mem_univ, true_and] at ha hx
  have hxne : x ≠ s := by
    intro h
    rw [h] at hx
    exact hOr s a ha hx
  by_cases hxs : G.Adj s x
  · exact mem_union_left _ (by simp [hxs])
  · refine mem_union_right _ ?_
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hxne, hxs, ?_⟩
    exact ⟨a, ha, hx⟩

/-- Out-degree bound for an out-neighbour of s. -/
theorem arcs_in_le_four (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (A : Finset V) (hA : A.card = 4) :
    ((A.product A).filter (fun p => G.Adj p.1 p.2)).card ≤ 6 := by
  classical
  let E : Finset (V × V) := (A.product A).filter (fun p => G.Adj p.1 p.2)
  let f : V × V → Finset V := fun p => {p.1, p.2}
  have hne_of_mem : ∀ p ∈ E, p.1 ≠ p.2 := by
    intro p hp h
    have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
    rw [h] at hadj
    exact hOr p.2 p.2 hadj hadj
  have hf_sub : E.image f ⊆ A.powersetCard 2 := by
    intro t ht
    rcases mem_image.mp ht with ⟨p, hp, rfl⟩
    have hp' := mem_filter.mp hp
    have h1 : p.1 ∈ A := (mem_product.mp hp'.1).1
    have h2 : p.2 ∈ A := (mem_product.mp hp'.1).2
    rw [mem_powersetCard]
    constructor
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact h1
      · rw [mem_singleton.mp hx']; exact h2
    · exact card_pair (hne_of_mem p hp)
  have hinj : Set.InjOn f ↑E := by
    intro p hp q hq heq
    have hp' := mem_filter.mp hp
    have hq' := mem_filter.mp hq
    have hpne := hne_of_mem p hp
    have h1 : p.1 ∈ ({q.1, q.2} : Finset V) := by
      have hmem : p.1 ∈ f p := by simp [f]
      rw [heq] at hmem
      simpa [f] using hmem
    have h2 : p.2 ∈ ({q.1, q.2} : Finset V) := by
      have hmem : p.2 ∈ f p := by simp [f]
      rw [heq] at hmem
      simpa [f] using hmem
    rcases mem_insert.mp h1 with h11 | h12
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso; exact hpne (h11.trans h21.symm)
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · rcases mem_insert.mp h2 with h21 | h22
      · exfalso
        have hqArc : G.Adj p.2 p.1 := by
          have h := hq'.2
          rw [← h21, ← (mem_singleton.mp h12)] at h
          exact h
        exact hOr p.1 p.2 hp'.2 hqArc
      · exfalso
        exact hpne ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm)
  have hcardE : E.card = (E.image f).card := (card_image_of_injOn hinj).symm
  have hpow : (A.powersetCard 2).card = 6 := by
    rw [card_powersetCard, hA]
    norm_num [Nat.choose]
  calc E.card = (E.image f).card := hcardE
    _ ≤ (A.powersetCard 2).card := card_le_card hf_sub
    _ = 6 := hpow

/-- Double counting: if all out-neighbours of A lie in T, the sum of the out-degrees over A
equals the number of arcs from A into T. -/
theorem sum_outdeg_eq_card_arcs (A T : Finset V)
    (hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ T) :
    A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) =
      ((A.product T).filter (fun p => G.Adj p.1 p.2)).card := by
  classical
  have hEq : ∀ a ∈ A, (univ.filter (fun x => G.Adj a x)) = T.filter (fun x => G.Adj a x) := by
    intro a ha
    ext x
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨hsub a ha x hx, hx⟩
    · intro hx
      exact hx.2
  calc A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card)
      = A.sum (fun a => (T.filter (fun x => G.Adj a x)).card) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hEq a ha]
    _ = A.sum (fun a => ∑ b ∈ T, if G.Adj a b then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.card_filter]
    _ = ((A.product T).filter (fun p => G.Adj p.1 p.2)).card := by
          rw [Finset.card_filter]
          change (∑ a ∈ A, ∑ b ∈ T, (if G.Adj a b then 1 else 0)) =
            (∑ i ∈ A ×ˢ T, (if G.Adj i.1 i.2 then 1 else 0))
          rw [Finset.sum_product]

/-- A and B (first and second out-neighbourhoods of s) are disjoint. -/
theorem arcs_split (A B : Finset V) (hdisj : Disjoint A B) :
    (A.product (A ∪ B)).filter (fun p => G.Adj p.1 p.2) =
      (A.product A).filter (fun p => G.Adj p.1 p.2) ∪
      (A.product B).filter (fun p => G.Adj p.1 p.2) := by
  classical
  ext p
  constructor
  · intro hp
    have hp' := mem_filter.mp hp
    have hprod := mem_product.mp hp'.1
    rcases mem_union.mp hprod.2 with hA | hB
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hprod.1, hA⟩, hp'.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hprod.1, hB⟩, hp'.2⟩)
  · intro hp
    rcases mem_union.mp hp with h | h
    · have h' := mem_filter.mp h
      have hprod := mem_product.mp h'.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hprod.1, mem_union_left _ hprod.2⟩, h'.2⟩
    · have h' := mem_filter.mp h
      have hprod := mem_product.mp h'.1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hprod.1, mem_union_right _ hprod.2⟩, h'.2⟩

/-- The two filtered arc sets in arcs_split are disjoint. -/
theorem arcs_split_disjoint (A B : Finset V) (hdisj : Disjoint A B) :
    Disjoint ((A.product A).filter (fun p => G.Adj p.1 p.2))
      ((A.product B).filter (fun p => G.Adj p.1 p.2)) := by
  rw [disjoint_left]
  intro p hp hq
  have hA : p.2 ∈ A := (mem_product.mp (mem_filter.mp hp).1).2
  have hB : p.2 ∈ B := (mem_product.mp (mem_filter.mp hq).1).2
  exact (disjoint_left.mp hdisj hA) hB

/-- At minimum out-degree 4, every out-degree-4 vertex has at least three exact second neighbours. -/
theorem delta_four_second_degree_ge_three (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hmin : ∀ v, 4 ≤ outdeg G v) :
    3 ≤ secondOutdeg G s := by
  by_contra hsmall
  have hBsmall : secondOutdeg G s ≤ 2 := by omega
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w =>
    w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 4 := by simpa [A, outdeg] using hs
  have hBcard : B.card ≤ 2 := by simpa [B, secondOutdeg] using hBsmall
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    exact ((mem_filter.mp hy).2.2.1) ((mem_filter.mp hx).2)
  have hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ A ∪ B := by
    intro a ha x hax
    have hbridge := delta_four_bridge (G := G) hOr s a (by simpa [A] using ha)
    have hxmem : x ∈ univ.filter (fun y => G.Adj a y) := by simpa using hax
    have hx := hbridge hxmem
    rcases mem_union.mp hx with hxA | hxB
    · exact mem_union_left _ (by simpa [A] using hxA)
    · exact mem_union_right _ (by simpa [B] using hxB)
  have hcount := sum_outdeg_eq_card_arcs (G := G) A (A ∪ B) hsub
  have hsplit := arcs_split (G := G) A B hdisj
  have hsplitDisj := arcs_split_disjoint (G := G) A B hdisj
  let EAA := (A.product A).filter (fun p => G.Adj p.1 p.2)
  let EAB := (A.product B).filter (fun p => G.Adj p.1 p.2)
  have hcardUnion : ((A.product (A ∪ B)).filter (fun p => G.Adj p.1 p.2)).card
      = EAA.card + EAB.card := by
    rw [hsplit, card_union_of_disjoint hsplitDisj]
  have hAA : EAA.card ≤ 6 := by
    simpa [EAA] using arcs_in_le_four (G := G) hOr A hAcard
  have hAB : EAB.card ≤ 8 := by
    have h1 : EAB.card ≤ (A.product B).card := card_le_card (filter_subset _ _)
    have hprod : (A.product B).card = 4 * B.card := by
      change (A ×ˢ B).card = 4 * B.card
      rw [card_product, hAcard]
    omega
  have hupper : A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) ≤ 14 := by
    rw [hcount, hcardUnion]
    omega
  have hlower : 16 ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) := by
    calc 16 = A.sum (fun _ => 4) := by simp [Finset.sum_const, hAcard]
      _ ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) :=
        Finset.sum_le_sum (by
          intro a ha
          simpa [outdeg] using hmin a)
  omega

/-- Under minimum out-degree 4, a specified minimum vertex is either Seymour
itself or has exactly three second out-neighbours. -/
theorem delta_four_only_obstruction (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hmin : ∀ v, 4 ≤ outdeg G v) :
    secondOutdeg G s = 3 ∨ 4 ≤ secondOutdeg G s := by
  have h := delta_four_second_degree_ge_three (G := G) hOr s hs hmin
  omega

/-- In the remaining |B|=3 branch, at least four arcs lie inside A and at
least ten of the twelve possible arcs go from A to B. Equivalently, at most
two A-to-B arcs are missing. -/
theorem delta_four_B_three_edge_bounds (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hB3 : secondOutdeg G s = 3)
    (hmin : ∀ v, 4 ≤ outdeg G v) :
    4 ≤ (((univ.filter (fun w => G.Adj s w)).product
          (univ.filter (fun w => G.Adj s w))).filter (fun p => G.Adj p.1 p.2)).card ∧
    10 ≤ (((univ.filter (fun w => G.Adj s w)).product
          (univ.filter (fun w =>
            w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w))).filter
          (fun p => G.Adj p.1 p.2)).card := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w =>
    w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 4 := by simpa [A, outdeg] using hs
  have hBcard : B.card = 3 := by simpa [B, secondOutdeg] using hB3
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    exact ((mem_filter.mp hy).2.2.1) ((mem_filter.mp hx).2)
  have hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ A ∪ B := by
    intro a ha x hax
    have hbridge := delta_four_bridge (G := G) hOr s a (by simpa [A] using ha)
    have hxmem : x ∈ univ.filter (fun y => G.Adj a y) := by simpa using hax
    have hx := hbridge hxmem
    rcases mem_union.mp hx with hxA | hxB
    · exact mem_union_left _ (by simpa [A] using hxA)
    · exact mem_union_right _ (by simpa [B] using hxB)
  have hcount := sum_outdeg_eq_card_arcs (G := G) A (A ∪ B) hsub
  have hsplit := arcs_split (G := G) A B hdisj
  have hsplitDisj := arcs_split_disjoint (G := G) A B hdisj
  let EAA := (A.product A).filter (fun p => G.Adj p.1 p.2)
  let EAB := (A.product B).filter (fun p => G.Adj p.1 p.2)
  have hcardUnion : ((A.product (A ∪ B)).filter (fun p => G.Adj p.1 p.2)).card
      = EAA.card + EAB.card := by
    rw [hsplit, card_union_of_disjoint hsplitDisj]
  have hAA : EAA.card ≤ 6 := by
    simpa [EAA] using arcs_in_le_four (G := G) hOr A hAcard
  have hAB : EAB.card ≤ 12 := by
    have h1 : EAB.card ≤ (A.product B).card := card_le_card (filter_subset _ _)
    have hprod : (A.product B).card = 12 := by
      change (A ×ˢ B).card = 12
      rw [card_product, hAcard, hBcard]
    omega
  have htotal_upper : EAA.card + EAB.card ≤ 18 := by omega
  have htotal_lower : 16 ≤ EAA.card + EAB.card := by
    have hsum : 16 ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) := by
      calc 16 = A.sum (fun _ => 4) := by simp [Finset.sum_const, hAcard]
        _ ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) :=
          Finset.sum_le_sum (by
            intro a ha
            simpa [outdeg] using hmin a)
    rw [hcount, hcardUnion] at hsum
    exact hsum
  have hEAB_lower : 10 ≤ EAB.card := by omega
  have hEAA_lower : 4 ≤ EAA.card := by omega
  simpa [A, B, EAA, EAB] using And.intro hEAA_lower hEAB_lower

end SNC.DeltaFour
