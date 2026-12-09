import Mathlib

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]

def outdeg (v : V) : ℕ := (univ.filter (fun w => G.Adj v w)).card

def secondOutdeg (v : V) : ℕ :=
  (univ.filter (fun w => w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w)).card

/-- Every out-neighbour of an out-neighbour of s is either an out-neighbour of s or a
second out-neighbour of s. -/
theorem delta_three_bridge (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V) :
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
theorem delta_three_bound (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V) {a : V}
    (ha : a ∈ univ.filter (fun w => G.Adj s w)) :
    outdeg G a ≤ (univ.filter (fun w => G.Adj s w)).card - 1 + secondOutdeg G s := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hA : A.card = (univ.filter (fun w => G.Adj s w)).card := rfl
  have hB : B.card = secondOutdeg G s := rfl
  have hsub := delta_three_bridge (G := G) hOr s a ha
  have hx : a ∉ univ.filter (fun x => G.Adj a x) := by
    simp only [mem_filter, mem_univ, true_and]
    exact fun h => hOr a a h h
  have hsub' : univ.filter (fun x => G.Adj a x) ⊆ (A.erase a) ∪ B := by
    intro x hxmem
    have h1 := hsub hxmem
    rcases mem_union.mp h1 with h2 | h2
    · exact mem_union_left _ (mem_erase.mpr ⟨by rintro rfl; exact hx hxmem, h2⟩)
    · exact mem_union_right _ h2
  have hc := card_le_card hsub'
  have hu : ((A.erase a) ∪ B).card ≤ (A.erase a).card + B.card := card_union_le _ _
  have he : (A.erase a).card = A.card - 1 := card_erase_of_mem ha
  have hfin : (univ.filter (fun x => G.Adj a x)).card ≤ A.card - 1 + B.card := by omega
  simpa [outdeg, A, B, hA, hB] using hfin

/-- If s has out-degree 3 and at least three second out-neighbours, s itself is a
Seymour vertex. -/
theorem delta_three_high_case (s : V) (hs : outdeg G s = 3)
    (hB : 3 ≤ secondOutdeg G s) :
    ∃ v, outdeg G v = 3 ∧ outdeg G v ≤ secondOutdeg G v :=
  ⟨s, hs, by rw [hs]; exact hB⟩

/-- If s has out-degree 3 and no second out-neighbours, contradiction. -/
theorem delta_three_B_zero (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V)
    (hs : outdeg G s = 3) (hmin : ∀ x, 3 ≤ outdeg G x)
    (hB0 : secondOutdeg G s = 0) : False := by
  have hA : (univ.filter (fun w => G.Adj s w)).card = 3 := by simpa [outdeg] using hs
  have hpos : 0 < (univ.filter (fun w => G.Adj s w)).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hpos
  have hb := delta_three_bound (G := G) hOr s ha
  rw [hA, hB0] at hb
  have := hmin a
  omega

/-- If s has out-degree 3 and exactly one second out-neighbour, contradiction. -/
theorem delta_three_B_one (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V)
    (hs : outdeg G s = 3) (hmin : ∀ x, 3 ≤ outdeg G x)
    (hB1 : secondOutdeg G s = 1) : False := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 3 := by simpa [A, outdeg] using hs
  have hBcard : B.card = 1 := by simpa [B, secondOutdeg] using hB1
  obtain ⟨a1, a2, a3, h12, h13, h23, hAeq⟩ := Finset.card_eq_three.mp hAcard
  have ha1 : a1 ∈ A := by rw [hAeq]; simp
  have ha2 : a2 ∈ A := by rw [hAeq]; simp
  have memA : ∀ x, x ∈ A ↔ G.Adj s x := by
    intro x; simp [A]
  have hdisj : ∀ a ∈ A, Disjoint (A.erase a) B := by
    intro a ha
    rw [disjoint_left]
    intro x hx hxB
    have hxA : x ∈ A := (mem_erase.mp hx).2
    have hsx : G.Adj s x := (memA x).mp hxA
    have hnot : ¬ G.Adj s x := (mem_filter.mp hxB).2.2.1
    exact hnot hsx
  have key : ∀ a ∈ A, ∀ x ∈ A, x ≠ a → G.Adj a x := by
    intro a ha x hx hne
    have hsub := delta_three_bridge (G := G) hOr s a (by simpa [A] using ha)
    have hsub' : univ.filter (fun y => G.Adj a y) ⊆ (A.erase a) ∪ B := by
      intro y hy
      have h1 : y ∈ (univ.filter (fun w => G.Adj s w)) ∪
          (univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)) :=
        hsub hy
      rcases mem_union.mp h1 with h2 | h2
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, ?_⟩)
        · intro hyeq
          rw [hyeq] at hy
          simp only [mem_filter, mem_univ, true_and] at hy
          exact hOr a a hy hy
        · simpa [A] using h2
      · exact mem_union_right _ (by simpa [B] using h2)
    have herase : (A.erase a).card = 2 := by rw [card_erase_of_mem ha, hAcard]
    have hcardR : ((A.erase a) ∪ B).card = 3 := by
      rw [card_union_of_disjoint (hdisj a ha), herase, hBcard]
    have hb := delta_three_bound (G := G) hOr s (by simpa [A] using ha)
    have hA3 : (univ.filter (fun w => G.Adj s w)).card = 3 := hAcard
    have hout : outdeg G a = 3 := by
      rw [hA3] at hb
      have hle : outdeg G a ≤ 3 := by
        have h2 : secondOutdeg G s = 1 := hB1
        omega
      have hge : 3 ≤ outdeg G a := hmin a
      omega
    have hN : (univ.filter (fun y => G.Adj a y)).card = 3 := by simpa [outdeg] using hout
    have heq : univ.filter (fun y => G.Adj a y) = (A.erase a) ∪ B := by
      apply Finset.eq_of_subset_of_card_le hsub'
      omega
    have hxR : x ∈ (A.erase a) ∪ B := by
      rw [mem_union]
      exact Or.inl (mem_erase.mpr ⟨hne, hx⟩)
    rw [← heq] at hxR
    simpa using hxR
  exact hOr a1 a2 (key a1 ha1 a2 ha2 (Ne.symm h12)) (key a2 ha2 a1 ha1 h12)

/-- In an oriented graph, a 3-element vertex set spans at most 3 arcs. -/
theorem arcs_in_le_three (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (A : Finset V) (hA : A.card = 3) :
    ((A.product A).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 := by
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
  have hpow : (A.powersetCard 2).card = 3 := by
    rw [card_powersetCard, hA]
    norm_num
  calc E.card = (E.image f).card := hcardE
    _ ≤ (A.powersetCard 2).card := card_le_card hf_sub
    _ = 3 := hpow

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
theorem disjoint_A_B (s : V) :
    Disjoint (univ.filter (fun w => G.Adj s w))
      (univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)) := by
  rw [disjoint_left]
  intro x hx hy
  have h1 : G.Adj s x := (mem_filter.mp hx).2
  have h2 : ¬ G.Adj s x := (mem_filter.mp hy).2.2.1
  exact h2 h1

/-- Arcs from A into A cup B split into arcs A->A and arcs A->B. -/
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

/-- In the |B|=2 case, the sum of the out-degrees over A is at most 9. -/
theorem delta_three_sum_bound (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V)
    (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2) :
    (univ.filter (fun w => G.Adj s w)).sum
      (fun a => (univ.filter (fun x => G.Adj a x)).card) ≤ 9 := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 3 := by simpa [A, outdeg] using hs
  have hBcard : B.card = 2 := by simpa [B, secondOutdeg] using hB2
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    exact ((mem_filter.mp hy).2.2.1) ((mem_filter.mp hx).2)
  have hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ A ∪ B := by
    intro a ha x hx
    have hbridge := delta_three_bridge (G := G) hOr s a (by simpa [A] using ha)
    have hxmem : x ∈ univ.filter (fun y => G.Adj a y) := by simpa using hx
    have h := hbridge hxmem
    rcases mem_union.mp h with h1 | h1
    · exact mem_union_left _ (by simpa [A] using h1)
    · exact mem_union_right _ (by simpa [B] using h1)
  have hcount := sum_outdeg_eq_card_arcs (G := G) A (A ∪ B) hsub
  have hsplit := arcs_split (G := G) A B hdisj
  have hdisj2 := arcs_split_disjoint (G := G) A B hdisj
  have hcardUnion : ((A.product (A ∪ B)).filter (fun p => G.Adj p.1 p.2)).card
      = ((A.product A).filter (fun p => G.Adj p.1 p.2)).card
        + ((A.product B).filter (fun p => G.Adj p.1 p.2)).card := by
    rw [hsplit, card_union_of_disjoint hdisj2]
  have hAA : ((A.product A).filter (fun p => G.Adj p.1 p.2)).card ≤ 3 :=
    arcs_in_le_three (G := G) hOr A hAcard
  have hAB : ((A.product B).filter (fun p => G.Adj p.1 p.2)).card ≤ 6 := by
    have h1 : ((A.product B).filter (fun p => G.Adj p.1 p.2)).card ≤ (A.product B).card :=
      card_le_card (filter_subset _ _)
    have h2 : (A.product B).card = 6 := by
      change (A ×ˢ B).card = 6
      rw [card_product, hAcard, hBcard]
    omega
  rw [hcount, hcardUnion]
  omega

/-- If s has out-degree 3, exactly two second out-neighbours, and minimum out-degree 3,
then the three first out-neighbours have total out-degree exactly 9. -/
theorem delta_three_sum_eq_nine (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u) (s : V)
    (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2)
    (hmin : ∀ v, 3 ≤ outdeg G v) :
    (univ.filter (fun w => G.Adj s w)).sum
      (fun a => (univ.filter (fun x => G.Adj a x)).card) = 9 := by
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  have hAcard : A.card = 3 := by simpa [A, outdeg] using hs
  have hupper := delta_three_sum_bound (G := G) hOr s hs hB2
  have hlower : 9 ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) := by
    calc 9 = A.sum (fun _ => 3) := by simp [Finset.sum_const, hAcard]
      _ ≤ A.sum (fun a => (univ.filter (fun x => G.Adj a x)).card) :=
        Finset.sum_le_sum (by
          intro a ha
          simpa [outdeg] using hmin a)
  simpa [A] using le_antisymm hupper hlower

/-- Equality in the |B|=2 sum bound forces every first neighbour to have
out-degree exactly 3. -/
theorem delta_three_each_A_outdeg_eq_three (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2)
    (hmin : ∀ v, 3 ≤ outdeg G v) {a : V}
    (ha : a ∈ univ.filter (fun w => G.Adj s w)) : outdeg G a = 3 := by
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  have hAcard : A.card = 3 := by simpa [A, outdeg] using hs
  have hsum := delta_three_sum_eq_nine (G := G) hOr s hs hB2 hmin
  have hsum' : A.sum (fun x => outdeg G x) = 9 := by
    simpa [A, outdeg] using hsum
  obtain ⟨a₁, a₂, a₃, h₁₂, h₁₃, h₂₃, hAeq⟩ := Finset.card_eq_three.mp hAcard
  have ha₁ : a₁ ∈ A := by rw [hAeq]; simp
  have ha₂ : a₂ ∈ A := by rw [hAeq]; simp
  have ha₃ : a₃ ∈ A := by rw [hAeq]; simp
  rw [hAeq] at hsum'
  simp [h₁₂, h₁₃, h₂₃] at hsum'
  have hmin₁ := hmin a₁
  have hmin₂ := hmin a₂
  have hmin₃ := hmin a₃
  have hdegree₁ : outdeg G a₁ = 3 := by omega
  have hdegree₂ : outdeg G a₂ = 3 := by omega
  have hdegree₃ : outdeg G a₃ = 3 := by omega
  have ha' : a ∈ ({a₁, a₂, a₃} : Finset V) := by simpa [A, hAeq] using ha
  rcases Finset.mem_insert.mp ha' with ha₁' | ha_rest
  · rw [ha₁']
    exact hdegree₁
  · rcases Finset.mem_insert.mp ha_rest with ha₂' | ha_rest
    · rw [ha₂']
      exact hdegree₂
    · rw [Finset.mem_singleton.mp ha_rest]
      exact hdegree₃

/-- In the |B|=2 extremal case, every first neighbour points to both
second neighbours. -/
theorem delta_three_all_A_to_B (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2)
    (hmin : ∀ v, 3 ≤ outdeg G v) {a b : V}
    (ha : a ∈ univ.filter (fun w => G.Adj s w))
    (hb : b ∈ univ.filter
      (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)) : G.Adj a b := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter
    (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hAcard : A.card = 3 := by simpa [A, outdeg] using hs
  have hBcard : B.card = 2 := by simpa [B, secondOutdeg] using hB2
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    exact ((mem_filter.mp hy).2.2.1) ((mem_filter.mp hx).2)
  have hsub : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ A ∪ B := by
    intro x hx y hxy
    have hbridge := delta_three_bridge (G := G) hOr s x (by simpa [A] using hx)
    have hymem : y ∈ univ.filter (fun z => G.Adj x z) := by simpa using hxy
    have h := hbridge hymem
    rcases mem_union.mp h with hA | hB
    · exact mem_union_left _ (by simpa [A] using hA)
    · exact mem_union_right _ (by simpa [B] using hB)
  have hcount := sum_outdeg_eq_card_arcs (G := G) A (A ∪ B) hsub
  have hsplit := arcs_split (G := G) A B hdisj
  have hsplitDisj := arcs_split_disjoint (G := G) A B hdisj
  let EAA := (A.product A).filter (fun p => G.Adj p.1 p.2)
  let EAB := (A.product B).filter (fun p => G.Adj p.1 p.2)
  have hcardUnion : ((A.product (A ∪ B)).filter (fun p => G.Adj p.1 p.2)).card
      = EAA.card + EAB.card := by
    rw [hsplit, card_union_of_disjoint hsplitDisj]
  have hAA : EAA.card ≤ 3 := by
    simpa [EAA] using arcs_in_le_three (G := G) hOr A hAcard
  have hAB : EAB.card ≤ 6 := by
    have h1 : EAB.card ≤ (A.product B).card := card_le_card (filter_subset _ _)
    have h2 : (A.product B).card = 6 := by
      change (A ×ˢ B).card = 6
      rw [card_product, hAcard, hBcard]
    omega
  have htotal : EAA.card + EAB.card = 9 := by
    have hsum := delta_three_sum_eq_nine (G := G) hOr s hs hB2 hmin
    have hsumA : A.sum (fun x => (univ.filter (fun y => G.Adj x y)).card) = 9 := by
      simpa [A] using hsum
    rw [hcount, hcardUnion] at hsumA
    exact hsumA
  have hABeq : EAB.card = 6 := by omega
  have hprod : (A.product B).card = 6 := by
    change (A ×ˢ B).card = 6
    rw [card_product, hAcard, hBcard]
  have hEAB : EAB = A.product B := by
    apply Finset.eq_of_subset_of_card_le (filter_subset _ _)
    rw [hABeq, hprod]
  have hp : (a, b) ∈ A.product B := mem_product.mpr ⟨by simpa [A] using ha, by simpa [B] using hb⟩
  have hp' : (a, b) ∈ EAB := by rw [hEAB]; exact hp
  exact (mem_filter.mp hp').2

/-- A two-vertex set in an oriented graph has a vertex with no outgoing arc
to either vertex of the set. -/
theorem two_set_has_sink (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (B : Finset V) (hB : B.card = 2) : ∃ b ∈ B, ∀ x ∈ B, ¬ G.Adj b x := by
  obtain ⟨b₀, b₁, hne, hBeq⟩ := Finset.card_eq_two.mp hB
  by_cases h₀₁ : G.Adj b₀ b₁
  · refine ⟨b₁, by rw [hBeq]; simp, ?_⟩
    intro x hx
    rw [hBeq] at hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact hOr b₀ b₁ h₀₁
    · rw [Finset.mem_singleton.mp hx]
      exact fun h => hOr b₁ b₁ h h
  · refine ⟨b₀, by rw [hBeq]; simp, ?_⟩
    intro x hx
    rw [hBeq] at hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · rw [hx]
      exact fun h => hOr b₀ b₀ h h
    · rw [Finset.mem_singleton.mp hx]
      exact h₀₁

/-- In the |B|=2 extremal case every first neighbour of s is a minimum-degree
Seymour vertex. The sink in B supplies three second neighbours directly. -/
theorem delta_three_B_two_each (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 3) (hB2 : secondOutdeg G s = 2)
    (hmin : ∀ v, 3 ≤ outdeg G v) {a : V}
    (ha : a ∈ univ.filter (fun w => G.Adj s w)) :
    outdeg G a = 3 ∧ outdeg G a ≤ secondOutdeg G a := by
  classical
  let A : Finset V := univ.filter (fun w => G.Adj s w)
  let B : Finset V := univ.filter
    (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  have hBcard : B.card = 2 := by simpa [B, secondOutdeg] using hB2
  obtain ⟨b, hb, hsink⟩ := two_set_has_sink (G := G) hOr B hBcard
  have hab : G.Adj a b := delta_three_all_A_to_B (G := G) hOr s hs hB2 hmin ha hb
  have hsub : univ.filter (fun x => G.Adj b x) ⊆
      univ.filter (fun x => x ≠ a ∧ ¬ G.Adj a x ∧ ∃ u, G.Adj a u ∧ G.Adj u x) := by
    intro x hx
    have hbx : G.Adj b x := (Finset.mem_filter.mp hx).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, b, hab, hbx⟩
    · intro hxa
      rw [hxa] at hbx
      exact hOr a b hab hbx
    · intro hax
      have hbridge := delta_three_bridge (G := G) hOr s a ha
      have hxmem : x ∈ univ.filter (fun y => G.Adj a y) := by simpa using hax
      have hAB := hbridge hxmem
      rcases Finset.mem_union.mp hAB with hxA | hxB
      · have hxb : G.Adj x b :=
          delta_three_all_A_to_B (G := G) hOr s hs hB2 hmin hxA hb
        exact hOr x b hxb hbx
      · exact hsink x hxB hbx
  have hdegree := delta_three_each_A_outdeg_eq_three (G := G) hOr s hs hB2 hmin ha
  have hcard : outdeg G b ≤ secondOutdeg G a := Finset.card_le_card hsub
  exact ⟨hdegree, by have := hmin b; omega⟩

/-- Minimum out-degree 3 suffices for a minimum-degree Seymour vertex.
For every minimum vertex s, either s itself works, or all its first neighbours do. -/
theorem delta_three_seymour (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 3) (hmin : ∀ v, 3 ≤ outdeg G v) :
    ∃ v, outdeg G v = 3 ∧ outdeg G v ≤ secondOutdeg G v := by
  by_cases hhigh : 3 ≤ secondOutdeg G s
  · exact delta_three_high_case (G := G) s hs hhigh
  · have hsmall : secondOutdeg G s ≤ 2 := by omega
    by_cases hzero : secondOutdeg G s = 0
    · exact (delta_three_B_zero (G := G) hOr s hs hmin hzero).elim
    · by_cases hone : secondOutdeg G s = 1
      · exact (delta_three_B_one (G := G) hOr s hs hmin hone).elim
      · have htwo : secondOutdeg G s = 2 := by omega
        have hAcard : (univ.filter (fun w => G.Adj s w)).card = 3 := by
          simpa [outdeg] using hs
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (univ.filter (fun w => G.Adj s w)).card by omega)
        exact ⟨a, delta_three_B_two_each (G := G) hOr s hs htwo hmin ha⟩

#print axioms delta_three_sum_eq_nine
#print axioms delta_three_each_A_outdeg_eq_three
#print axioms delta_three_all_A_to_B
#print axioms two_set_has_sink
#print axioms delta_three_B_two_each
#print axioms delta_three_seymour
