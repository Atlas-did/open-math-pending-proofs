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

/-! The completion below formalizes the Seymour consequence of Bai--Li--Park,
arXiv:2607.18047v2, Theorem 1.4. It does not formalize their stronger matching
conclusion. All second neighbours continue to mean exact distance two. -/

private def arcCount (A B : Finset V) : ℕ :=
  (((A ×ˢ B)).filter (fun p => G.Adj p.1 p.2)).card

private lemma arcCount_rows (A B : Finset V) :
    arcCount G A B = ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card := by
  simp only [arcCount, card_filter, sum_product]

private lemma arcCount_le (A B : Finset V) : arcCount G A B ≤ A.card * B.card := by
  exact (card_le_card (filter_subset _ ((A ×ˢ B)))).trans_eq (card_product A B)

private lemma arcCount_union (S A B : Finset V) (hdisj : Disjoint A B) :
    arcCount G S (A ∪ B) = arcCount G S A + arcCount G S B := by
  have heq : ((S ×ˢ (A ∪ B))).filter (fun p => G.Adj p.1 p.2) =
      ((S ×ˢ A)).filter (fun p => G.Adj p.1 p.2) ∪
        ((S ×ˢ B)).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp only [mem_filter, mem_product, mem_union]
    tauto
  have hd : Disjoint (((S ×ˢ A)).filter (fun p => G.Adj p.1 p.2))
      (((S ×ˢ B)).filter (fun p => G.Adj p.1 p.2)) := by
    rw [disjoint_left]
    intro p hp hq
    exact (disjoint_left.mp hdisj ((mem_product.mp (mem_filter.mp hp).1).2))
      ((mem_product.mp (mem_filter.mp hq).1).2)
  unfold arcCount
  rw [heq, card_union_of_disjoint hd]

private lemma outdeg_split (A B : Finset V) (hdisj : Disjoint A B) (a : V)
    (hsub : ∀ x, G.Adj a x → x ∈ A ∪ B) :
    outdeg G a = (A.filter (fun x => G.Adj a x)).card +
      (B.filter (fun x => G.Adj a x)).card := by
  have heq : univ.filter (fun x => G.Adj a x) =
      A.filter (fun x => G.Adj a x) ∪ B.filter (fun x => G.Adj a x) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union]
    constructor
    · intro h
      rcases mem_union.mp (hsub x h) with ha | hb
      · exact Or.inl ⟨ha, h⟩
      · exact Or.inr ⟨hb, h⟩
    · exact fun h => h.elim And.right And.right
  have hd : Disjoint (A.filter (fun x => G.Adj a x))
      (B.filter (fun x => G.Adj a x)) := by
    rw [disjoint_left]
    exact fun x hx hy => (disjoint_left.mp hdisj (mem_filter.mp hx).1) (mem_filter.mp hy).1
  unfold outdeg
  rw [heq, card_union_of_disjoint hd]

private lemma arcCount_reverse (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (A B : Finset V) : arcCount G A B + arcCount G B A ≤ A.card * B.card := by
  let E := ((A ×ˢ B)).filter (fun p => G.Adj p.1 p.2)
  let F := ((B ×ˢ A)).filter (fun p => G.Adj p.1 p.2)
  have hinj : Function.Injective (Prod.swap : V × V → V × V) := Prod.swap_injective
  have hcard : (F.image Prod.swap).card = F.card := card_image_of_injective _ hinj
  have hdisj : Disjoint E (F.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hq
    obtain ⟨q, hq, heq⟩ := mem_image.mp hq
    have hqp := (mem_filter.mp hq).2
    have hpq := (mem_filter.mp hp).2
    subst p
    exact hOr _ _ hpq hqp
  have hsub : E ∪ F.image Prod.swap ⊆ (A ×ˢ B) := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      have hm := mem_product.mp (mem_filter.mp hq).1
      exact mem_product.mpr ⟨hm.2, hm.1⟩
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hcard, card_product] at hc
  exact hc

private lemma arcCount_internal (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (A : Finset V) : arcCount G A A ≤ A.card.choose 2 := by
  let E := ((A ×ˢ A)).filter (fun p => G.Adj p.1 p.2)
  let f : V × V → Finset V := fun p => {p.1, p.2}
  have hne : ∀ p ∈ E, p.1 ≠ p.2 := by
    intro p hp h
    have hadj := (mem_filter.mp hp).2
    rw [h] at hadj
    exact hOr _ _ hadj hadj
  have hsub : E.image f ⊆ A.powersetCard 2 := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    have hm := mem_product.mp (mem_filter.mp hp).1
    rw [mem_powersetCard]
    refine ⟨?_, card_pair (hne p hp)⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hm.1
    · rw [mem_singleton.mp hx]; exact hm.2
  have hinj : Set.InjOn f ↑E := by
    intro p hp q hq heq
    have h1 : p.1 ∈ ({q.1, q.2} : Finset V) := by
      have hm : p.1 ∈ f p := by simp [f]
      rw [heq] at hm
      exact hm
    have h2 : p.2 ∈ ({q.1, q.2} : Finset V) := by
      have hm : p.2 ∈ f p := by simp [f]
      rw [heq] at hm
      exact hm
    rcases mem_insert.mp h1 with h11 | h12
    · rcases mem_insert.mp h2 with h21 | h22
      · exact ((hne p hp) (h11.trans h21.symm)).elim
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · rcases mem_insert.mp h2 with h21 | h22
      · have hrev : G.Adj p.2 p.1 := by
          have hadj := (mem_filter.mp hq).2
          rw [← h21, ← (mem_singleton.mp h12)] at hadj
          exact hadj
        exact (hOr _ _ (mem_filter.mp hp).2 hrev).elim
      · exact ((hne p hp) ((mem_singleton.mp h12).trans (mem_singleton.mp h22).symm)).elim
  calc arcCount G A A = (E.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (A.powersetCard 2).card := card_le_card hsub
    _ = A.card.choose 2 := card_powersetCard _ _

theorem delta_four_B_three_seymour (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hB3 : secondOutdeg G s = 3)
    (hmin : ∀ v, 4 ≤ outdeg G v) :
    ∃ v, outdeg G v = 4 ∧ outdeg G v ≤ secondOutdeg G v := by
  classical
  let A := univ.filter (fun w => G.Adj s w)
  let B := univ.filter (fun w => w ≠ s ∧ ¬ G.Adj s w ∧ ∃ u, G.Adj s u ∧ G.Adj u w)
  let U := univ.filter (fun x => x ∉ A ∪ B ∧ ∃ b ∈ B, G.Adj b x)
  have hA4 : A.card = 4 := hs
  have hBcard : B.card = 3 := hB3
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    exact fun x hx hy => (mem_filter.mp hy).2.2.1 (mem_filter.mp hx).2
  have hsub : ∀ a ∈ A, ∀ x, G.Adj a x → x ∈ A ∪ B := by
    intro a ha x hax
    exact delta_four_bridge G hOr s a ha (by simp [hax])
  have hsplit : ∀ a ∈ A, outdeg G a =
      (A.filter (fun x => G.Adj a x)).card + (B.filter (fun x => G.Adj a x)).card :=
    fun a ha => outdeg_split G A B hdisj a (hsub a ha)
  have hBrow : ∀ a, (B.filter (fun x => G.Adj a x)).card ≤ 3 := by
    intro a
    exact (card_le_card (filter_subset _ _)).trans_eq hBcard
  have hrow : ∀ a ∈ A, 1 ≤ (A.filter (fun x => G.Adj a x)).card := by
    intro a ha
    have hm := hmin a
    have hh := hsplit a ha
    have hb := hBrow a
    omega
  have hsum : (∑ a ∈ A, (A.filter (fun x => G.Adj a x)).card) ≤ 6 := by
    rw [← arcCount_rows]
    exact arcs_in_le_four G hOr A hA4
  have hex : ∃ a ∈ A, (A.filter (fun x => G.Adj a x)).card = 1 := by
    by_contra hnone
    push_neg at hnone
    have hge : 8 ≤ ∑ a ∈ A, (A.filter (fun x => G.Adj a x)).card := by
      calc 8 = ∑ _a ∈ A, 2 := by simp [hA4]
        _ ≤ _ := sum_le_sum (fun a ha => by have := hrow a ha; have := hnone a ha; omega)
    omega
  obtain ⟨a, ha, hlocal⟩ := hex
  have hdegree : outdeg G a = 4 := by
    have hh := hsplit a ha
    have hb := hBrow a
    have hm := hmin a
    omega
  have hfull : ∀ b ∈ B, G.Adj a b := by
    have hc : (B.filter (fun x => G.Adj a x)).card = B.card := by
      have hh := hsplit a ha
      omega
    have heq := eq_of_subset_of_card_le (filter_subset (fun x => G.Adj a x) B) hc.ge
    intro b hb
    exact (mem_filter.mp (heq.symm ▸ hb)).2
  have hAA : arcCount G A A ≤ 6 := arcs_in_le_four G hOr A hA4
  have hAB : 10 ≤ arcCount G A B := (delta_four_B_three_edge_bounds G hOr s hs hB3 hmin).2
  have hBA : arcCount G B A ≤ 2 := by
    have hh := arcCount_reverse G hOr A B
    rw [hA4, hBcard] at hh
    omega
  have hBB : arcCount G B B ≤ 3 := by
    have hh := arcCount_internal G hOr B
    simpa [hBcard] using hh
  have hUdisj : Disjoint (A ∪ B) U := by
    rw [disjoint_left]
    exact fun x hx hy => (mem_filter.mp hy).2.1 hx
  have hBsub : ∀ b ∈ B, ∀ x, G.Adj b x → x ∈ (A ∪ B) ∪ U := by
    intro b hb x hbx
    by_cases hx : x ∈ A ∪ B
    · exact mem_union_left _ hx
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hx, b, hb, hbx⟩)
  have htotal : 12 ≤ arcCount G B ((A ∪ B) ∪ U) := by
    have hcount := sum_outdeg_eq_card_arcs G B ((A ∪ B) ∪ U) hBsub
    have hlower : 12 ≤ ∑ b ∈ B, outdeg G b := by
      calc 12 = ∑ _b ∈ B, 4 := by simp [hBcard]
        _ ≤ _ := sum_le_sum (fun b _ => hmin b)
    calc 12 ≤ ∑ b ∈ B, outdeg G b := hlower
      _ = arcCount G B ((A ∪ B) ∪ U) := hcount
  have hU3 : 3 ≤ U.card := by
    rw [arcCount_union G B (A ∪ B) U hUdisj, arcCount_union G B A B hdisj] at htotal
    have hh := arcCount_le G B U
    rw [hBcard] at hh
    omega
  have hUsecond : U ⊆ univ.filter (fun x =>
      x ≠ a ∧ ¬ G.Adj a x ∧ ∃ b, G.Adj a b ∧ G.Adj b x) := by
    intro x hx
    obtain ⟨_, hxnot, b, hb, hbx⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, b, hfull b hb, hbx⟩
    · rintro rfl
      exact hxnot (mem_union_left _ ha)
    · exact fun hax => hxnot (hsub a ha x hax)
  obtain ⟨u, hu⟩ := card_eq_one.mp hlocal
  have haumem : u ∈ A.filter (fun x => G.Adj a x) := by rw [hu]; simp
  have huA := (mem_filter.mp haumem).1
  have hau := (mem_filter.mp haumem).2
  have hupos : 0 < (A.filter (fun x => G.Adj u x)).card := by have := hrow u huA; omega
  obtain ⟨w, hw⟩ := card_pos.mp hupos
  have hwA := (mem_filter.mp hw).1
  have huw := (mem_filter.mp hw).2
  have hwsecond : w ∈ univ.filter (fun x =>
      x ≠ a ∧ ¬ G.Adj a x ∧ ∃ b, G.Adj a b ∧ G.Adj b x) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, u, hau, huw⟩
    · intro hwa
      exact hOr a u hau (hwa ▸ huw)
    · intro haw
      have hwmem : w ∈ A.filter (fun x => G.Adj a x) := mem_filter.mpr ⟨hwA, haw⟩
      rw [hu, mem_singleton] at hwmem
      subst w
      exact hOr u u huw huw
  have hwnotU : w ∉ U := fun hwU => (mem_filter.mp hwU).2.1 (mem_union_left _ hwA)
  have hcard : (insert w U).card ≤ secondOutdeg G a := by
    apply card_le_card
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hwsecond
    · exact hUsecond hx
  rw [card_insert_of_notMem hwnotU] at hcard
  exact ⟨a, hdegree, by omega⟩

/-- Formalized Seymour consequence of Bai--Li--Park Theorem 1.4.
This theorem does not assert the stronger complete-matching conclusion. -/
theorem delta_four_seymour (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hmin : ∀ v, 4 ≤ outdeg G v) :
    ∃ v, outdeg G v = 4 ∧ outdeg G v ≤ secondOutdeg G v := by
  rcases delta_four_only_obstruction G hOr s hs hmin with hB | hgood
  · exact delta_four_B_three_seymour G hOr s hs hB hmin
  · exact ⟨s, hs, by omega⟩

#print axioms delta_four_B_three_seymour
#print axioms delta_four_seymour

end SNC.DeltaFour
