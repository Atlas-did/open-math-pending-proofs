import Mathlib

/-!
Generic greedy rainbow matching lemma: if color `i` provides an internal matching
of at least `2*i+1` candidate edges, then one can choose one edge of every
color so that all chosen edges are vertex-disjoint.
-/

namespace MiklosK5

abbrev Edge (V : Type*) := V × V

def DisjointEdges {V : Type*} (e f : Edge V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

def IsEdgeMatching {V : Type*} (M : Finset (Edge V)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → DisjointEdges e f

private theorem disjointEdges_symm {V : Type*} {e f : Edge V}
    (h : DisjointEdges e f) : DisjointEdges f e := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁.symm, h₃.symm, h₂.symm, h₄.symm⟩

private theorem edgeEndpointInjective {V : Type*} {n : ℕ} (f : Fin n → Edge V)
    (hnoloop : ∀ i, (f i).1 ≠ (f i).2)
    (hne : ∀ i j, i ≠ j → DisjointEdges (f i) (f j)) :
    Function.Injective (fun z : Fin n × Bool => if z.2 then (f z.1).2 else (f z.1).1) := by
  intro a b h
  rcases a with ⟨i, bi⟩
  rcases b with ⟨j, bj⟩
  by_cases hij : i = j
  · subst j
    cases bi with
    | false =>
        cases bj with
        | false => rfl
        | true => exact (hnoloop i h).elim
    | true =>
        cases bj with
        | false => exact (hnoloop i h.symm).elim
        | true => rfl
  · have hd := hne i j hij
    cases bi <;> cases bj <;> simp_all [DisjointEdges]

private theorem incident_filter_card_le_one {V : Type*} [DecidableEq V]
    (M : Finset (Edge V)) (hM : IsEdgeMatching M) (v : V) :
    (M.filter fun e => e.1 = v ∨ e.2 = v).card ≤ 1 := by
  by_contra hcard
  obtain ⟨e, he, f, hf, hef⟩ := Finset.one_lt_card.mp (by omega :
    1 < (M.filter fun e => e.1 = v ∨ e.2 = v).card)
  have heM := (Finset.mem_filter.mp he).1
  have hfM := (Finset.mem_filter.mp hf).1
  have hev := (Finset.mem_filter.mp he).2
  have hfv := (Finset.mem_filter.mp hf).2
  have hne : e ≠ f := by
    intro h
    subst f
    exact hef rfl
  rcases hM.2 e heM f hfM hne with ⟨h11, h12, h21, h22⟩
  rcases hev with hev | hev <;> rcases hfv with hfv | hfv
  · exact h11 (hev.trans hfv.symm)
  · exact h12 (hev.trans hfv.symm)
  · exact h21 (hev.trans hfv.symm)
  · exact h22 (hev.trans hfv.symm)

private theorem badEdges_card_le_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (M : Finset (Edge V)) (hM : IsEdgeMatching M) (used : Finset V) :
    (M.filter fun e => e.1 ∈ used ∨ e.2 ∈ used).card ≤ used.card := by
  let bad := M.filter fun e => e.1 ∈ used ∨ e.2 ∈ used
  let pick := fun e : Edge V => if e.1 ∈ used then e.1 else e.2
  have hpick : ∀ e ∈ bad, pick e ∈ used := by
    intro e he
    have hmem := (Finset.mem_filter.mp he).2
    by_cases hleft : e.1 ∈ used
    · simpa [pick, hleft]
    · simp only [pick, if_neg hleft]
      exact hmem.resolve_left hleft
  have hinj : Set.InjOn pick (bad : Set (Edge V)) := by
    intro e he f hf hEq
    have heInc := (Finset.mem_filter.mp he).2
    have hfInc := (Finset.mem_filter.mp hf).2
    by_contra hne
    rcases hM.2 e (Finset.mem_filter.mp he |>.1)
      f (Finset.mem_filter.mp hf |>.1) hne with ⟨h11, h12, h21, h22⟩
    by_cases heLeft : e.1 ∈ used
    · by_cases hfLeft : f.1 ∈ used
      · simp [pick, heLeft, hfLeft] at hEq
        exact h11 hEq
      · simp [pick, heLeft, hfLeft] at hEq
        exact h12 hEq
    · by_cases hfLeft : f.1 ∈ used
      · simp [pick, heLeft, hfLeft] at hEq
        exact h21 hEq
      · simp [pick, heLeft, hfLeft] at hEq
        exact h22 hEq
  exact (Finset.card_le_card_of_injOn pick hpick hinj)

theorem exists_rainbow_matching {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (candidates : Fin n → Finset (Edge V))
    (hmatching : ∀ i, IsEdgeMatching (candidates i))
    (hsize : ∀ i, 2 * i.val + 1 ≤ (candidates i).card) :
    ∃ chosen : Fin n → Edge V,
      (∀ i, chosen i ∈ candidates i) ∧
      (∀ i j, i ≠ j → DisjointEdges (chosen i) (chosen j) ∧
        DisjointEdges (chosen j) (chosen i)) := by
  classical
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      let prevCandidates : Fin n → Finset (Edge V) := fun i => candidates i.castSucc
      have hprevMatching : ∀ i, IsEdgeMatching (prevCandidates i) := by
        intro i
        exact hmatching i.castSucc
      have hprevSize : ∀ i, 2 * i.val + 1 ≤ (prevCandidates i).card := by
        intro i
        simpa [prevCandidates] using hsize i.castSucc
      obtain ⟨prev, hprevMem, hprevDisjoint⟩ := ih prevCandidates hprevMatching hprevSize
      let used : Finset V := Finset.univ.image fun z : Fin n × Bool =>
        if z.2 then (prev z.1).2 else (prev z.1).1
      have hprevNonloop : ∀ i, (prev i).1 ≠ (prev i).2 := by
        intro i
        exact (hprevMatching i).1 (prev i) (hprevMem i)
      have hUsedCard : used.card = 2 * n := by
        dsimp [used]
        rw [Finset.card_image_of_injective _
          (edgeEndpointInjective prev hprevNonloop (fun i j hij => (hprevDisjoint i j hij).1))]
        simp [Fintype.card_prod]
        omega
      let last := candidates (Fin.last n)
      let bad := last.filter fun e => e.1 ∈ used ∨ e.2 ∈ used
      have hbadCard : bad.card ≤ 2 * n := by
        simpa [bad, hUsedCard] using badEdges_card_le_vertices last (hmatching (Fin.last n)) used
      have hlastSize : 2 * n + 1 ≤ last.card := by
        simpa [last] using hsize (Fin.last n)
      have havailable : ∃ e ∈ last, e ∉ bad := by
        by_contra h
        have hsub : last ⊆ bad := by
          intro e he
          by_contra hnot
          exact h ⟨e, he, hnot⟩
        have hcard := Finset.card_le_card hsub
        omega
      obtain ⟨lastEdge, hlastMem, hlastFree⟩ := havailable
      have hLastDisjoint : ∀ j : Fin n, DisjointEdges lastEdge (prev j) := by
        intro j
        have hFree : (prev j).1 ∈ used ∧ (prev j).2 ∈ used := by
          dsimp [used]
          constructor
          · apply Finset.mem_image.mpr
            exact ⟨(j, false), Finset.mem_univ _, rfl⟩
          · apply Finset.mem_image.mpr
            exact ⟨(j, true), Finset.mem_univ _, rfl⟩
        have hNoTouch : lastEdge.1 ∉ used ∧ lastEdge.2 ∉ used := by
          have hnot : ¬ (lastEdge.1 ∈ used ∨ lastEdge.2 ∈ used) := by
            intro hInc
            apply hlastFree
            exact Finset.mem_filter.mpr ⟨hlastMem, hInc⟩
          exact ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩
        rcases hNoTouch with ⟨h₁, h₂⟩
        rcases hFree with ⟨h₃, h₄⟩
        exact ⟨fun h => h₁ (h.symm ▸ h₃), fun h => h₁ (h.symm ▸ h₄),
          fun h => h₂ (h.symm ▸ h₃), fun h => h₂ (h.symm ▸ h₄)⟩
      let chosen : Fin (n + 1) → Edge V := Fin.snoc prev lastEdge
      refine ⟨chosen, ?_, ?_⟩
      · intro i
        have hi : i = Fin.last n ∨ ∃ j : Fin n, i = j.castSucc :=
          (Fin.eq_castSucc_or_eq_last i).symm
        rcases hi with hi | ⟨j, rfl⟩
        · subst i
          simpa [chosen, last] using hlastMem
        · simpa [chosen, prevCandidates] using hprevMem j
      · intro i j hij
        by_cases hiLast : i = Fin.last n
        · subst i
          have hjLast : j ≠ Fin.last n := by
            intro h
            exact hij h.symm
          obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hjLast
          have hDis := hLastDisjoint j'
          simpa [chosen] using ⟨hDis, disjointEdges_symm hDis⟩
        · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hiLast
          by_cases hjLast : j = Fin.last n
          · subst j
            have hDis := hLastDisjoint i'
            simpa [chosen] using ⟨disjointEdges_symm hDis, hDis⟩
          · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last hjLast
            have hne : i' ≠ j' := by
              intro h
              apply hij
              subst j'
              rfl
            simpa [chosen] using hprevDisjoint i' j' hne

#print axioms exists_rainbow_matching

end MiklosK5
