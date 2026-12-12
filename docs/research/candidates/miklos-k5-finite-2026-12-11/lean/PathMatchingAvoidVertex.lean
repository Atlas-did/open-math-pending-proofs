import Mathlib
import MiklosK5.GreedyRainbowMatching
import MiklosK5.K5BaseShiftBounds

/-!
For a path on `L + 1` vertices and a forbidden vertex `x`, construct a
matching in the two path components left after deleting `x`. This is the
uncolored graph-theoretic kernel for the k=5 base-shift argument.
-/

namespace MiklosK5

abbrev PathEdge (L : ℕ) := Fin (L + 1) × Fin (L + 1)

def IsPathEdge {L : ℕ} (e : PathEdge L) : Prop := e.1.val + 1 = e.2.val

def EdgesDisjoint {L : ℕ} (e f : PathEdge L) : Prop :=
  e.1.val ≠ f.1.val ∧ e.1.val ≠ f.2.val ∧
    e.2.val ≠ f.1.val ∧ e.2.val ≠ f.2.val

def IsPathMatching {L : ℕ} (M : Finset (PathEdge L)) : Prop :=
  ∀ ⦃e⦄, e ∈ M → IsPathEdge e ∧
    ∀ ⦃f⦄, f ∈ M → e ≠ f → EdgesDisjoint e f

def leftEdge (L x : ℕ) (hx : x ≤ L) (j : Fin (x / 2)) : PathEdge L :=
  (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩)

def rightEdge (L x : ℕ) (hx : x ≤ L) (j : Fin ((L - x) / 2)) : PathEdge L :=
  (⟨x + 1 + 2 * j.val, by omega⟩, ⟨x + 2 + 2 * j.val, by omega⟩)

def leftMatchingEdges (L x : ℕ) (hx : x ≤ L) : Finset (PathEdge L) :=
  Finset.univ.image (leftEdge L x hx)

def rightMatchingEdges (L x : ℕ) (hx : x ≤ L) : Finset (PathEdge L) :=
  Finset.univ.image (rightEdge L x hx)

def pathMatchingAvoiding (L x : ℕ) (hx : x ≤ L) : Finset (PathEdge L) :=
  leftMatchingEdges L x hx ∪ rightMatchingEdges L x hx

theorem isEdgeMatching_of_isPathMatching {L : ℕ} {M : Finset (PathEdge L)}
    (hM : IsPathMatching M) : IsEdgeMatching M := by
  constructor
  · intro e he heq
    have hp := (hM he).1
    have hval : e.1.val + 1 = e.2.val := hp
    have hval' : e.1.val = e.2.val := congrArg Fin.val heq
    omega
  · intro e he f hf hne
    have h := (hM he).2 hf hne
    exact ⟨fun hEq => h.1 (congrArg Fin.val hEq),
      fun hEq => h.2.1 (congrArg Fin.val hEq),
      fun hEq => h.2.2.1 (congrArg Fin.val hEq),
      fun hEq => h.2.2.2 (congrArg Fin.val hEq)⟩

private theorem leftEdge_injective (L x : ℕ) (hx : x ≤ L) :
    Function.Injective (leftEdge L x hx) := by
  intro a b h
  apply Fin.ext
  have hval := congrArg (fun e : PathEdge L => e.1.val) h
  simp [leftEdge] at hval
  omega

private theorem rightEdge_injective (L x : ℕ) (hx : x ≤ L) :
    Function.Injective (rightEdge L x hx) := by
  intro a b h
  apply Fin.ext
  have hval := congrArg (fun e : PathEdge L => e.1.val) h
  simp [rightEdge] at hval
  omega

private theorem leftEdge_isPathEdge (L x : ℕ) (hx : x ≤ L)
    (j : Fin (x / 2)) : IsPathEdge (leftEdge L x hx j) := by
  simp [IsPathEdge, leftEdge]

private theorem rightEdge_isPathEdge (L x : ℕ) (hx : x ≤ L)
    (j : Fin ((L - x) / 2)) : IsPathEdge (rightEdge L x hx j) := by
  simp [IsPathEdge, rightEdge]
  omega

private theorem leftEdges_disjoint (L x : ℕ) (hx : x ≤ L)
    {j i : Fin (x / 2)} (hji : j ≠ i) :
    EdgesDisjoint (leftEdge L x hx j) (leftEdge L x hx i) := by
  have hjiVal : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
  simp [EdgesDisjoint, leftEdge]
  omega

private theorem rightEdges_disjoint (L x : ℕ) (hx : x ≤ L)
    {j i : Fin ((L - x) / 2)} (hji : j ≠ i) :
    EdgesDisjoint (rightEdge L x hx j) (rightEdge L x hx i) := by
  have hjiVal : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
  simp [EdgesDisjoint, rightEdge]
  omega

private theorem leftRight_edges_disjoint (L x : ℕ) (hx : x ≤ L)
    (j : Fin (x / 2)) (i : Fin ((L - x) / 2)) :
    EdgesDisjoint (leftEdge L x hx j) (rightEdge L x hx i) := by
  simp [EdgesDisjoint, leftEdge, rightEdge]
  omega

private theorem edgesDisjoint_symm {L : ℕ} {e f : PathEdge L}
    (h : EdgesDisjoint e f) : EdgesDisjoint f e := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁.symm, h₃.symm, h₂.symm, h₄.symm⟩

private theorem leftMatchingEdges_rightMatchingEdges_disjoint
    (L x : ℕ) (hx : x ≤ L) :
    Disjoint (leftMatchingEdges L x hx) (rightMatchingEdges L x hx) := by
  rw [Finset.disjoint_left]
  intro e heL heR
  rcases Finset.mem_image.mp heL with ⟨j, -, rfl⟩
  rcases Finset.mem_image.mp heR with ⟨i, -, hEq⟩
  have hFirst := congrArg (fun edge : PathEdge L => edge.1.val) hEq
  simp [leftEdge, rightEdge] at hFirst
  omega

theorem pathMatchingAvoiding_card_lower_bound (L x : ℕ) (hx : x ≤ L) :
    (L - 1) / 2 ≤ (pathMatchingAvoiding L x hx).card := by
  rw [pathMatchingAvoiding, Finset.card_union_of_disjoint
    (leftMatchingEdges_rightMatchingEdges_disjoint L x hx),
    leftMatchingEdges, rightMatchingEdges,
    Finset.card_image_of_injective _ (leftEdge_injective L x hx),
    Finset.card_image_of_injective _ (rightEdge_injective L x hx)]
  simp
  omega

theorem pathMatchingAvoiding_isMatching (L x : ℕ) (hx : x ≤ L) :
    IsPathMatching (pathMatchingAvoiding L x hx) := by
  intro e he
  rcases Finset.mem_union.mp he with heL | heR
  · rcases Finset.mem_image.mp heL with ⟨j, -, rfl⟩
    constructor
    · exact leftEdge_isPathEdge L x hx j
    · intro f hf hne
      rcases Finset.mem_union.mp hf with hfL | hfR
      · rcases Finset.mem_image.mp hfL with ⟨i, -, hEq⟩
        subst f
        have hji : j ≠ i := by
          intro h
          subst i
          exact hne rfl
        exact leftEdges_disjoint L x hx hji
      · rcases Finset.mem_image.mp hfR with ⟨i, -, hEq⟩
        have hDis := leftRight_edges_disjoint L x hx j i
        subst f
        exact hDis
  · rcases Finset.mem_image.mp heR with ⟨j, -, rfl⟩
    constructor
    · exact rightEdge_isPathEdge L x hx j
    · intro f hf hne
      rcases Finset.mem_union.mp hf with hfL | hfR
      · rcases Finset.mem_image.mp hfL with ⟨i, -, hEq⟩
        have hDis := edgesDisjoint_symm (leftRight_edges_disjoint L x hx i j)
        subst f
        exact hDis
      · rcases Finset.mem_image.mp hfR with ⟨i, -, hEq⟩
        subst f
        have hji : j ≠ i := by
          intro h
          subst i
          exact hne rfl
        exact rightEdges_disjoint L x hx hji

theorem pathMatchingAvoiding_avoids (L x : ℕ) (hx : x ≤ L) :
    ∀ e ∈ pathMatchingAvoiding L x hx, e.1.val ≠ x ∧ e.2.val ≠ x := by
  intro e he
  rcases Finset.mem_union.mp he with heL | heR
  · rcases Finset.mem_image.mp heL with ⟨j, -, rfl⟩
    have hj := j.isLt
    simp [leftEdge]
    omega
  · rcases Finset.mem_image.mp heR with ⟨j, -, rfl⟩
    have hj := j.isLt
    simp [rightEdge]
    omega

theorem pathMatchingAvoiding_isEdgeMatching (L x : ℕ) (hx : x ≤ L) :
    IsEdgeMatching (pathMatchingAvoiding L x hx) := by
  exact isEdgeMatching_of_isPathMatching (pathMatchingAvoiding_isMatching L x hx)

theorem exists_rainbow_path_matching {L n : ℕ}
    (candidates : Fin n → Finset (PathEdge L))
    (hmatching : ∀ i, IsPathMatching (candidates i))
    (hsize : ∀ i, 2 * i.val + 1 ≤ (candidates i).card) :
    ∃ chosen : Fin n → PathEdge L,
      (∀ i, chosen i ∈ candidates i) ∧
      (∀ i j, i ≠ j → DisjointEdges (chosen i) (chosen j) ∧
        DisjointEdges (chosen j) (chosen i)) := by
  exact exists_rainbow_matching n candidates
    (fun i => isEdgeMatching_of_isPathMatching (hmatching i)) hsize

def mapPathEdge {V : Type*} {L : ℕ} (embedding : Fin (L + 1) ↪ V)
    (e : PathEdge L) : Edge V := (embedding e.1, embedding e.2)

private theorem mapPathEdge_injective {V : Type*} {L : ℕ}
    (embedding : Fin (L + 1) ↪ V) : Function.Injective (mapPathEdge embedding) := by
  intro e f h
  apply Prod.ext
  · exact embedding.injective (congrArg Prod.fst h)
  · exact embedding.injective (congrArg Prod.snd h)

private theorem mapPathEdge_disjoint {V : Type*} {L : ℕ}
    (embedding : Fin (L + 1) ↪ V) {e f : PathEdge L}
    (h : EdgesDisjoint e f) : DisjointEdges (mapPathEdge embedding e) (mapPathEdge embedding f) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨fun heq => h₁ (congrArg Fin.val (embedding.injective heq)),
    fun heq => h₂ (congrArg Fin.val (embedding.injective heq)),
    fun heq => h₃ (congrArg Fin.val (embedding.injective heq)),
    fun heq => h₄ (congrArg Fin.val (embedding.injective heq))⟩

def embeddedPathCandidates {V : Type*} [DecidableEq V] {L : ℕ}
    (embedding : Fin (L + 1) ↪ V) (forbidden : Fin (L + 1)) : Finset (Edge V) :=
  (pathMatchingAvoiding L forbidden.val (by omega)).image (mapPathEdge embedding)

private theorem embeddedPathCandidates_card_lower_bound {V : Type*} [DecidableEq V] {L : ℕ}
    (embedding : Fin (L + 1) ↪ V) (forbidden : Fin (L + 1)) :
    (L - 1) / 2 ≤ (embeddedPathCandidates embedding forbidden).card := by
  unfold embeddedPathCandidates
  rw [Finset.card_image_of_injective _ (mapPathEdge_injective embedding)]
  exact pathMatchingAvoiding_card_lower_bound L forbidden.val (by omega)

private theorem embeddedPathCandidates_isMatching {V : Type*} [DecidableEq V] {L : ℕ}
    (embedding : Fin (L + 1) ↪ V) (forbidden : Fin (L + 1)) :
    IsEdgeMatching (embeddedPathCandidates embedding forbidden) := by
  rw [IsEdgeMatching]
  constructor
  · intro e he hloop
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    have hpath := (pathMatchingAvoiding_isMatching L forbidden.val (by omega) he').1
    have hEq : e'.1 = e'.2 := embedding.injective (by
      change embedding e'.1 = embedding e'.2 at hloop
      exact hloop)
    have hVal := congrArg Fin.val hEq
    change e'.1.val + 1 = e'.2.val at hpath
    omega
  · intro e he f hf hne
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    rcases Finset.mem_image.mp hf with ⟨f', hf', hEq⟩
    have hne' : e' ≠ f' := by
      intro h
      apply hne
      calc
        mapPathEdge embedding e' = mapPathEdge embedding f' := congrArg (mapPathEdge embedding) h
        _ = f := hEq
    have hdis := (pathMatchingAvoiding_isMatching L forbidden.val (by omega) he').2 hf' hne'
    subst f
    exact mapPathEdge_disjoint embedding hdis

theorem exists_rainbow_matching_of_embedded_paths {V : Type*} [Fintype V] [DecidableEq V]
    (n : ℕ) (length : Fin n → ℕ)
    (embedding : ∀ i, Fin (length i + 1) ↪ V)
    (forbidden : ∀ i, Fin (length i + 1)) (v : V)
    (hforbidden : ∀ i,
      embedding i (forbidden i) = v ∨ v ∉ Set.range (embedding i))
    (hlength : ∀ i, 4 * i.val + 3 ≤ length i) :
    ∃ chosen : Fin n → Edge V,
    (∀ i, chosen i ∈ embeddedPathCandidates (embedding i) (forbidden i)) ∧
      (∀ i j, i ≠ j → DisjointEdges (chosen i) (chosen j) ∧
        DisjointEdges (chosen j) (chosen i)) ∧
      (∀ i, (chosen i).1 ≠ v ∧ (chosen i).2 ≠ v) := by
  let candidates : Fin n → Finset (Edge V) := fun i =>
    embeddedPathCandidates (embedding i) (forbidden i)
  have hmatching : ∀ i, IsEdgeMatching (candidates i) := by
    intro i
    exact embeddedPathCandidates_isMatching (embedding i) (forbidden i)
  have hsize : ∀ i, 2 * i.val + 1 ≤ (candidates i).card := by
    intro i
    have hcap := embeddedPathCandidates_card_lower_bound (embedding i) (forbidden i)
    have hlen := hlength i
    have hfloor : 2 * i.val + 1 ≤ (length i - 1) / 2 := by omega
    simpa [candidates] using hfloor.trans hcap
  obtain ⟨chosen, hchosen, hdisjoint⟩ :=
    exists_rainbow_matching n candidates hmatching hsize
  refine ⟨chosen, ?_, hdisjoint, ?_⟩
  · simpa [candidates] using hchosen
  · intro i
    have hchosenI := hchosen i
    change chosen i ∈ embeddedPathCandidates (embedding i) (forbidden i) at hchosenI
    obtain ⟨e', he', hchosenEq⟩ := Finset.mem_image.mp hchosenI
    have hAvoid := pathMatchingAvoiding_avoids (length i) (forbidden i).val (by omega) e' he'
    have hFirst : embedding i e'.1 = (chosen i).1 := congrArg Prod.fst hchosenEq
    have hSecond : embedding i e'.2 = (chosen i).2 := congrArg Prod.snd hchosenEq
    rcases hforbidden i with hEq | hOut
    · constructor
      · intro h
        apply hAvoid.1
        apply congrArg Fin.val
        apply (embedding i).injective
        exact hFirst.trans (h.trans hEq.symm)
      · intro h
        apply hAvoid.2
        apply congrArg Fin.val
        apply (embedding i).injective
        exact hSecond.trans (h.trans hEq.symm)
    · constructor <;> intro h
      · exact hOut ⟨e'.1, hFirst.trans h⟩
      · exact hOut ⟨e'.2, hSecond.trans h⟩

theorem exists_rainbow_matching_of_base_4k_minus3_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hk : 2 ≤ k) (length : Fin (k - 1) → ℕ)
    (embedding : ∀ i, Fin (length i + 1) ↪ V)
    (forbidden : ∀ i, Fin (length i + 1)) (v : V)
    (hforbidden : ∀ i,
      embedding i (forbidden i) = v ∨ v ∉ Set.range (embedding i))
    (hshortest : 2 * k - 1 ≤ length ⟨0, by omega⟩)
    (hlater : ∀ i, 0 < i.val →
      lemma51PathLengthGeneral (4 * k - 3) (i.val + 1) ≤ length i) :
    ∃ chosen : Fin (k - 1) → Edge V,
      (∀ i, chosen i ∈ embeddedPathCandidates (embedding i) (forbidden i)) ∧
      (∀ i j, i ≠ j → DisjointEdges (chosen i) (chosen j) ∧
        DisjointEdges (chosen j) (chosen i)) ∧
      (∀ i, (chosen i).1 ≠ v ∧ (chosen i).2 ≠ v) := by
  apply exists_rainbow_matching_of_embedded_paths (n := k - 1)
    length embedding forbidden v hforbidden
  intro i
  by_cases hi : i.val = 0
  · have hzero : i = ⟨0, by omega⟩ := Fin.ext hi
    rw [hzero]
    exact (shortest_rank_threshold k hk).trans hshortest
  · have hpos : 0 < i.val := by omega
    have hbound := base_4k_minus3_rank_threshold k i.val hk hpos i.isLt
    exact hbound.trans (hlater i hpos)

#print axioms pathMatchingAvoiding_card_lower_bound
#print axioms pathMatchingAvoiding_isMatching
#print axioms pathMatchingAvoiding_avoids
#print axioms exists_rainbow_matching_of_embedded_paths
#print axioms exists_rainbow_matching_of_base_4k_minus3_bounds

end MiklosK5
