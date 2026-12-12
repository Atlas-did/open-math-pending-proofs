import Mathlib

/-!
Edge-set kernel for the Lemma 4.5 operation. The new vertex is `none`; old
vertices are embedded with `some`. This file checks the local degree changes,
edge-disjointness, and connectivity consequences of the vertex edit. It does
not yet prove the edited graphs are acyclic or remain caterpillars.
-/

namespace MiklosK5

def oldVertexEmbedding (V : Type*) : V ↪ Option V :=
  ⟨some, fun _ _ h => Option.some.inj h⟩

def edgeDegree {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (v : V) : ℕ :=
  (E.filter fun e => v ∈ e).card

def liftEdgeSet {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) :
    Finset (Sym2 (Option V)) :=
  E.image (Sym2.map (some : V → Option V))

def subdivideEdgeSet {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) : Finset (Sym2 (Option V)) :=
  (liftEdgeSet E).erase (s(some u, some v)) ∪
    {s(none, some u), s(none, some v)}

def subdivideGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) :=
  ((G.map (oldVertexEmbedding V)).deleteEdges {s(some u, some v)} ⊔
    SimpleGraph.edge (some u) none) ⊔ SimpleGraph.edge (some v) none

private def oldPartGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) :=
  (G.map (oldVertexEmbedding V)).deleteEdges {s(some u, some v)}

theorem Reachable.eq_of_isolated_right {V : Type*}
    (G : SimpleGraph V) {u v : V} (h : G.Reachable u v) (hv : G.IsIsolated v) :
    u = v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons x y z hxy hyz ih =>
      have hyzEq : y = z := ih hv
      subst z
      exact (hv x hxy.symm).elim

theorem oldPartGraph_none_isolated {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) : (oldPartGraph G u v).IsIsolated none := by
  intro w h
  change ((G.map (oldVertexEmbedding V)).deleteEdges {s(some u, some v)}).Adj none w at h
  have hMapped := (SimpleGraph.deleteEdges_adj.mp h).1
  rcases (SimpleGraph.map_adj (oldVertexEmbedding V) G none w).mp hMapped with
    ⟨a, b, hab, ha, hb⟩
  cases ha

theorem not_reachable_from_oldPart_to_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v x : V) :
    ¬ (oldPartGraph G u v).Reachable (some x) none := by
  intro h
  have hEq := Reachable.eq_of_isolated_right (oldPartGraph G u v) h
    (oldPartGraph_none_isolated G u v)
  cases hEq

private theorem subdivideGraph_new_adj_left {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    (subdivideGraph G u v).Adj (some u) none := by
  apply (SimpleGraph.sup_adj ..).2
  left
  apply (SimpleGraph.sup_adj ..).2
  right
  simp [SimpleGraph.edge_adj]

private theorem subdivideGraph_new_adj_right {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    (subdivideGraph G u v).Adj none (some v) := by
  apply (SimpleGraph.sup_adj ..).2
  right
  simp [SimpleGraph.edge_adj]

private theorem subdivideGraph_edge_reachable {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V) (hab : G.Adj a b) :
    (subdivideGraph G u v).Reachable (some a) (some b) := by
  classical
  have hMap : (G.map (oldVertexEmbedding V)).Adj (some a) (some b) := by
    rw [SimpleGraph.map_adj]
    exact ⟨a, b, hab, rfl, rfl⟩
  by_cases hSelected : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp hSelected with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
    · simpa [hau, hbv] using
        (subdivideGraph_new_adj_left G u v).reachable.trans
          (subdivideGraph_new_adj_right G u v).reachable
    · simpa [hav, hbu] using
        (subdivideGraph_new_adj_right G u v).symm.reachable.trans
          (subdivideGraph_new_adj_left G u v).symm.reachable
  · have hNotRemoved : s(some a, some b) ∉ ({s(some u, some v)} : Set (Sym2 (Option V))) := by
      intro h
      apply hSelected
      apply Sym2.map.injective (oldVertexEmbedding V).injective
      simpa using h
    have hAdj : (subdivideGraph G u v).Adj (some a) (some b) := by
      apply (SimpleGraph.sup_adj ..).2
      left
      apply (SimpleGraph.sup_adj ..).2
      left
      exact SimpleGraph.deleteEdges_adj.mpr ⟨hMap, hNotRemoved⟩
    exact hAdj.reachable

theorem subdivideGraph_reachable_old_vertices {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V)
    (h : G.Reachable a b) :
    (subdivideGraph G u v).Reachable (some a) (some b) := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hxy hyz ih =>
      exact (subdivideGraph_edge_reachable G u v x y hxy).trans ih

theorem connected_subdivideGraph_of_connected {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (hG : G.Connected) :
    (subdivideGraph G u v).Connected := by
  constructor
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.rfl
      | some b =>
        exact (subdivideGraph_new_adj_left G u v).symm.reachable.trans
          (subdivideGraph_reachable_old_vertices G u v u b (hG.preconnected u b))
    | some a =>
      cases b with
      | none =>
        exact (subdivideGraph_reachable_old_vertices G u v a u
          (hG.preconnected a u)).trans (subdivideGraph_new_adj_left G u v).reachable
      | some b =>
        exact subdivideGraph_reachable_old_vertices G u v a b (hG.preconnected a b)

theorem edgeSet_subdivideGraph_ncard {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (hadj : G.Adj u v) :
    (subdivideGraph G u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  let old := oldPartGraph G u v
  let first := old ⊔ SimpleGraph.edge (some u) none
  let selected : Sym2 (Option V) := s(some u, some v)
  have hmap : (G.map (oldVertexEmbedding V)).edgeSet =
      (oldVertexEmbedding V).sym2Map '' G.edgeSet :=
    SimpleGraph.edgeSet_map (oldVertexEmbedding V) G
  have hmapInjective : Function.Injective (oldVertexEmbedding V).sym2Map :=
    (oldVertexEmbedding V).sym2Map.injective
  have hmapCard : (G.map (oldVertexEmbedding V)).edgeSet.ncard = G.edgeSet.ncard := by
    rw [hmap]
    exact Set.ncard_image_of_injective G.edgeSet hmapInjective
  have hselected : selected ∈ (G.map (oldVertexEmbedding V)).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
    exact ⟨u, v, hadj, rfl, rfl⟩
  have hOldSet : old.edgeSet = (G.map (oldVertexEmbedding V)).edgeSet \ {selected} := by
    dsimp [old, oldPartGraph, selected]
    rw [SimpleGraph.edgeSet_deleteEdges]
  have hOldCard : old.edgeSet.ncard + 1 = G.edgeSet.ncard := by
    rw [hOldSet, Set.ncard_sdiff_singleton_add_one hselected, hmapCard]
  have hFirstDisjoint : Disjoint old.edgeSet (SimpleGraph.edge (some u) none).edgeSet := by
    rw [SimpleGraph.edgeSet_edge_of_ne (Option.some_ne_none u)]
    apply Set.disjoint_singleton_right.mpr
    intro hmem
    have hadjOld : old.Adj (some u) none := by
      rw [SimpleGraph.mem_edgeSet] at hmem
      exact hmem
    exact (oldPartGraph_none_isolated G u v) (some u) hadjOld.symm
  have hFirstCard : first.edgeSet.ncard = old.edgeSet.ncard + 1 := by
    change (old ⊔ SimpleGraph.edge (some u) none).edgeSet.ncard = _
    rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hFirstDisjoint]
    simp [SimpleGraph.edgeSet_edge_of_ne (Option.some_ne_none u)]
  have hSecondDisjoint : Disjoint first.edgeSet (SimpleGraph.edge (some v) none).edgeSet := by
    rw [SimpleGraph.edgeSet_edge_of_ne (Option.some_ne_none v)]
    apply Set.disjoint_singleton_right.mpr
    intro hmem
    have hadjFirst : first.Adj (some v) none := by
      rw [SimpleGraph.mem_edgeSet] at hmem
      exact hmem
    rcases (SimpleGraph.sup_adj old (SimpleGraph.edge (some u) none) (some v) none).mp
        hadjFirst with hadjOld | hadjNew
    · exact (oldPartGraph_none_isolated G u v) (some v) hadjOld.symm
    · simp [SimpleGraph.edge_adj] at hadjNew
      exact huv hadjNew.symm
  have hSecondCard : (first ⊔ SimpleGraph.edge (some v) none).edgeSet.ncard =
      first.edgeSet.ncard + 1 := by
    rw [SimpleGraph.edgeSet_sup, Set.ncard_union_eq hSecondDisjoint]
    simp [SimpleGraph.edgeSet_edge_of_ne (Option.some_ne_none v)]
  have hresult : (subdivideGraph G u v).edgeSet.ncard = G.edgeSet.ncard + 1 := by
    change (first ⊔ SimpleGraph.edge (some v) none).edgeSet.ncard = _
    rw [hSecondCard, hFirstCard]
    omega
  exact hresult

theorem isTree_subdivideGraph_of_isTree {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (hG : G.IsTree) (hadj : G.Adj u v) :
    (subdivideGraph G u v).IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).2
  constructor
  · exact connected_subdivideGraph_of_connected G u v hG.connected
  · have hcount := edgeSet_subdivideGraph_ncard G u v huv hadj
    calc
      (subdivideGraph G u v).edgeSet.ncard + 1 = G.edgeSet.ncard + 1 + 1 := by rw [hcount]
      _ = Nat.card V + 1 := by rw [hG.ncard_edgeSet_add_one]
      _ = Nat.card (Option V) := by rw [Finite.card_option]

def attachLeafEdgeSet {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x : V) : Finset (Sym2 (Option V)) :=
  liftEdgeSet E ∪ {s(none, some x)}

def edgeEditSet {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (removed added : Finset (Sym2 (Option V))) :
    Finset (Sym2 (Option V)) :=
  (liftEdgeSet E \ removed) ∪ added

def addedStarEdges {V : Type*} [DecidableEq V] (vertices : Finset V) :
    Finset (Sym2 (Option V)) :=
  vertices.image (fun v => (s(none, some v) : Sym2 (Option V)))

private theorem newVertexEdge_injective {V : Type*} :
    Function.Injective (fun v : V => (s(none, some v) : Sym2 (Option V))) := by
  intro a b h
  rcases Sym2.eq_iff.mp h with ⟨_, hSome⟩ | ⟨hNone, _⟩
  · exact Option.some.inj hSome
  · cases hNone

theorem addedStarEdges_disjoint_of_vertex_disjoint {V : Type*} [DecidableEq V]
    (A B : Finset V) (hAB : Disjoint A B) :
    Disjoint (addedStarEdges A) (addedStarEdges B) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  rcases Finset.mem_image.mp heA with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp heB with ⟨b, hb, hbeq⟩
  have hab : a = b := newVertexEdge_injective hbeq.symm
  subst b
  exact (Finset.disjoint_left.mp hAB) ha hb

theorem edgeDegree_liftEdgeSet_some {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x : V) :
    edgeDegree (liftEdgeSet E) (some x) = edgeDegree E x := by
  have hsome : Function.Injective (some : V → Option V) := by
    intro a b h
    exact Option.some.inj h
  unfold edgeDegree liftEdgeSet
  rw [Finset.filter_image]
  rw [Finset.card_image_of_injective _ (Sym2.map.injective hsome)]
  congr 1
  ext e
  simp [Sym2.mem_map]

theorem liftEdgeSet_no_none {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {e : Sym2 (Option V)} (he : e ∈ liftEdgeSet E) :
    none ∉ e := by
  rcases Finset.mem_image.mp he with ⟨e, _, rfl⟩
  intro hnone
  rcases Sym2.mem_map.mp hnone with ⟨x, _, hx⟩
  cases hx

theorem subdivideEdgeSet_new_degree {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) (huv : u ≠ v) :
    edgeDegree (subdivideEdgeSet E u v) none = 2 := by
  let e₁ : Sym2 (Option V) := s(none, some u)
  let e₂ : Sym2 (Option V) := s(none, some v)
  have hOld :
      ((liftEdgeSet E).erase (s(some u, some v))).filter (fun e => none ∈ e) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    rcases Finset.mem_erase.mp he with ⟨_, he⟩
    rcases Finset.mem_image.mp he with ⟨e, _, rfl⟩
    intro hnone
    rcases Sym2.mem_map.mp hnone with ⟨x, _, hx⟩
    cases hx
  have h₁ : none ∈ e₁ := Sym2.mem_mk_left _ _
  have h₂ : none ∈ e₂ := Sym2.mem_mk_left _ _
  have hne : e₁ ≠ e₂ := by
    intro h
    have heq : s(none, some u) = s(none, some v) := by
      simpa [e₁, e₂] using h
    rcases Sym2.eq_iff.mp heq with ⟨_, hsome⟩ | ⟨hbad, _⟩
    · exact huv (Option.some.inj hsome)
    · cases hbad
  have hAll : ({e₁, e₂} : Finset (Sym2 (Option V))).filter
      (fun e => none ∈ e) = {e₁, e₂} := by
    simp [h₁, h₂]
  have hCard : ({e₁, e₂} : Finset (Sym2 (Option V))).card = 2 := by
    simp [hne]
  change edgeDegree (subdivideEdgeSet E u v) none = 2
  unfold edgeDegree subdivideEdgeSet
  rw [Finset.filter_union, hOld]
  simp only [Finset.empty_union]
  rw [hAll]
  simpa [e₁, e₂] using hCard

theorem attachLeafEdgeSet_new_degree {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x : V) :
    edgeDegree (attachLeafEdgeSet E x) none = 1 := by
  have hOld : (liftEdgeSet E).filter (fun e => none ∈ e) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he
    rcases Finset.mem_image.mp he with ⟨e, _, rfl⟩
    intro hnone
    rcases Sym2.mem_map.mp hnone with ⟨y, _, hy⟩
    cases hy
  unfold edgeDegree attachLeafEdgeSet
  rw [Finset.filter_union, hOld]
  rw [Finset.filter_singleton]
  simp

theorem attachLeafEdgeSet_degree_at_attachment {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x : V) :
    edgeDegree (attachLeafEdgeSet E x) (some x) = edgeDegree E x + 1 := by
  let newEdge : Sym2 (Option V) := s(none, some x)
  have hNewFiltered : ({newEdge} : Finset (Sym2 (Option V))).filter
      (fun e => some x ∈ e) = {newEdge} := by
    simp [newEdge]
  have hDisjoint : Disjoint
      (liftEdgeSet E |>.filter fun e => some x ∈ e) {newEdge} := by
    rw [Finset.disjoint_singleton_right]
    intro he
    have hNoNone := liftEdgeSet_no_none E ((Finset.mem_filter.mp he).1)
    have hMem : none ∈ newEdge := by simp [newEdge]
    exact hNoNone hMem
  unfold edgeDegree attachLeafEdgeSet
  rw [Finset.filter_union, hNewFiltered]
  rw [Finset.card_union_of_disjoint hDisjoint]
  have hdeg := edgeDegree_liftEdgeSet_some E x
  unfold edgeDegree at hdeg
  rw [hdeg]
  simp [Finset.card_singleton]

theorem attachLeafEdgeSet_degree_of_ne {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (x y : V) (hyx : y ≠ x) :
    edgeDegree (attachLeafEdgeSet E x) (some y) = edgeDegree E y := by
  have hNewFiltered :
      ({s(none, some x)} : Finset (Sym2 (Option V))).filter
        (fun e => some y ∈ e) = ∅ := by
    simp [hyx]
  unfold edgeDegree attachLeafEdgeSet
  rw [Finset.filter_union, hNewFiltered, Finset.union_empty]
  exact edgeDegree_liftEdgeSet_some E y

theorem subdivideEdgeSet_degree_of_ne {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v x : V)
    (hselected : s(u, v) ∈ E) (hxu : x ≠ u) (hxv : x ≠ v) :
    edgeDegree (subdivideEdgeSet E u v) (some x) = edgeDegree E x := by
  let selected : Sym2 (Option V) := s(some u, some v)
  have hselectedLift : selected ∈ liftEdgeSet E := by
    apply Finset.mem_image.mpr
    refine ⟨s(u, v), hselected, ?_⟩
    simp [selected]
  have hselectedNotIncident : ¬ some x ∈ selected := by
    simp [selected, hxu, hxv]
  have hselectedNotFiltered :
      selected ∉ (liftEdgeSet E).filter (fun e => some x ∈ e) := by
    intro h
    exact hselectedNotIncident (Finset.mem_filter.mp h).2
  have hNewNotIncident :
      ({s(none, some u), s(none, some v)} : Finset (Sym2 (Option V))).filter
        (fun e => some x ∈ e) = ∅ := by
    simp [hxu, hxv]
  unfold edgeDegree subdivideEdgeSet
  rw [Finset.filter_union, Finset.filter_erase, hNewNotIncident, Finset.union_empty]
  rw [Finset.erase_eq_of_notMem hselectedNotFiltered]
  exact edgeDegree_liftEdgeSet_some E x

theorem subdivideEdgeSet_degree_endpoint {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v x : V) (huv : u ≠ v)
    (hselected : s(u, v) ∈ E) (hx : x = u ∨ x = v) :
    edgeDegree (subdivideEdgeSet E u v) (some x) = edgeDegree E x := by
  let selected : Sym2 (Option V) := s(some u, some v)
  let newx : Sym2 (Option V) := s(none, some x)
  have hselectedLift : selected ∈ liftEdgeSet E := by
    apply Finset.mem_image.mpr
    exact ⟨s(u, v), hselected, by simp [selected]⟩
  have hselectedIncident : some x ∈ selected := by
    rcases hx with hxu | hxv
    · rw [hxu]
      exact Sym2.mem_mk_left _ _
    · rw [hxv]
      exact Sym2.mem_mk_right _ _
  have hselectedFiltered :
      selected ∈ (liftEdgeSet E).filter (fun e => some x ∈ e) :=
    Finset.mem_filter.mpr ⟨hselectedLift, hselectedIncident⟩
  have hNewFiltered :
      ({s(none, some u), s(none, some v)} : Finset (Sym2 (Option V))).filter
          (fun e => some x ∈ e) = {newx} := by
    rcases hx with hxu | hxv
    · have hOwn : some u ∈ s(none, some u) := Sym2.mem_mk_right _ _
      have hOther : ¬ some u ∈ s(none, some v) := by
        intro hmem
        rcases Sym2.mem_iff'.mp hmem with hbad | heq
        · cases hbad
        · exact huv (Option.some.inj heq)
      simp only [Finset.filter_insert]
      simp [newx, hxu, hOwn, hOther, Finset.filter_singleton]
    · have hOwn : some v ∈ s(none, some v) := Sym2.mem_mk_right _ _
      have hOther : ¬ some v ∈ s(none, some u) := by
        intro hmem
        rcases Sym2.mem_iff'.mp hmem with hbad | heq
        · cases hbad
        · exact huv.symm (Option.some.inj heq)
      simp only [Finset.filter_insert]
      simp [newx, hxv, hOwn, hOther, Finset.filter_singleton]
  have hDisjoint : Disjoint
      (((liftEdgeSet E).filter (fun e => some x ∈ e)).erase selected)
      {newx} := by
    rw [Finset.disjoint_singleton_right]
    intro he
    have hLift : newx ∈ liftEdgeSet E :=
      (Finset.mem_filter.mp (Finset.mem_erase.mp he).2).1
    have hNoNone := liftEdgeSet_no_none E hLift
    have hMem : none ∈ newx := by
      simp [newx]
    exact hNoNone hMem
  unfold edgeDegree subdivideEdgeSet
  rw [Finset.filter_union, Finset.filter_erase, hNewFiltered]
  rw [Finset.card_union_of_disjoint hDisjoint]
  rw [Finset.card_erase_of_mem hselectedFiltered]
  simp only [Finset.card_singleton]
  have hdeg := edgeDegree_liftEdgeSet_some E x
  unfold edgeDegree at hdeg
  rw [← hdeg]
  have hCardPos : 0 < ((liftEdgeSet E).filter (fun e => some x ∈ e)).card :=
    Finset.card_pos.mpr ⟨selected, hselectedFiltered⟩
  omega

theorem subdivideEdgeSet_degree_left {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) (huv : u ≠ v)
    (hselected : s(u, v) ∈ E) :
    edgeDegree (subdivideEdgeSet E u v) (some u) = edgeDegree E u :=
  subdivideEdgeSet_degree_endpoint E u v u huv hselected (Or.inl rfl)

theorem subdivideEdgeSet_degree_right {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) (u v : V) (huv : u ≠ v)
    (hselected : s(u, v) ∈ E) :
    edgeDegree (subdivideEdgeSet E u v) (some v) = edgeDegree E v :=
  subdivideEdgeSet_degree_endpoint E u v v huv hselected (Or.inr rfl)

theorem edgeEditSet_disjoint_of_sources_and_new_edges {V : Type*} [DecidableEq V]
    (E F : Finset (Sym2 V)) (removedE removedF addedE addedF : Finset (Sym2 (Option V)))
    (hEF : Disjoint E F) (hAdded : Disjoint addedE addedF)
    (hNewE : ∀ e ∈ addedE, none ∈ e) (hNewF : ∀ e ∈ addedF, none ∈ e) :
    Disjoint (edgeEditSet E removedE addedE) (edgeEditSet F removedF addedF) := by
  have hsome : Function.Injective (some : V → Option V) := by
    intro a b h
    exact Option.some.inj h
  have hmap : Function.Injective (Sym2.map (some : V → Option V)) :=
    Sym2.map.injective hsome
  have hLift : Disjoint (liftEdgeSet E) (liftEdgeSet F) := by
    rw [Finset.disjoint_left]
    intro e heE heF
    rcases Finset.mem_image.mp heE with ⟨eE, heEsrc, hEeq⟩
    rcases Finset.mem_image.mp heF with ⟨eF, heFsrc, hFeq⟩
    have heq : eE = eF := hmap (hEeq.trans hFeq.symm)
    rw [← heq] at heFsrc
    exact (Finset.disjoint_left.mp hEF) heEsrc heFsrc
  rw [Finset.disjoint_left]
  intro e heE heF
  rcases Finset.mem_union.mp heE with heEOld | heENew
  · rcases Finset.mem_union.mp heF with heFOld | heFNew
    · exact (Finset.disjoint_left.mp hLift) (Finset.mem_sdiff.mp heEOld).1
        (Finset.mem_sdiff.mp heFOld).1
    · have hNoNone := liftEdgeSet_no_none E (Finset.mem_sdiff.mp heEOld).1
      exact hNoNone (hNewF e heFNew)
  · rcases Finset.mem_union.mp heF with heFOld | heFNew
    · have hNoNone := liftEdgeSet_no_none F (Finset.mem_sdiff.mp heFOld).1
      exact hNoNone (hNewE e heENew)
    · exact (Finset.disjoint_left.mp hAdded) heENew heFNew

#print axioms subdivideEdgeSet_new_degree
#print axioms oldPartGraph_none_isolated
#print axioms not_reachable_from_oldPart_to_none
#print axioms subdivideGraph_reachable_old_vertices
#print axioms connected_subdivideGraph_of_connected
#print axioms edgeSet_subdivideGraph_ncard
#print axioms isTree_subdivideGraph_of_isTree
#print axioms attachLeafEdgeSet_new_degree
#print axioms attachLeafEdgeSet_degree_at_attachment
#print axioms attachLeafEdgeSet_degree_of_ne
#print axioms edgeDegree_liftEdgeSet_some
#print axioms liftEdgeSet_no_none
#print axioms subdivideEdgeSet_degree_of_ne
#print axioms subdivideEdgeSet_degree_endpoint
#print axioms subdivideEdgeSet_degree_left
#print axioms subdivideEdgeSet_degree_right
#print axioms addedStarEdges_disjoint_of_vertex_disjoint
#print axioms edgeEditSet_disjoint_of_sources_and_new_edges

end MiklosK5
