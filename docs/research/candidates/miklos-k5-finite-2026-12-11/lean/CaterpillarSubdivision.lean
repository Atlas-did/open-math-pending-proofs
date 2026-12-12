import Mathlib
import MiklosK5.Lemma45EdgeEdit

/-!
A list-based interface for caterpillar backbones and the subdivision edit.
This file starts the formal layer that Lemma 4.5 needs: a backbone is a
simple path whose vertices dominate the graph.
-/

namespace MiklosK5

/-- Adjacency along a list. -/
inductive ChainAdj {V : Type*} (G : SimpleGraph V) : List V → Prop
  | nil : ChainAdj G []
  | single (x : V) : ChainAdj G [x]
  | cons {x y : V} {xs : List V} (h : G.Adj x y)
      (t : ChainAdj G (y :: xs)) : ChainAdj G (x :: y :: xs)

/-- A list is a caterpillar backbone of G if it is a simple path and every
vertex outside the list has a neighbour on the list. -/
def IsBackbone {V : Type*} (G : SimpleGraph V) (P : List V) : Prop :=
  P.Nodup ∧ ChainAdj G P ∧
    ∀ x : V, x ∉ P → ∃ p ∈ P, G.Adj x p

/-- The list obtained by inserting the new subdivision vertex between u and v
in a backbone written as A ++ u :: v :: B. -/
def subdivideList {V : Type*} : List V → List V → V → V → List (Option V)
  | [], B, u, v => [some u, none, some v] ++ B.map some
  | a :: A, B, u, v => some a :: subdivideList A B u v

theorem IsBackbone.nodup {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) : P.Nodup := h.1

theorem IsBackbone.chain {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) : ChainAdj G P := h.2.1

theorem IsBackbone.dominated {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) {x : V} (hx : x ∉ P) :
    ∃ p ∈ P, G.Adj x p := h.2.2 x hx

theorem subdivideGraph_adj_some_none {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    (subdivideGraph G u v).Adj (some u) none := by
  apply (SimpleGraph.sup_adj ..).2
  left
  apply (SimpleGraph.sup_adj ..).2
  right
  simp [SimpleGraph.edge_adj]

theorem subdivideGraph_adj_none_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v : V) :
    (subdivideGraph G u v).Adj none (some v) := by
  apply (SimpleGraph.sup_adj ..).2
  right
  simp [SimpleGraph.edge_adj]

theorem subdivideGraph_adj_some_some_of_ne {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (u v a b : V) (hab : G.Adj a b)
    (hne : s(a, b) ≠ s(u, v)) :
    (subdivideGraph G u v).Adj (some a) (some b) := by
  classical
  have hMap : (G.map (oldVertexEmbedding V)).Adj (some a) (some b) := by
    rw [SimpleGraph.map_adj]
    exact ⟨a, b, hab, rfl, rfl⟩
  have hNotRemoved : s(some a, some b) ∉
      ({s(some u, some v)} : Set (Sym2 (Option V))) := by
    intro h
    apply hne
    apply Sym2.map.injective (oldVertexEmbedding V).injective
    simpa using h
  apply (SimpleGraph.sup_adj ..).2
  left
  apply (SimpleGraph.sup_adj ..).2
  left
  exact SimpleGraph.deleteEdges_adj.mpr ⟨hMap, hNotRemoved⟩

theorem ChainAdj.map_some_subdivide {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {L : List V}
    (h : ChainAdj G L)
    (hno : ∀ a b : V, G.Adj a b → a ∈ L → b ∈ L → s(a, b) ≠ s(u, v)) :
    ChainAdj (subdivideGraph G u v) (L.map some) := by
  induction h with
  | nil => exact ChainAdj.nil
  | single x => exact ChainAdj.single (some x)
  | cons hab htail ih =>
      apply ChainAdj.cons
      · exact subdivideGraph_adj_some_some_of_ne G u v _ _ hab
          (hno _ _ hab (by simp) (by simp))
      · exact ih (fun a b hab' ha hb =>
          hno a b hab' (by simp [ha]) (by simp [hb]))

theorem subdivideList_chain_nil {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (B : List V) (u v : V)
    (hP : (u :: v :: B).Nodup) (h : ChainAdj G (u :: v :: B)) :
    ChainAdj (subdivideGraph G u v) (subdivideList ([] : List V) B u v) := by
  have hu_not : u ∉ v :: B := (List.nodup_cons.mp hP).1
  have htailNodup : (v :: B).Nodup := (List.nodup_cons.mp hP).2
  have hNo : ∀ a b : V, G.Adj a b → a ∈ v :: B → b ∈ v :: B →
      s(a, b) ≠ s(u, v) := by
    intro a b _ ha hb hEq
    rcases Sym2.eq_iff.mp hEq with ⟨hau, _⟩ | ⟨_, hbu⟩
    · subst a
      exact hu_not ha
    · subst b
      exact hu_not hb
  cases h with
  | cons _ htail =>
      have hmap := ChainAdj.map_some_subdivide (G := G) (u := u) (v := v)
        htail hNo
      exact ChainAdj.cons (subdivideGraph_adj_some_none G u v)
        (ChainAdj.cons (subdivideGraph_adj_none_some G u v) (by simpa using hmap))

theorem some_mem_subdivideList {V : Type*} (A B : List V) (u v a : V) :
    some a ∈ subdivideList A B u v ↔ a ∈ A ++ u :: v :: B := by
  induction A with
  | nil => simp [subdivideList]
  | cons b A ih => simp [subdivideList, ih]

theorem none_mem_subdivideList {V : Type*} (A B : List V) (u v : V) :
    none ∈ subdivideList A B u v := by
  induction A with
  | nil => simp [subdivideList]
  | cons a A ih => simp [subdivideList, ih]

theorem subdivideList_dominated {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : List V) (u v : V)
    (hdom : ∀ x : V, x ∉ A ++ u :: v :: B →
      ∃ p ∈ A ++ u :: v :: B, G.Adj x p) :
    ∀ x : Option V, x ∉ subdivideList A B u v →
      ∃ p ∈ subdivideList A B u v,
        (subdivideGraph G u v).Adj x p := by
  intro x hx
  cases x with
  | none => exact absurd (none_mem_subdivideList A B u v) hx
  | some y =>
      have hy : y ∉ A ++ u :: v :: B := by
        intro hy
        apply hx
        rw [some_mem_subdivideList]
        exact hy
      rcases hdom y hy with ⟨p, hp, hadj⟩
      refine ⟨some p, ?_, ?_⟩
      · rw [some_mem_subdivideList]
        exact hp
      · apply subdivideGraph_adj_some_some_of_ne G u v y p hadj
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hy (by simp)
        · exact hy (by simp)

theorem subdivideList_nodup {V : Type*} (A B : List V) (u v : V)
    (hP : (A ++ u :: v :: B).Nodup) : (subdivideList A B u v).Nodup := by
  induction A with
  | nil =>
      simp only [subdivideList]
      simp [List.nodup_cons] at hP ⊢
      exact ⟨hP.1, hP.2.1, hP.2.2.map (fun a b h => Option.some.inj h)⟩
  | cons a A ih =>
      have hhead : a ∉ A ++ u :: v :: B := (List.nodup_cons.mp hP).1
      have htail : (A ++ u :: v :: B).Nodup := (List.nodup_cons.mp hP).2
      simp only [subdivideList, List.nodup_cons]
      constructor
      · intro hmem
        exact hhead ((some_mem_subdivideList A B u v a).mp hmem)
      · exact ih htail


theorem subdivideList_dominated_nil {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (B : List V) (u v : V)
    (hdom : ∀ x : V, x ∉ u :: v :: B →
      ∃ p ∈ u :: v :: B, G.Adj x p) :
    ∀ x : Option V, x ∉ subdivideList ([] : List V) B u v →
      ∃ p ∈ subdivideList ([] : List V) B u v,
        (subdivideGraph G u v).Adj x p := by
  intro x hx
  cases x with
  | none => exact absurd (by simp [subdivideList]) hx
  | some y =>
      have hy : y ∉ u :: v :: B := by
        intro hy
        apply hx
        rw [some_mem_subdivideList]
        exact hy
      rcases hdom y hy with ⟨p, hp, hadj⟩
      refine ⟨some p, ?_, ?_⟩
      · rw [some_mem_subdivideList]
        exact hp
      · apply subdivideGraph_adj_some_some_of_ne G u v y p hadj
        intro hEq
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hy (by simp)
        · exact hy (by simp)

theorem IsBackbone.subdivide_nil {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (B : List V) (u v : V)
    (h : IsBackbone G (u :: v :: B)) :
    IsBackbone (subdivideGraph G u v) (subdivideList ([] : List V) B u v) := by
  refine ⟨?_, ?_, ?_⟩
  · exact subdivideList_nodup [] B u v h.nodup
  · exact subdivideList_chain_nil G B u v h.nodup h.chain
  · exact subdivideList_dominated_nil G B u v (fun x hx => h.dominated hx)


theorem subdivideList_chain {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : List V) (u v : V)
    (hP : (A ++ u :: v :: B).Nodup)
    (h : ChainAdj G (A ++ u :: v :: B)) :
    ChainAdj (subdivideGraph G u v) (subdivideList A B u v) := by
  revert h hP
  induction A with
  | nil =>
      intro hP h
      exact subdivideList_chain_nil G B u v hP h
  | cons a A ih =>
      intro hP h
      have hPtail : (A ++ u :: v :: B).Nodup := (List.nodup_cons.mp hP).2
      have ha_not : a ∉ A ++ u :: v :: B := (List.nodup_cons.mp hP).1
      cases A with
      | nil =>
          have h' : ChainAdj G (a :: u :: v :: B) := by simpa using h
          cases h' with
          | cons hau htail =>
              simp only [subdivideList]
              apply ChainAdj.cons
              · apply subdivideGraph_adj_some_some_of_ne G u v a u hau
                intro hEq
                rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ha_not (by simp [h1])
                · exact ha_not (by simp [h1])
              · exact subdivideList_chain_nil G B u v hPtail htail
      | cons b A' =>
          have h' : ChainAdj G (a :: b :: (A' ++ u :: v :: B)) := by simpa using h
          cases h' with
          | cons hab htail =>
              simp only [subdivideList]
              apply ChainAdj.cons
              · apply subdivideGraph_adj_some_some_of_ne G u v a b hab
                intro hEq
                rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact ha_not (by simp [h1])
                · exact ha_not (by simp [h1])
              · exact ih hPtail htail

theorem IsBackbone.subdivide {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (A B : List V) (u v : V)
    (h : IsBackbone G (A ++ u :: v :: B)) :
    IsBackbone (subdivideGraph G u v) (subdivideList A B u v) := by
  refine ⟨?_, ?_, ?_⟩
  · exact subdivideList_nodup A B u v h.nodup
  · exact subdivideList_chain G A B u v h.nodup h.chain
  · exact subdivideList_dominated G A B u v (fun x hx => h.dominated hx)

def attachLeafGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) : SimpleGraph (Option V) :=
  G.map (oldVertexEmbedding V) ⊔ SimpleGraph.edge none (some x)

theorem attachLeafGraph_adj_some_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x a b : V) :
    (attachLeafGraph G x).Adj (some a) (some b) ↔ G.Adj a b := by
  have hmap : (G.map (oldVertexEmbedding V)).Adj (some a) (some b) ↔ G.Adj a b := by
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, hadj, hu, hv⟩
      have hu' : u = a := Option.some.inj (by change some u = some a at hu; exact hu)
      have hv' : v = b := Option.some.inj (by change some v = some b at hv; exact hv)
      simpa [hu', hv'] using hadj
    · intro h
      exact ⟨a, b, h, by change some a = some a; rfl, by change some b = some b; rfl⟩
  rw [attachLeafGraph, SimpleGraph.sup_adj]
  constructor
  · rintro (h | h)
    · exact hmap.mp h
    · simp [SimpleGraph.edge_adj] at h
  · intro h
    exact Or.inl (hmap.mpr h)

theorem ChainAdj.map_some_attach {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) {L : List V} (h : ChainAdj G L) :
    ChainAdj (attachLeafGraph G x) (L.map some) := by
  induction h with
  | nil => exact ChainAdj.nil
  | single a => exact ChainAdj.single (some a)
  | cons hab htail ih =>
      exact ChainAdj.cons ((attachLeafGraph_adj_some_some G x _ _).2 hab) ih

theorem IsBackbone.attachLeaf {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (P : List V) (x : V) (hx : x ∈ P)
    (h : IsBackbone G P) :
    IsBackbone (attachLeafGraph G x) (P.map some) := by
  refine ⟨?_, ?_, ?_⟩
  · exact h.nodup.map (fun a b hab => Option.some.inj hab)
  · exact ChainAdj.map_some_attach G x h.chain
  · intro y hy
    cases y with
    | none =>
        refine ⟨some x, ?_, ?_⟩
        · simp [hx]
        · simp [attachLeafGraph, SimpleGraph.edge_adj]
    | some z =>
        have hz : z ∉ P := by
          intro hz
          apply hy
          simp [hz]
        rcases h.dominated hz with ⟨p, hp, hadj⟩
        refine ⟨some p, ?_, ?_⟩
        · simp [hp]
        · exact (attachLeafGraph_adj_some_some G x z p).2 hadj

/-- An edge u-v occurs on the backbone list P. -/
def EdgeInList {V : Type*} (P : List V) (u v : V) : Prop :=
  ∃ A B : List V, P = A ++ u :: v :: B

/-- G has a caterpillar backbone. -/
def IsCaterpillar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ P : List V, IsBackbone G P

theorem IsBackbone.subdivide_of_edge {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : List V} {u v : V}
    (h : IsBackbone G P) (he : EdgeInList P u v) :
    IsCaterpillar (subdivideGraph G u v) := by
  rcases he with ⟨A, B, rfl⟩
  exact ⟨subdivideList A B u v, IsBackbone.subdivide G A B u v h⟩

theorem IsBackbone.attachLeaf_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : List V} {x : V}
    (h : IsBackbone G P) (hx : x ∈ P) :
    IsCaterpillar (attachLeafGraph G x) :=
  ⟨P.map some, h.attachLeaf G P x hx⟩

/-- A selected edge of a candidate backbone. -/
structure SelectedEdge {V : Type*} (G : SimpleGraph V) (P : List V) where
  u : V
  v : V
  mem : EdgeInList P u v

theorem SelectedEdge.subdivide_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : List V} (S : SelectedEdge G P)
    (h : IsBackbone G P) :
    IsCaterpillar (subdivideGraph G S.u S.v) :=
  h.subdivide_of_edge S.mem

theorem subdivideList_eq_append {V : Type*} (A B : List V) (u v : V) :
    subdivideList A B u v =
      A.map some ++ [some u, none, some v] ++ B.map some := by
  induction A with
  | nil => simp [subdivideList]
  | cons a A ih =>
      simp [subdivideList, ih, List.cons_append, List.append_assoc]

/-- A backbone together with a chosen attachment vertex. -/
structure BackboneSelection {V : Type*} (G : SimpleGraph V) where
  P : List V
  backbone : IsBackbone G P
  x : V
  x_mem : x ∈ P

theorem BackboneSelection.attachLeaf_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (S : BackboneSelection G) :
    IsCaterpillar (attachLeafGraph G S.x) :=
  S.backbone.attachLeaf_caterpillar S.x_mem

/-- Data for the path obtained by adding one leaf at each end of a backbone.
The path itself is `left :: P ++ [right]`. -/
structure BackboneEndLegs {V : Type*} (G : SimpleGraph V) (P : List V) where
  left : V
  right : V
  left_not_mem : left ∉ P
  right_not_mem : right ∉ P
  left_head : ∃ a : V, P.head? = some a ∧ G.Adj left a
  right_last : ∃ b : V, P.getLast? = some b ∧ G.Adj b right
  distinct : left ≠ right

/-- The backbone-plus-end-legs list. -/
def BackboneEndLegs.path {V : Type*} {G : SimpleGraph V} {P : List V}
    (E : BackboneEndLegs G P) : List V :=
  E.left :: P ++ [E.right]

theorem ChainAdj.append_singleton {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : ChainAdj G P) {b right : V} (hlast : P.getLast? = some b)
    (hadj : G.Adj b right) : ChainAdj G (P ++ [right]) := by
  induction hP with
  | nil => simp at hlast
  | single x =>
      simp at hlast
      subst b
      simpa using ChainAdj.cons hadj (ChainAdj.single right)
  | cons hxy htail ih =>
      simp at hlast
      have ih' := ih hlast
      simpa [List.cons_append] using ChainAdj.cons hxy ih'

theorem ChainAdj.cons_of_head {V : Type*} {G : SimpleGraph V} {P : List V}
    (hP : ChainAdj G P) {left a : V} (hhead : P.head? = some a)
    (hadj : G.Adj left a) : ChainAdj G (left :: P) := by
  cases P with
  | nil => simp at hhead
  | cons b rest =>
      simp at hhead
      subst b
      exact ChainAdj.cons hadj hP

theorem BackboneEndLegs.path_chain {V : Type*} {G : SimpleGraph V} {P : List V}
    (E : BackboneEndLegs G P) (hP : IsBackbone G P) :
    ChainAdj G E.path := by
  rcases E.left_head with ⟨a, hhead, hleft⟩
  rcases E.right_last with ⟨b, hlast, hright⟩
  have hPapp : ChainAdj G (P ++ [E.right]) :=
    ChainAdj.append_singleton hP.chain hlast hright
  have hhead' : (P ++ [E.right]).head? = some a := by
    cases P with
    | nil => simp at hhead
    | cons c rest =>
        simp at hhead
        subst c
        simp
  rw [BackboneEndLegs.path]
  exact ChainAdj.cons_of_head hPapp hhead' hleft

theorem BackboneEndLegs.path_backbone {V : Type*} {G : SimpleGraph V} {P : List V}
    (E : BackboneEndLegs G P) (hP : IsBackbone G P) :
    IsBackbone G E.path := by
  refine ⟨?_, E.path_chain hP, ?_⟩
  · rw [BackboneEndLegs.path]
    have hleft : E.left ∉ P ++ [E.right] := by
      simp [E.left_not_mem, E.distinct]
    have hPright : (P ++ [E.right]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP.nodup, by simp, ?_⟩
      intro a ha b hb
      simp at hb
      subst b
      intro h
      exact E.right_not_mem (h ▸ ha)
    simp [hleft, hPright]
  · intro x hx
    have hxP : x ∉ P := by
      intro h
      exact hx (by simp [BackboneEndLegs.path, h])
    rcases hP.dominated hxP with ⟨p, hp, hadj⟩
    exact ⟨p, by simp [BackboneEndLegs.path, hp], hadj⟩

/-- A selected edge on the backbone-plus-end-legs path. -/
structure EndLegsSelectedEdge {V : Type*} (G : SimpleGraph V) (P : List V)
    (E : BackboneEndLegs G P) where
  u : V
  v : V
  mem : EdgeInList E.path u v

theorem EndLegsSelectedEdge.subdivide_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : List V} {E : BackboneEndLegs G P}
    (S : EndLegsSelectedEdge G P E) (hP : IsBackbone G P) :
    IsCaterpillar (subdivideGraph G S.u S.v) :=
  (E.path_backbone hP).subdivide_of_edge S.mem

/-- An attachment vertex on the backbone-plus-end-legs path. -/
structure EndLegsSelection {V : Type*} (G : SimpleGraph V) (P : List V)
    (E : BackboneEndLegs G P) where
  x : V
  x_mem : x ∈ E.path

theorem EndLegsSelection.attachLeaf_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {P : List V} {E : BackboneEndLegs G P}
    (S : EndLegsSelection G P E) (hP : IsBackbone G P) :
    IsCaterpillar (attachLeafGraph G S.x) :=
  (E.path_backbone hP).attachLeaf_caterpillar S.x_mem

/-- A complete external witness for one Lemma 4.5 edit: a backbone, its end
legs, a selected edge on the resulting path, and an attachment vertex. -/
structure SelectedPathWitness {V : Type*} (G : SimpleGraph V) where
  P : List V
  E : BackboneEndLegs G P
  backbone : IsBackbone G P
  u : V
  v : V
  edge_mem : EdgeInList E.path u v
  x : V
  x_mem : x ∈ E.path

theorem SelectedPathWitness.subdivide_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (W : SelectedPathWitness G) :
    IsCaterpillar (subdivideGraph G W.u W.v) :=
  (W.E.path_backbone W.backbone).subdivide_of_edge W.edge_mem

theorem SelectedPathWitness.attachLeaf_caterpillar {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (W : SelectedPathWitness G) :
    IsCaterpillar (attachLeafGraph G W.x) :=
  (W.E.path_backbone W.backbone).attachLeaf_caterpillar W.x_mem

theorem EdgeInList.left_mem {V : Type*} {P : List V} {u v : V}
    (h : EdgeInList P u v) : u ∈ P := by
  rcases h with ⟨A, B, rfl⟩
  simp

theorem EdgeInList.right_mem {V : Type*} {P : List V} {u v : V}
    (h : EdgeInList P u v) : v ∈ P := by
  rcases h with ⟨A, B, rfl⟩
  simp

theorem SelectedPathWitness.u_mem {V : Type*} {G : SimpleGraph V}
    (W : SelectedPathWitness G) : W.u ∈ W.E.path :=
  W.edge_mem.left_mem

theorem SelectedPathWitness.v_mem {V : Type*} {G : SimpleGraph V}
    (W : SelectedPathWitness G) : W.v ∈ W.E.path :=
  W.edge_mem.right_mem

def attachLeafHom {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x : V) :
    G →g attachLeafGraph G x where
  toFun := some
  map_rel' := by
    intro a b hab
    exact (attachLeafGraph_adj_some_some G x a b).2 hab

theorem attachLeafGraph_adj_none_some {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    (attachLeafGraph G x).Adj none (some x) := by
  simp [attachLeafGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj]

theorem connected_attachLeafGraph_of_connected {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) (hG : G.Connected) :
    (attachLeafGraph G x).Connected := by
  constructor
  intro a b
  cases a with
  | none =>
      cases b with
      | none => exact SimpleGraph.Reachable.rfl
      | some b =>
          exact (attachLeafGraph_adj_none_some G x).reachable.trans
            (SimpleGraph.Reachable.map (attachLeafHom G x) (hG.preconnected x b))
  | some a =>
      cases b with
      | none =>
          exact (SimpleGraph.Reachable.map (attachLeafHom G x)
            (hG.preconnected a x)).trans
            (attachLeafGraph_adj_none_some G x).symm.reachable
      | some b =>
          exact SimpleGraph.Reachable.map (attachLeafHom G x)
            (hG.preconnected a b)

theorem edgeSet_attachLeafGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    (attachLeafGraph G x).edgeSet =
      (G.map (oldVertexEmbedding V)).edgeSet ∪ {s(none, some x)} := by
  ext e
  simp [attachLeafGraph, SimpleGraph.sup_adj, SimpleGraph.map_adj,
    SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨rfl, _⟩)
    · exact Or.inr h
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr ⟨rfl, by simp⟩
    · exact Or.inl h

theorem edgeSet_attachLeafGraph_ncard {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) :
    (attachLeafGraph G x).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  rw [edgeSet_attachLeafGraph]
  have hdisj : (G.map (oldVertexEmbedding V)).edgeSet ∩ {s(none, some x)} = ∅ := by
    ext e
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    constructor
    · rintro ⟨hmap, rfl⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj] at hmap
      rcases hmap with ⟨a, b, _, ha, _⟩
      exact Option.some_ne_none a ha
    · intro h
      exact False.elim h
  have hmapcard : (G.map (oldVertexEmbedding V)).edgeSet.ncard = G.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_map]
    exact Set.ncard_image_of_injective _ (oldVertexEmbedding V).sym2Map.injective
  have h := Set.ncard_union_add_ncard_inter (G.map (oldVertexEmbedding V)).edgeSet
    ({s(none, some x)} : Set (Sym2 (Option V)))
  rw [hdisj, Set.ncard_empty, Set.ncard_singleton, hmapcard] at h
  omega

theorem isTree_attachLeafGraph_of_isTree {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (x : V) (hG : G.IsTree) :
    (attachLeafGraph G x).IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).2
  constructor
  · exact connected_attachLeafGraph_of_connected G x hG.connected
  · have hcount := edgeSet_attachLeafGraph_ncard G x
    calc
      (attachLeafGraph G x).edgeSet.ncard + 1 = G.edgeSet.ncard + 1 + 1 := by rw [hcount]
      _ = Nat.card V + 1 := by rw [hG.ncard_edgeSet_add_one]
      _ = Nat.card (Option V) := by rw [Finite.card_option]

end MiklosK5