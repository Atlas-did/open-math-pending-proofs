import Mathlib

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

theorem some_mem_subdivideList {V : Type*} (A B : List V) (u v a : V) :
    some a ∈ subdivideList A B u v ↔ a ∈ A ++ u :: v :: B := by
  induction A with
  | nil => simp [subdivideList]
  | cons b A ih => simp [subdivideList, ih]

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

end MiklosK5
