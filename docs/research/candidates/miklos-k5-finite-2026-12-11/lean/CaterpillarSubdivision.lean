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
def subdivideList {V : Type*} (A B : List V) (u v : V) : List (Option V) :=
  A.map some ++ [some u, none, some v] ++ B.map some

theorem IsBackbone.nodup {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) : P.Nodup := h.1

theorem IsBackbone.chain {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) : ChainAdj G P := h.2.1

theorem IsBackbone.dominated {V : Type*} {G : SimpleGraph V} {P : List V}
    (h : IsBackbone G P) {x : V} (hx : x ∉ P) :
    ∃ p ∈ P, G.Adj x p := h.2.2 x hx

end MiklosK5
