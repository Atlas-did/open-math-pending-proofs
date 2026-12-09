import Mathlib

/-!
# Two pentagons sharing an edge yield a C8

This file formalizes the graph-theoretic core of the hand argument that a
fullerene below 60 vertices contains an 8-cycle.

Two pentagons share the edge `{u, v}`. Removing that shared edge leaves two
internally vertex-disjoint paths of length four from `u` to `v`. Concatenating
one path with the reverse of the other gives a closed walk of length eight, and
its support is nodup, so it is a simple 8-cycle.

The planar face-intersection input (two facial pentagons sharing an edge have
no other common vertex) is kept as an explicit hypothesis on the two paths.
This file does not formalize planar embeddings or face boundaries.
-/

open SimpleGraph

namespace SNC.PentagonC8

variable {V : Type*}

/-- Two pentagons sharing exactly the edge `{u, v}` give a simple 8-cycle.

`p` and `q` are the two complementary 4-edge paths from `u` to `v`; the shared
edge closes each path into a 5-cycle. `hdisj` says their internal vertices are
disjoint. The concatenation `p ++ q.reverse` is the outer boundary. -/
theorem two_pentagons_share_edge_yield_C8 (G : SimpleGraph V)
    {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hp_len : p.length = 4) (hq_len : q.length = 4)
    (hdisj : p.support.tail.Disjoint q.reverse.support.tail) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
  refine ⟨u, p.append q.reverse, ?_, ?_⟩
  · exact hp.isCycle_append hq.reverse hdisj (Or.inl (by omega))
  · simp [Walk.length_append, hp_len, hq_len]

/-- The same statement with the shared edge made explicit: if `p` and `q` are
the two 4-edge paths and `G.Adj u v`, then the union of the two 5-cycles
contains an 8-cycle. The adjacency is not needed for the concatenation itself;
it records that the shared edge exists in `G`. -/
theorem two_pentagons_share_edge_yield_C8' (G : SimpleGraph V)
    {u v : V} (_huv : G.Adj u v) (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hp_len : p.length = 4) (hq_len : q.length = 4)
    (hdisj : p.support.tail.Disjoint q.reverse.support.tail) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 :=
  two_pentagons_share_edge_yield_C8 G p q hp hq hp_len hq_len hdisj

/-- Contrapositive form used by the fullerene argument: a graph with no simple
8-cycle has no pair of pentagons sharing exactly one edge with internally
disjoint complementary 4-edge paths. -/
theorem no_C8_forbids_two_pentagons_sharing_edge
    (G : SimpleGraph V)
    (hno : ∀ (w : V) (c : G.Walk w w), c.IsCycle → c.length ≠ 8)
    {u v : V} (p q : G.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath)
    (hp_len : p.length = 4) (hq_len : q.length = 4)
    (hdisj : p.support.tail.Disjoint q.reverse.support.tail) : False := by
  obtain ⟨w, c, hc, hlen⟩ :=
    two_pentagons_share_edge_yield_C8 G p q hp hq hp_len hq_len hdisj
  exact hno w c hc hlen

#print axioms two_pentagons_share_edge_yield_C8
#print axioms no_C8_forbids_two_pentagons_sharing_edge

end SNC.PentagonC8

#print axioms SNC.PentagonC8.two_pentagons_share_edge_yield_C8
#print axioms SNC.PentagonC8.two_pentagons_share_edge_yield_C8'
#print axioms SNC.PentagonC8.no_C8_forbids_two_pentagons_sharing_edge
