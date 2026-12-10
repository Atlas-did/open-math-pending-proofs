import Mathlib

/-!
# A 12-vertex (5,5)-triangle-regular graph

This file formalizes the finite-witness component of a published counterexample
to Sheffield--Xi's Conjecture 1
(`Graphs With the Same Edge Count in Each Neighborhood`, arXiv:2507.14473):
a finite 5-regular graph on 12 vertices in which every open neighborhood
induces exactly 5 edges.

The graph has been independently checked in Python to be the Cayley graph of
the alternating group A4, with adjacency g⁻¹h ∈ S and connection set
S = {[0,2,3,1], [0,3,1,2], [1,0,3,2], [1,2,0,3], [2,0,1,3]}.
These are lists of permutation images, NOT cycle notation. The vertex
list below is A4 in lexicographic order; the edge list is the corresponding
Cayley graph.  The subgraph induced on S is a 5-cycle.

Conjecture 1 asserted that every pair (r,c) realized by a finite graph is
also realized by a finite abelian Cayley graph. This statement has already
been refuted by Ma and Zhang (2026), who prove that no finite abelian group
admits a symmetric 5-element connection set with c = 5. This file certifies
only the finite graph witness, not the abelian obstruction or the full
counterexample.

The explicit finite graph is certified both with a computable `edgeFinset.card`
predicate and with the unfolded predicate body of REUF2F's `edgeSet.ncard`
statement. The upstream REUF2F module is not imported. The group interpretation
and arbitrary-order abelian exclusion are not Lean theorems in this file.

The witness below is checked by the Lean kernel with `decide`: the only
axioms used are `propext`, `Classical.choice` and `Quot.sound`.
-/

open SimpleGraph

namespace SheffieldA4

/-- The vertex set: the twelve even permutations of `Fin 4`, in lexicographic order. -/
def verts : List (Fin 4 → Fin 4) :=
  [ ![0,1,2,3], ![0,2,3,1], ![0,3,1,2], ![1,0,3,2], ![1,2,0,3], ![1,3,2,0],
    ![2,0,1,3], ![2,1,3,0], ![2,3,0,1], ![3,0,2,1], ![3,1,0,2], ![3,2,1,0] ]

/-- The 30 edges of the Cayley graph, as pairs of vertex indices. -/
def edges : List (Fin 12 × Fin 12) :=
  [(0,1),(0,2),(0,3),(0,4),(0,6),
   (1,2),(1,6),(1,8),(1,9),
   (2,3),(2,9),(2,10),
   (3,4),(3,5),(3,10),
   (4,5),(4,6),(4,7),
   (5,7),(5,10),(5,11),
   (6,7),(6,8),
   (7,8),(7,11),
   (8,9),(8,11),
   (9,10),(9,11),
   (10,11)]

/-- The candidate graph: adjacency is membership in the edge list, symmetrized. -/
def G : SimpleGraph (Fin 12) :=
  SimpleGraph.fromRel fun i j => (i, j) ∈ edges

/-- Finite-computable triangle-regularity using edge finsets. -/
def IsTriangleRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r c : ℕ) : Prop :=
  (∀ v, G.degree v = r) ∧ ∀ v, (G.induce (G.neighborSet v)).edgeFinset.card = c

instance : DecidableRel G.Adj := by
  unfold G
  infer_instance

/-- The graph is 5-regular and every neighborhood induces exactly five edges. -/
theorem isTriangleRegular : IsTriangleRegular G 5 5 := by
  constructor
  · intro v
    decide +revert
  · intro v
    decide +revert

/-- The same finite witness using REUF2F's predicate body. This statement
does not import the upstream conjecture or prove the abelian exclusion. -/
theorem isTriangleRegular_as_stated :
    G.IsRegularOfDegree 5 ∧ ∀ v, (G.induce (G.neighborSet v)).edgeSet.ncard = 5 := by
  constructor
  · intro v
    exact isTriangleRegular.1 v
  · intro v
    simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using
      isTriangleRegular.2 v

end SheffieldA4

#print axioms SheffieldA4.isTriangleRegular
#print axioms SheffieldA4.isTriangleRegular_as_stated
