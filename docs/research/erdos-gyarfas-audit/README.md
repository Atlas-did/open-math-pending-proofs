# Erdős–Gyárfás: independent audit, 2026-12-09

This audit supplements the parallel research record. It is a reproduction and scope review,
not an Erdős–Gyárfás counterexample, a new world record, or a platform-accepted contribution.

## Concrete verification

Later engineering follow-up: [the existing de Vallibus 104 Lean certificate was
freshly recompiled](../../verification/eg-devallibus104-2026-12-09/README.md), with
exact source bytes, ten axiom outputs, exit code, elapsed time and resource
measurements archived. [The 168-point feasibility probe](../../verification/eg-168-feasibility-2026-12-09/README.md)
is explicitly limited to a root-zero Boolean Lean search; it is not a completed
Mathlib graph theorem.

| Graph | Vertices | Planar / cubic / vertex connectivity | C4 | C8 | C16 |
|---|---:|---|---:|---:|---:|
| Truncated icosahedron C60 | 60 | yes / yes / 3 | 0 | 0 | 870 |
| Cube with every vertex replaced by H7 | 56 | yes / yes / 3 | 0 | 0 | 190 |
| Supplied de Vallibus graph | 104 | yes / yes / 3 | 0 | 0 | 0 |
| Supplied C24 + H7 graph | 168 | yes / yes / 3 | 0 | 0 | 0 |

Counts are undirected simple cycles, once up to rotation and reversal. The DFS is exhaustive
only through length 16. The graph identification, planarity, connectivity and these counts
are Python checks, not claims of Lean formalization. NetworkX's separate bounded-cycle
enumerator also returned C5=12, C6=20 and no other cycles through 8 for C60.

`TruncatedIcosahedron60.lean` proves `cubic` and `no_C8` for its explicit graph on `Fin 60`.
Every Mathlib `Walk.IsCycle` is covered by a proved soundness bridge to a finite trail search;
ordinary `decide` checks that no length-eight closed trail exists. The generator is untrusted.
Lean 4.36.0 compilation exited 0 in 72.54 seconds. The printed axiom lists contain exactly
`propext`, `Classical.choice`, and `Quot.sound`. The file does not formalize the graph's planar
embedding or its identification as the truncated icosahedron.

## Reproduce

```text
python audit_graphs.py
python generate_c60_lean.py --output TruncatedIcosahedron60.lean
lake env lean TruncatedIcosahedron60.lean
```

The Python audit needs NetworkX. For Lean, run in an existing Lean 4.36.0 / Mathlib 4.36.0
project or copy the Lean file there. The generator and graph-audit script live together;
the input graph6 files are under `data/`. The audit writes results beside its script.

## Source corrections

1. Ducoffe–Dumitru, [arXiv:2609.28594](https://arxiv.org/abs/2609.28594), **Theorem 3.7**, explicitly
   proves `|V₃| ≥ 2n/3 + 1` for a general minimal counterexample. Thus the integer form
   `|V₃| ≥ ceil((2n+3)/3)` has a source. This is a lower bound, not a claim of sharp equality.
   The pasted report's rejection of the additive form should be reversed.
2. Their contraction-based results, including Lemma 2.1 and Theorem 3.7, must not be transferred
   automatically to minimal counterexamples inside the cubic or bipartite classes. The paper
   explicitly warns that these classes are not closed under edge contraction (Section 2).
3. Heckman–Krakovski proved the conjecture for **3-connected cubic planar graphs** in 2013,
   [DOI 10.37236/3252](https://doi.org/10.37236/3252). Rehwaldt's 2026 manuscript claims a sharper
   cutoff of 32 and arbitrary connectivity. Those are different claims and levels of status.
4. Rehwaldt's archived [v1.0.1 source](https://zenodo.org/records/24642730),
   `paper1_planar/lean/PlanarEG/MainTheorems.lean`, expressly describes its main declarations as
   **Certified Component & Finite-Certificate Assembly Theorems**. The header says they do
   **NOT** internalize planar topology, block/cut-cap existence, graph-to-token maps,
   enumeration completeness or cycle-preserving quotient lifts. These steps are left to
   the manuscript. We inspected the declaration: it is a conjunction of component claims,
   not the full universal planar cubic cycle theorem. No complete independent audit or
   fresh build of this whole artifact is claimed here.
5. In the supplied 104-vertex source, `deVallibus104_euler_sphere` states the arithmetic equality
   `104 - edge_count + face_count = 2`. Supporting rotation, face-orbit and dart-partition
   certificates are present, but the equality alone is not a topological planarity theorem.
   The C4/C8/C16 and C32 declarations do use Mathlib `Walk.IsCycle`.
6. A 104-vertex construction is an **upper bound** on the minimum order. It does not by itself
   prove that 104 is the absolute minimum, nor establish a current worldwide record by
   exhaustive literature review. An optimization restricted to a gadget library is narrower.

## Two hand arguments that prevent wasted search

### The H7 construction requires a girth assumption

“Planar cubic base plus a perfect matching that avoids every pentagon” is insufficient by
itself: the cube has no pentagons, so the matching requirement is vacuous. Its H7 expansion
above contains 190 C16s. Add at least the hypothesis that the base has girth at least five,
and apply the condition to **all** 5-cycles rather than just facial pentagons. Fullerenes
satisfy the girth requirement. Proving a general replacement theorem also needs the usual
projection argument: a simple crossing cycle visits each three-port block at most once.

### Every fullerene below 60 vertices contains a C8

For the conventional fullerene class (finite simple 3-connected cubic planar graphs whose
faces have size 5 or 6), Euler and the degree sum give exactly twelve pentagonal faces.

Two facial pentagons sharing an edge have an eight-edge outer boundary: delete their common
edge from both boundaries and join the two remaining four-edge paths. In a 3-connected
plane graph, distinct face boundaries intersect in at most an edge or a vertex, so the outer
boundary is a simple C8. In a cubic plane graph, two faces meeting at a vertex share one of
the three incident edges. Consequently, a C8-free fullerene has twelve vertex-disjoint
pentagons and at least `12 * 5 = 60` vertices. The C60 witness here is C8-free and attains
this lower bound. The graph-theoretic core and the counting step are now formalized in Lean:
[`PentagonC8.lean`](lean/PentagonC8.lean) proves that two 5-cycles sharing one
edge, with internally disjoint complementary 4-edge paths, contain a simple
8-cycle; [`FullereneLowerBound.lean`](lean/FullereneLowerBound.lean) proves the
Euler arithmetic (`3V = 2E`, `V + F = E + 2`, `5F5 + 6F6 = 2E` imply `F5 = 12`)
and that twelve pairwise disjoint 5-element faces force at least 60 vertices. The planar
face-intersection fact and Euler's formula remain explicit hypotheses, not
formalized topology. See the [audit report](../../verification/eg-pentagon-c8-2026-12-10/README.md).
Uniqueness of the 60-vertex example requires a further
classification and is not asserted by the counting argument.

This explains the small-order enumeration without extending it incorrectly to every fullerene.
The newer parallel notes already noticed the C60 exception; this audit adds independent
replay and a Mathlib certificate, not a novelty claim for the graph.

## Recommended next work

The two-pentagon boundary lemma and the 12×5=60 counting step are formalized, with the face
intersection hypotheses explicit. The remaining frontier is the planar input: a face-boundary
API, the face-intersection fact, and Euler's formula. Alternatively, examine a single missing
graph-level bridge in the planar manuscript's formalization (for example, completeness of the
graph-to-token map).
For original counterexample searches, require an exact finite target and validate **all**
powers `4,8,...,2^floor(log2 n)` for each graph. A 104-vertex graph avoiding 4/8/16 still has
potential cycle lengths 32 and 64; avoiding only 4/8/16 never makes it a conjecture counterexample.
No official platform target is claimed or submitted by this audit.
