# Optimized large-n threshold for caterpillar realizations (2026-12-12)

Status: proved at paper level, conditional on the paper's Lemmas 4.1, 4.3,
4.5, 5.1 and on Phase I. The concentration, capping, no-heavy-vertex, and
heavy-vertex rotation steps are proved in the notes; not Lean-formalized. This note does not claim a
complete new proof of Theorem 5.5.

## Setting

Fix k >= 5. Let D be a k x n tree degree matrix without common leaves.
Phase II of the paper constructs one backbone on a vertex set B of size m,
where m > 3n/4 (Lemma 5.1, rank 4). Let G be the graph of already-used
edges on B, and F its complement on B.

## Lemma 1 (parametric concentration)

Assume H+1 vertices have degree at least n/6 in G. Since every vertex has
degree at least 2k-1 in the full matrix, the total degree is at least

    (H+1)n/6 + (n-H-1)(2k-1).

It equals k(2n-2). Hence

    n(H-5)/6 <= (H+1)(2k-1) - 2k,

so for n > 6[(H+1)(2k-1)-2k]/(H-5) there are at most H such vertices.

## Lemma 2 (capping count)

Let H be as in Lemma 1. Excluding the special vertex v, at most H-1 other
vertices have degree at least n/6. Each contributes itself and at most two
capping neighbours, so there are at most 3(H-1) forbidden points.

A vertex w with n/6 <= deg_G(w) < 2n/3 has

    deg_F(w) >= m-1-deg_G(w) > 3n/4-1-2n/3 = n/12-1.

At n = 36H this is at least 3H+1, so after removing 3(H-1) forbidden
points at least 4 candidates remain; in particular at least 3. Among three
candidates at most two are backbone endpoints, so two can be chosen with at
most one endpoint.

## Lemma 3a (no heavy vertices, proved via Erdős)

If every u in B has deg_G(u) < n/6 and m >= 4k+5, then F is
Hamilton-connected. Indeed deg_F(u) > 3n/4-1-n/6 = 7n/12-1, so for
nonadjacent u,v,

    deg_F(u)+deg_F(v) > 7n/6-2 >= m+1

(the last inequality holds for n >= 25, which follows from m >= 4k+5).
Erdős's theorem (deg sum >= m+1 for nonadjacent pairs implies
Hamilton-connected) gives a Hamilton path between any prescribed
endpoints.

## Lemma 3 (Palmer extension, corrected)

The rotation step is valid after replacing E by F in the two incidence
conditions: choose consecutive w1,w2 with u1w1,u2w2 in F and w1w2 not a
capping edge. The 2-opt swap then removes the bad edge u1u2 and adds two
F-edges, so the bad-edge count drops by at least one. The counting of
A-to-B transitions and the 2H+9 forbidden pairs give existence. See
SINGLE-BACKBONE-PROOF-2026-12-12.md for the proof and the remaining
bookkeeping.


Under the capping conditions of Lemma 2, the paper's Palmer-type rotation
argument produces a Hamilton path in F between the two prescribed backbone
endpoints. This step is taken from the paper; it is the remaining gap in an
independent proof.

## Barrier: naive insertion through a specified edge is false

A natural reduction would remove a heavy vertex w, find a Hamilton path in
the remaining graph, and insert w across one capping edge. The following
7-vertex graph satisfies Erdős's condition (degree sum at least 8 for every
nonadjacent pair), yet it has no Hamilton path from 0 to 3 containing the
edge (1,6):

    adjacency (bits 0..6): 126, 125, 75, 55, 75, 75, 55
    edges: 01 02 03 04 05 06 12 13 14 15 16 23 26 34 35 46 56

So Hamilton-connectedness alone does not give a path through a prescribed
edge. The capping edges must be chosen existentially/adaptively, which is
exactly the role of the paper's Palmer rotation step. This is a genuine
barrier for a simple insertion proof, not just a missing citation.

## Barrier 2: even three arbitrary neighbours can fail

A weaker hope was that any three F-neighbours of w contain a pair that can
be made consecutive on some s-t Hamilton path. This is also false. A
random search over 7-vertex graphs satisfying Erdős's condition found a
graph with s=0, t=3 and N={1,2,4} for which no s-t Hamilton path has two
vertices of N consecutive. Thus the insertion pair cannot be selected by a
purely local counting rule on N; it must be produced by an adaptive
rotation (the paper's Palmer step).

## Remaining gap, stated precisely

Single-backbone lemma (heavy case): let F be the complement of G on B,
with at most H vertices of G-degree at least n/6, and all others of
F-degree at least 7n/12. Then F has an s-t Hamilton path.

The two barriers above show that neither a fixed capping edge nor an
arbitrary three-neighbour set suffices. What remains is exactly the
Palmer rotation process: starting from a cycle arrangement, repeatedly
swap arcs to eliminate non-F edges. Proving its termination under the
degree and forbidden-pair counts is the open graph-theoretic step.

## Proposition (v is not in a Phase II backbone)

Phase I constructs the legs of all colours outside the three shortest
backbones: the paper says that when the removed column has its 1 in a row
not corresponding to the three caterpillars, it adds a leg between v and
v_j with colour i. In those colours v is therefore a leaf, hence not a
backbone vertex. The three shortest backbones are constructed in Phase I.
Therefore Phase II operates on a set B with v not in B. The paper's later
phrase "if v is a backbone vertex in the current caterpillar" is either
about the three Phase-I caterpillars or redundant for Phase II.

## Theorem candidate

For k >= 5, if

    n >= N(k) := min_{H >= 6} max( floor(6[(H+1)(2k-1)-2k]/(H-5))+1, 36H ),

then every legal k x n tree degree matrix without common leaves has a
caterpillar realization, subject to Lemma 3 and the proposition above.

For k=5 the optimum is H=7 and N(5)=252, replacing the paper's 396.

## Audit

The integer table and the two inequalities are checked by
`verify_threshold.py`; the receipt is `optimized-threshold-receipt.json`.
The arithmetic and finite-set capping lemmas are also formalized in
`lean/OptimizedThreshold.lean` (Lean 4.36, standard axioms only, no
sorryAx). This is still not a formal proof of the graph lemmas or the
Palmer extension.
