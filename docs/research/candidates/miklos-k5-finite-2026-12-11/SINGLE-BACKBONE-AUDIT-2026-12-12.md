# Single-backbone lemma: bookkeeping audit (2026-12-12)

This note checks the constants and side conditions of the corrected
rotation proof. It is a paper-level audit, not a Lean formalization.

## 1. Capping choice

Let W be the heavy set, |W| <= H. For w in W choose one capping edge if w
is an endpoint and two otherwise, to light vertices of F-degree at least
7n/12, avoiding:

- light vertices already used: at most 2(H-1);
- making both s and t leaves of the same centre: at most one extra choice.

So at most 2H-1 points are forbidden. Since deg_F(w) >= n/12 >= 3H at
n >= 36H, at least H+1 candidates remain, enough for one or two choices.
The chosen edges form a star forest: each light vertex is used at most
once, each heavy vertex has degree one or two.

## 2. Processed bad edges are light-light

A heavy vertex with two capping edges has both cycle edges capping, hence
no incident bad edge. A heavy endpoint has one capping edge and the other
cycle edge is st, the designated break edge, which is not processed.
Therefore every processed bad edge has two light endpoints, each of
F-degree at least 7n/12.

## 3. Forbidden pairs in the rotation

The count of A-to-B transitions is at least n/6. Forbidden pairs are:

- capping edges: at most 2H;
- the pair st: one;
- degenerate pairs involving u1 or u2: at most four;
- pairs already adjacent on the cycle: at most four.

Total at most 2H+9. For H >= 3 and n >= 36H, n/6 >= 6H > 2H+9, so a
non-forbidden pair exists. The optimized table uses H >= 7.

## 4. Remaining geometric case analysis

The 2-opt swap needs a precise cycle-order lemma: if u1u2 and w1w2 are
disjoint edges of a cycle, swapping the two arcs produces a cycle, and
the bad-edge count changes as claimed. This is standard but should be
written out with the two possible relative orders of the four vertices.
That case analysis is the only remaining item before the single-backbone
lemma can be called proved at paper level.

## 5. v exclusion

Phase I makes v a leaf in every colour outside the three shortest
backbones, so v is not in a Phase II backbone. Lemma 5.3 then gives
deg_G < 2n/3 for every heavy vertex in B, hence deg_F >= n/12.
