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

## 4. 2-opt cycle-order lemma (proved)

Orient the cycle so that w1 is the predecessor of w2. Since u1u2 and
w1w2 are disjoint cycle edges, the cyclic order is

    u1, u2, P, w1, w2, Q

where P is the arc from u2 to w1 and Q the arc from w2 to u1. Removing
u1u2 and w1w2 and adding u1w1, u2w2 gives the single cycle

    u1, w1, P^{-1}, u2, w2, Q^{-1}.

Internal edges of P and Q are preserved (only reversed). The removed
edges are u1u2 (bad) and w1w2 (not a capping edge); the added edges are
in F. Hence the bad-edge count drops by one or two, and no capping edge
is removed. This proves the cycle-order lemma.

## 5. v exclusion

Phase I makes v a leaf in every colour outside the three shortest
backbones, so v is not in a Phase II backbone. Lemma 5.3 then gives
deg_G < 2n/3 for every heavy vertex in B, hence deg_F >= n/12.
