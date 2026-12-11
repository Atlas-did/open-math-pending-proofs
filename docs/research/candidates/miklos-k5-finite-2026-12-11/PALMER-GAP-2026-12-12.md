# A local-geometry gap in the Palmer rotation (2026-12-12)

This note records an obstruction to the Phase II rotation argument as
written in arXiv:1905.05986, Theorem 5.5.

## Setup

In the rotation step, u1 and u2 are consecutive on the cycle C and
u1u2 is not in F. The paper asks for a consecutive pair w1,w2 such that

    (u1,w1) in E, (u2,w2) in E, (w1,w2) not in E,

where E is the set of capping edges.

## Light-light bad edge

Suppose u1 and u2 are both light (degree below n/6 in G). Each light
vertex is used at most once as a capping neighbour, so u1 has at most one
capping edge, say u1w1, and u2 has at most one, say u2w2. Since u1 has
degree 2 on C and one of its cycle edges is the bad edge u1u2, its other
cycle edge must be the capping edge u1w1. Similarly u2's other cycle edge
is u2w2. Thus the cycle locally is

    w1 - u1 - u2 - w2.

The paper also requires w1 and w2 to be consecutive on C. In the local
order they are separated by u1 and u2, so they are consecutive only when
the cycle is the 4-cycle w1-u1-u2-w2-w1. For m > 4 this is impossible.

## Consequence

For any light-light bad edge on a cycle of length m > 4, the required
rotation pair cannot exist under the literal reading E = capping edges.
Phase II has m > 3n/4, hence m > 4. So the rotation step, as written,
does not apply to light-light bad edges. Either the paper's E is a
different set (the alternative E = F reading makes the descent work but
the required pair need not exist, as random search shows), or the Phase II
proof needs a repair.

This is a gap in the published proof sketch, not a counterexample to the
theorem. It means the 396 theorem and the optimized 252 threshold cannot
be cited as verified until this step is reconstructed.


## Resolution (same day)

The gap is notational. The rotation condition needed for the descent is

    (u1,w1) in F, (u2,w2) in F, (w1,w2) not in E,

not (u1,w1) in E. With F, the 2-opt swap removes the bad edge u1u2 and
the edge w1w2 (not a capping edge, so capping is preserved), and adds two
F-edges. The number of bad edges therefore drops by at least one
(exactly two if w1w2 is also bad). The counting of A-to-B transitions
still gives at least n/6 candidate pairs, and at most 2H+9 pairs are
forbidden (capping edges, endpoints, degenerate pairs, already-adjacent
pairs). For n >= 36H and H >= 3 this leaves a valid pair. Hence the
rotation step is valid after replacing E by F in the two incidence
conditions; the literal E-version in the paper is a notational slip.
