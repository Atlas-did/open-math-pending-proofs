# Single-backbone lemma: rotation proof (2026-12-12)

Status: proved at paper level. The two incidence conditions are in F, not
in E, and w1w2 is only required not to be a capping edge. The descent
drops by at least one. The 2-opt cycle-order lemma and the bookkeeping
are in SINGLE-BACKBONE-AUDIT-2026-12-12.md. Not Lean-formalized.

## Theorem (single backbone)

Let B be a set of m vertices, m <= n, and let G be a graph on B. Let F be
the complement of G on B. Suppose:

1. at most H vertices of B have deg_G >= n/6;
2. every other vertex has deg_G < n/6;
3. m >= 4k+5 and n >= 36H;
4. s,t are prescribed vertices of B.

Then F has a Hamilton path from s to t.

## Step 1: capping edges

For each vertex w with deg_G(w) >= n/6, choose one edge if w is an
endpoint of the backbone and two otherwise, to light vertices u with
deg_F(u) >= 7n/12. Avoid the other heavy vertices, the light vertices already used, and the
choice that would make both s and t leaves of the same heavy centre. Since
each light vertex is used at most once, every component of E is a star
centred at a heavy vertex with one or two light leaves. At most 3H points are forbidden, while w has at least
n/12 >= 3H candidates, so the choice is possible. The chosen edges form a
linear forest E (each light vertex is used at most once, each heavy vertex
has degree 1 or 2).

## Step 2: initial cycle

E is a disjoint union of stars. Adding st can create a cycle only when s
and t are two leaves of the same star, i.e. they have a common neighbour
in E. The paper excludes exactly this case. Otherwise E + st is a linear
forest; any linear forest on m >= 3 vertices extends to a cycle by joining
path endpoints cyclically. Hence there is a cycle C on B containing every
edge of E and the edge st.

## Step 3: counting a swap pair

Let u1u2 be a bad edge of C (u1u2 not in F), other than st. Put
A=N_F(u1), B=N_F(u2). Both have size at least 7n/12. Orient C and let
sigma(v) be the successor of v. The number of edges v-sigma(v) with
v in A and sigma(v) in B is at least

    |A| + |B| - m >= 7n/6 - m >= n/6.

At most 2H+9 of these are forbidden: capping edges (<=2H), st (1),
degenerate pairs involving u1 or u2 (<=4), and pairs already adjacent on
the cycle (<=4). Since n/6 >= 6H > 2H+9 for H >= 3, some edge w1w2 is
non-forbidden, with w1 in A, w2 in B, and w1w2 not a capping edge.

## Step 4: descent

Swap the two arcs of C so that u1 becomes adjacent to w1 and u2 to w2.
The edges removed are u1u2 (bad) and w1w2 (not a capping edge); the edges
added are u1w1 and u2w2 (both in F). Internal edges of the reversed arcs
are unchanged. If w1w2 was bad the bad-edge count drops by two; if it was
good it drops by one. Either way it strictly decreases, and no capping
edge is removed.

## Step 5: termination and path

The descent cannot continue forever. At the end, every edge of C except
possibly st lies in F. Deleting st gives a Hamilton path from s to t in F.

## Status of the steps above

The title and proof sketch above are retained as a record of the attempted
argument. None of Steps 1–5 establishes the stated single-backbone lemma:
Step 4 uses the invalid inference identified in the retraction below. The
candidate counts in Steps 1–3 can be checked as conditional arithmetic
statements, but they do not supply the missing rotation pair. The only
proved result here is the explicit finite-search counterexample to that
particular descent rule; it does not refute the desired Hamilton-path lemma.


## Retraction (2026-12-12, later)

The proof above is not valid. The paper's set E is the set of capping
edges (at most 22), not the set F of available edges. Its rotation
condition is

    (u1,w1) in E, (u2,w2) in E, (w1,w2) not in E,

which does not say that w1w2 is a bad edge of F. The 2-opt swap therefore
does not necessarily remove two bad edges, and the descent by 2 is not
established. A random search over dense graphs on 8, 10 and 12 vertices
found bad cycle edges for which no pair w1,w2 satisfies the assumed
conditions (w1,w2 consecutive, u1w1 and u2w2 in F, w1w2 not in F).
The single-backbone lemma is again open; this file is kept as a record
of the failed route.


## TeX-source check (2026-12-12)

The arXiv source (1905.05986) confirms that E is the capping-edge set:
edges are added to E in the capping step, and the initial cycle is arranged
so that vertices incident to the same edge in E are neighbours. The
rotation condition is therefore

    (u1,w1) in E, (u2,w2) in E, (w1,w2) not in E,

not the F-condition used in the retracted proof. Under the literal reading,
u1 and u2 are endpoints of capping edges, and the 2-opt geometry is not the
one drawn in the retracted argument. Under the alternative reading E=F,
the descent works but the required pair need not exist (random
counterexamples). The paper's Palmer step therefore needs an independent
reconstruction; the single-backbone lemma remains open.
