# Toward a unified Hamilton-path lemma (2026-12-12)

## Candidate Lemma A (single backbone, bounded used degree)

Let G be a simple graph on m vertices with maximum degree at most 2k+1.
Let F be the complement of G. If m >= 4k+4, then for any two vertices
s,t there is a Hamilton path in F from s to t.

Proof sketch. For every u, deg_F(u) >= m-1-(2k+1) = m-2k-2.
For non-adjacent u,v in F,
deg_F(u)+deg_F(v) >= 2m-4k-4 >= m
by m >= 4k+4. Ore's theorem (closure form) gives a Hamilton cycle
containing the edge s-t, hence a Hamilton path from s to t after
deleting s-t.

## Why this matters

In Phase II of the paper, G is the set of already-used edges on the
current backbone vertex set B. Every vertex except possibly the
distinguished largest-degree vertex v has used degree at most
1 (one leg) + 2k (two backbone edges per color) = 2k+1. If v is not
in B, Lemma A replaces the whole n/6, 30-forbidden-points, 396
analysis by a one-line Ore bound.

The shortest backbone handled in Phase II has more than 3n/4 edges
(Lemma 5.1, rank 4). Thus m > 3n/4+3. Lemma A applies once
3n/4+3 >= 4k+4, i.e. roughly n >= (16k+4)/3. For k=5 this is about
28, far below 396.

## The open point: the special vertex v

The paper allows v to be a backbone vertex in Phase II and caps it.
If all edges incident with v were already used in Phase I, then v
would have no F-edge and could not lie on a Hamilton path. The exact
meaning of "all remaining edges of the largest degree vertex" must be
checked before Lemma A can be applied to B containing v.

## Next steps

1. Pin down Phase I: which edges of v are placed in G, and can v lie
   in a Phase II backbone?
2. If v is excluded, prove Lemma A and derive the ~28 threshold for
   k=5.
3. If v can occur, prove a version of Lemma A with one bad vertex
   (capping or endpoint case).
4. Only then revisit the parametric 252 bound; the Ore route may
   dominate it.


## Correction (same day)

The bound Δ(G) ≤ 2k+1 used in Lemma A is false. A backbone vertex can
carry many leaf (leg) edges in a color, so its used degree is not bounded
by 2k+1. The Ore shortcut therefore cannot replace the paper's n/6
high-degree analysis. The correct unified target must retain the
H-high-vertex capping: at most H vertices have used degree at least n/6,
the rest have F-degree at least 7n/12, and the capped vertices need
3(H-1) forbidden points. This is the setting in which the optimized
threshold 252 (k=5, H=7) lives.
