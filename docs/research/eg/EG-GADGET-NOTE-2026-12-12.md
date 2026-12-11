# A 7-vertex gadget for 4/8/16-free cubic planar graphs

Status: research note. The substitution theorem and the lift interval are
proved at paper level; the example certificates are computational; the
minimality of 104 is open.

## 1. The gadget

Let H be the 7-vertex graph with edges

    01 02 14 15 27 28 45 58 78.

Its degrees are 2,2,2,3,3,3,3. The vertices 0,4,7 are the ports; they
have internal degree 2. The internal graph is a pentagon 1-0-2-8-5-1
with triangles 1-4-5 and 2-7-8 attached.

Simple path lengths between ports:

    0-4: 2,3,4,5,6
    0-7: 2,3,4,5,6
    4-7: 3,4,5,6

Call 0 the mid port and 4,7 the tips.

## 2. Port substitution

Let Q be a cubic multigraph whose vertices are either gadgets or caps.
Replace each gadget vertex by H, and each incident edge of Q by an edge
from the corresponding port. A cap is a single vertex. The result is a
cubic graph G. If Q is planar and the cyclic orders at the vertices are
compatible, G is planar.

For the three examples, Q is obtained by contracting, for each pentagon,
the pentagon together with its two adjacent triangles. The blocks are
vertex-disjoint and all isomorphic to H.

## 3. Lift interval lemma

Let C be a simple cycle of Q of length k, with c caps and g = k-c gadget
vertices. For each gadget vertex, the cycle enters and leaves through two
distinct ports; let d_i be the corresponding path length set (an interval
of integers between 2 and 6). Then the lengths of cycles in G lying over C
are exactly

    k + d_1 + ... + d_g.

Since each d_i is an interval and the choices are independent, this is the
interval

    [k + sum min d_i,  k + 6g].

The minimum is 2 when the pair contains the mid port and 3 when it is the
tip-tip pair. Caps contribute 0.


## 4. The 4/8/16 criterion

G contains a cycle of length L if and only if some simple cycle of Q has
L in its lift interval. Hence G is 4/8/16-free exactly when no quotient
cycle has 4, 8 or 16 in its interval.

This gives a finite check for a fixed quotient. The scripts check it by
enumerating simple cycles up to length 16 and testing the interval.

## 5. Examples

| graph | n | gadgets | caps | quotient | 4/8/16-free |
| --- | --- | --- | --- | --- | --- |
| markstrom24 | 24 | 3 | 3 | 6 vertices | no (C16) |
| devallibus104 | 104 | 14 | 6 | 20 vertices | yes |
| c24_h7_168 | 168 | 24 | 0 | 24 vertices | yes |

For the 24-vertex graph the quotient 5-cycle (0,2,3,5) has interval
[9,16], giving a 16-cycle. For 104 and 168, no quotient cycle up to
length 16 has 4, 8 or 16 in its interval.

## 6. Capless bound

If c=0, a cycle of length k has interval

    [3k + m, 7k],

where m is the number of vertices using the mid port, 0 <= m <= k. For
k=3 and k=4 the interval always contains 4 or 16. A 5-cycle avoids 16
exactly when m >= 2. For k >= 6 the minimum 3k is at least 18. Therefore
a capless 16-free quotient has girth at least 5, and every 5-cycle uses
the mid port at least twice.

The smallest cubic planar graph of girth 5 is the dodecahedron on 20
vertices, so a capless 16-free substitution has at least 140 vertices.
Since 104 < 140, every smaller example must use caps.

## 7. Minimality status

The 104-vertex example has a 20-vertex quotient with 14 gadgets and 6
caps. Random search over cubic planar quotients with q <= 18 and random
caps and ports found no 4/8/16-free labeling. No published minimality
statement was found. The question whether a capped quotient below 20
vertices exists is open.

## 8. Reproducibility

Scripts in docs/research/discoveries/eg-search/:

- gadget_substitution.py: block decomposition and quotient;
- lift_exact.py: shortest-path lift table;
- check_targets.py: exact 4/8/16 interval test;
- random_quotient_search.py: small-quotient random search.
