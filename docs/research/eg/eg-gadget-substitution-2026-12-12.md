# Gadget substitution in the 24/104/168 graphs (2026-12-12)

Computational structural note, not a theorem. The three known 4/8/16-free
cubic planar graphs are port substitutions of one 7-vertex gadget.

## Decomposition

For each pentagon face, take the pentagon together with its two adjacent
triangle faces. This gives a 7-vertex block. In all three graphs:

| graph | n | blocks | leftover | quotient n/m | quotient girth |
| --- | --- | --- | --- | --- | --- |
| markstrom24 | 24 | 3 | 3 | 6/9 | 3 |
| devallibus104 | 104 | 14 | 6 | 20/30 | 3 |
| c24_h7_168 | 168 | 24 | 0 | 24/36 | 5 |

The blocks are vertex-disjoint; all blocks in all three graphs are
isomorphic to the same 7-vertex gadget. The leftover vertices are caps
(single quotient vertices). Each block has exactly three ports (vertices
with one external edge), so the quotient is cubic.

## The gadget

Edges (one labelling): 01 02 14 15 27 28 45 58 78.
Ports: 0, 4, 7, with internal degrees 2,2,2. Internal distances between
ports: d(0,4)=2, d(0,7)=2, d(4,7)=3. The gadget is a pentagon
1-0-2-8-5-1 with triangles 1-4-5 and 2-7-8 attached.

## Cycle lift model

A quotient cycle of length k passes through k blocks/caps. At each block
it enters through one port and leaves through another; the internal path
length is the port distance (2 or 3). Caps contribute 0. Hence the lift
length is

    L = k + sum of the port distances at the visited blocks.

Enumerating quotient cycles up to length 16 and applying this formula
gives the following lift lengths:

| graph | lift lengths observed (cycles <= 16) |
| --- | --- |
| 24 | 3, 9, 10, 12, 13 |
| 104 | 9, 17..44 (no 4/8/16) |
| 168 | 17, 18, 26..58 (no 4/8/16) |

No quotient cycle lifts to 4, 8 or 16. This is consistent with, and
explains, the 4/8/16-free property of the three graphs.

## Conjecture

The 4/8/16-free cubic planar graphs in this family are exactly the port
substitutions of the gadget by cubic quotient graphs (with caps) whose
port-labelled cycles avoid lift lengths 4, 8 and 16. The gap 24 to 104 is
then a quotient existence problem: find the smallest such quotient.

## Next steps

1. Search cubic quotient graphs with port labellings up to 20 vertices for
   the no-4/8/16 lift condition; check whether 104 is minimal.
2. Derive a lower bound on the quotient size from the port distances.
3. Prove that the substitution preserves planarity and cubic degree.

Script: gadget_substitution.py in this directory.


## Correction: full path lengths, not shortest

The lift table above used shortest port distances. The gadget actually has
simple paths of lengths

    0-4: 2,3,4,5,6
    0-7: 2,3,4,5,6
    4-7: 3,4,5,6

so a quotient cycle may lift through longer internal paths. Caps contribute
0. For a cycle of length k with g gadget vertices, the lift can be any
length k + (sum of one path length per gadget), so checking 4/8/16 needs
the full path-length intervals, not just minima.

Using intervals, cycles of length 3,4,5 in the 24 graph can formally reach
16, but direct construction of a 16-cycle fails; the 24 graph is verified
4/8/16-free. The interval test is therefore necessary but not sufficient:
the port pairing and parallel quotient edges matter. The 104 and 168
quotients pass the interval test for cycles up to length 5.

Next: rebuild the quotient as a multigraph with port-labelled edges and
enumerate edge choices, instead of collapsing parallel edges.


## Correction: the 24-vertex graph is not 16-free

Direct search found an explicit 16-cycle in markstrom24:

    0-1-18-15-9-5-6-4-10-8-17-20-3-23-22-2-0

Exhaustive DFS over the three graphs found:

| graph | C16 |
| --- | --- |
| markstrom24 | yes |
| devallibus104 | no |
| c24_h7_168 | no |

So the 4/8/16-free examples here are 104 and 168; the 24-vertex
graph is 4/8-free only. The earlier lift table for 24 used shortest
paths and therefore missed this longer lift. The remaining question is
whether 104 is the smallest 4/8/16-free cubic planar graph, and the
gadget-substitution model applies to 104 and 168.


## Exact multigraph lift check

The quotient must be kept as a multigraph: each crossing edge carries a
port index at each end, and parallel edges are distinct. The checker
lift_exact.py builds this multigraph and enumerates simple cycles up to
length 16. For a cycle of length k with g gadget vertices and c caps
(k = g + c), the possible lift lengths form the interval

    [k + sum of the per-gadget minimum path lengths,
     k + 6g],

because every port pair has simple paths of all lengths between its
minimum and 6. Caps contribute 0.

Results:

| graph | dangerous quotient cycles (16 in interval) |
| --- | --- |
| markstrom24 | yes, e.g. 5-cycle (0,2,3,5), interval [9,16] |
| devallibus104 | none up to length 16 |
| c24_h7_168 | none up to length 16 |

This matches the known C16 counts: 24 has a 16-cycle, 104 and 168 do not.

## Necessary local conditions

For a quotient cycle of length k with c caps and g = k-c gadgets:

- maximum lift is k + 6g = 7k - 6c;
- minimum lift is at least k + 2g = 2k - c.

So a 16-lift is possible only when

    2k - c <= 16 <= 7k - 6c.

For k=3 this forces g <= 2 (a triangle must contain a cap). For k=4
or 5 it forces g <= 1 (at least three or four caps). For k=6,7,8 it
forces c >= 5,6,7 respectively. These are necessary conditions for a
16-free quotient; they are not yet sufficient because the exact minimum
depends on which port pairs the cycle uses.


## Capless lower bound

Assume the quotient has no caps. A cycle of length k then has k gadget
vertices. Let m be the number of vertices of the cycle at which the cycle
uses the mid port (so the internal minimum is 2 instead of 3). The lift
interval is

    [4k - m, 7k].

For k = 3: the interval always contains 16, because 4k-m <= 12 <= 16 <= 21.
For k = 4: 4k-m <= 16 and 7k = 28, so 16 is always contained.
For k = 5: the interval avoids 16 exactly when 15+m > 16, i.e. m >= 2.
For k >= 6: 4k-m >= 3k >= 18 > 16, so the interval avoids 16.

Therefore a capless 16-free quotient must have girth at least 5, and
every 5-cycle must use the mid port at least twice. In particular
the dodecahedron (20 vertices, girth 5) is the smallest capless cubic
planar candidate; the substitution then has at least 7*20 = 140
vertices. Since 104 < 140, any 16-free example below 140 must use caps.


## Dangerous cap bands

For a cycle of length k with c caps and m tip-tip vertices, the lift
interval is

    [3k - 2c + m, 7k - 6c].

Since 0 <= m <= k-c, a cycle can contain 16 only when

    4k - 3c <= 16 <= 7k - 6c.

Solving for integer c gives the following dangerous bands:

| k | dangerous c | safe because |
| --- | --- | --- |
| 3 | 0 | c>=1 gives max 15 |
| 4 | 0,1,2 | c>=3 gives max 10 |
| 5 | 0,1,2,3 | c>=4 gives max 11 |
| 6 | 1,2,3,4 | c=0 min 18; c>=5 max 12 |
| 7 | 3,4,5 | c<=2 min>16; c>=6 max<16 |
| 8 | 4,5,6 | c<=3 min>16; c>=7 max<16 |
| 9 | 6,7 | c<=5 min>16; c>=8 max<16 |
| 10 | 7,8,9 | c<=6 min>16; c>=10 max<16 |

The band is non-monotone: both very few and very many caps are safe.

## The 104 quotient

Cycle cap counts in the 104 quotient:

| k | cycles | caps |
| --- | --- | --- |
| 3 | 6 | 1 |
| 7 | 6 | 2 |
| 8 | 16 | 2..3 |
| 9 | 14 | 2..3 |
| 10 | 13 | 0..4 |
| 11 | 42 | 1..4 |
| 12 | 79 | 2..5 |
| 13 | 77 | 2..5 |
| 14 | 49 | 3..5 |
| 15 | 46 | 4..5 |
| 16 | 65 | 4..6 |

Every row avoids its dangerous band: triangles have one cap, 7-9 cycles
have few caps (min>16), and longer cycles have enough caps or enough
gadgets. This is the local certificate that the 104 quotient is 16-free.


## Complete 4/8/16 table

check_targets.py runs the exact interval test for targets 4, 8 and 16:

| graph | 4 | 8 | 16 | verdict |
| --- | --- | --- | --- | --- |
| markstrom24 | no | no | yes | 4/8-free, not 16-free |
| devallibus104 | no | no | no | 4/8/16-free |
| c24_h7_168 | no | no | no | 4/8/16-free |

The 24 graph has 22 quotient cycles whose interval contains 16 and none
whose interval contains 4 or 8. The 104 and 168 quotients have no hits
for any of the three targets. This is a computational certificate for
the substitution model, not a proof of minimality.


## Minimality evidence (computational, not a proof)

Random search over small cubic planar quotient graphs with random caps
and port assignments found no 4/8/16-free labeling:

| q | planar cubic samples | 4/8/16-free found |
| --- | --- | --- |
| 8 | 1442 | 0 |
| 10 | 1147 | 0 |
| 12 | 844 | 0 |
| 14 | 572 | 0 |
| 16 | 123 | 0 |
| 18 | 75 | 0 |

Random cubic graphs become planar with very low probability at q=19, so
that row is not meaningful. A literature search (arXiv) found no
statement that 104 is the smallest 4/8/16-free cubic planar graph.

Status: 104 is the smallest example in the substitution family that we
know, and the capless case has the 140-vertex lower bound; a proof that
no capped quotient below 20 vertices works is still open.
