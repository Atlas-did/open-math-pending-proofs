# Lifting for n=18 matrices with an all-2 column (2026-12-11)

## What was wrong

The original "delete an all-2 column, subdivide an arbitrary edge in each
tree" reduction is not valid: two chosen edges can share an endpoint, and the
two subdivisions then both create the edge v--a.

## What is true, and now certified

If we can choose one edge in each of the five trees so that the ten endpoints
are pairwise distinct, then subdividing those five edges with one new vertex
v is safe: the new edges are v--endpoint with distinct endpoints, v has degree
2 in every tree, all other degrees are unchanged, every tree remains a
caterpillar, and the five trees stay edge-disjoint.

**This matching exists for every saved n=17 certificate.** Checked with
`verify_lifting_matching.py`:

- input: `results_k5_17_milp.json.gz`
- 81,201 records, greedy/backtracking search over one edge per tree
- result: **0 failures**, 2.7 s

## Consequence

Every legal n=18 matrix with at least one all-2 column is realizable:

1. delete that column, obtaining a legal n=17 matrix D';
2. take the saved realization of D' (all n=17 classes are certified);
3. choose the five matched edges with disjoint endpoints;
4. subdivide them by a new vertex v.

So the n=18 search reduces to matrices with **no all-2 column**. That is not
a heuristic: for this subcase it is a certificate-backed construction.

## Remaining n=18 work

No-all-2 matrices have E >= 4. Counts obtained for E=4..7:

| E | classes |
|---|---|
| 4 | 5 |
| 5 | 0 |
| 6 | 14 |
| 7 | 13 |

E=8 is the only open block. In that block L = n = 18, so every vertex is a
leaf in exactly one row; every extra column contains exactly one 1; the 8
extra units are distributed over t <= 8 extra columns and the other 18-t
columns are pure 1-columns.
