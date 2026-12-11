# Lifting for n=18 matrices with an all-2 column (2026-12-11)

## What was wrong

The original "delete an all-2 column, subdivide an arbitrary edge in each
tree" reduction is not valid: two chosen edges can share an endpoint, and the
two subdivisions then both create the edge v--a.

## What is true, and now certified

If we can choose one **safe** edge in each of the five trees so that the ten
endpoints are pairwise distinct, then subdividing those five edges with one
new vertex v is safe. A chosen edge must either be a backbone edge, or a leaf
leg attached at an endpoint of the old backbone. In both cases the new vertex
extends the backbone path without giving an old internal backbone vertex a
third nonleaf neighbor. The five new edges incident to v have distinct other
endpoints, so the trees remain edge-disjoint.

**This safe matching exists for every saved n=17 certificate.** Checked with
`verify_k5_all2_extension.py` and then with the separate checker
`check_k5_all2_extension.py`:

- input: `results_k5_17_milp.json.gz`
- 81,201 records, greedy/backtracking search over one edge per tree
- result: **0 failures**; all lifted trees independently passed degree,
  connectivity, backbone-path and cross-tree edge checks

## Consequence

Every legal n=18 matrix with at least one all-2 column is realizable:

1. delete that column, obtaining a legal n=17 matrix D';
2. take the saved realization of D' (all n=17 classes are certified);
3. choose the five matched edges with disjoint endpoints;
4. subdivide them by a new vertex v.

So the n=18 search reduces to matrices with **no all-2 column**. That is not
a heuristic: for this subcase it is a certificate-backed construction.

## Remaining n=18 work

No-all-2 matrices have E >= 4. A fresh exact-excess enumeration and an
independent n=17 cross-check give:

| E | classes |
|---|---|
| 4 | 5 |
| 5 | 226 |
| 6 | 6,374 |
| 7 | 77,826 |

These classes are classified but have not yet been realized. E=8 is the
remaining unclassified block. In that block L = n = 18, so every vertex is a
leaf in exactly one row; every special column must contain exactly one 1; the
8 extra units are distributed over at most 8 special columns, and every
remaining column contains exactly one 1.

Per-excess class-count receipts are `n18-noall2-E4.json` through
`n18-noall2-E7.json`. The classifier and n=17 cross-check are archived as
`enumerate_k5_n18_noall2.py`; an independent exact orbit-set comparison with
the complete saved n=17 catalogue is recorded in
`n17-noall2-crosscheck.json` and `verification_n17_noall2_crosscheck.json`.
