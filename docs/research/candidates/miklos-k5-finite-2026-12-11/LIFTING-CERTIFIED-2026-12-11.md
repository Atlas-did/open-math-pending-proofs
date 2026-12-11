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

## Complete no-all-2-column coverage

No-all-2 matrices have E >= 4. A fresh exact-excess enumeration and an
independent n=17 cross-check give:

| E | classes |
|---|---|
| 4 | 5 |
| 5 | 226 |
| 6 | 6,374 |
| 7 | 77,826 |

All five excess layers are now classified and realized:

| E | n=18 no-all-2 classes | Lemma 4.3/4.5 witnesses |
|---:|---:|---:|
| 4 | 5 | 5 |
| 5 | 226 | 226 |
| 6 | 6,374 | 6,374 |
| 7 | 77,826 | 77,826 |
| 8 | 315,790 | 315,790 |

The 400,221 classes are deduplicated by row/column orbit key. Their source
n=17 classes, selected reducible column/degree, rainbow matching, and lifted
edge lists are in `n18-noall2-lemma45-witnesses.json.gz`. Eight source-index
shards cover the entire n=17 catalogue without gaps. The independent merger
reports zero uncovered target orbits, and a separate audit reconstructs and
checks all target certificates. Summary receipts are
`n18-noall2-lemma45-verification.json` and
`audit-k5-n18-reduction-witnesses.json`.

The earlier restricted-column enumeration counted the E=4..7 classes as 5,
226, 6,374, 77,826. The E=8 boundary has L=n=18, so every vertex is a leaf in
exactly one row; every special column contains one 1, and every remaining
column contains one 1. It has now also been fully classified, with 315,790
classes and checked realizations.

The classifier, reducer, shard merger and cross-check scripts are archived as
`enumerate_k5_n18_noall2.py`, `verify_k5_n18_reduction.py`,
`merge_k5_n18_reduction_shards.py`, `audit_k5_n18_reduction_witnesses.py`,
and `verify_k5_n18_base.py`.
