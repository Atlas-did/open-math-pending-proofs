# Miklós k=5 lemma-chain audit and order lift

Checked 2026-12-12 against the local source for arXiv:1905.05986v1 and the
public arXiv HTML for arXiv:1704.03148.

## Source chain

The 2019 paper is *Edge Disjoint Caterpillar Realizations* by István Miklós,
Geneva Schlafly, Yuheng Wang, and Zhangyang Wei. Its abstract states the
caterpillar conjecture for `k ≤ 4` and for
`n ≥ max{22k−11,396}`. The 2021 finite k=5 catalogue in this dossier is not
one of those published results.

| Item | Exact role in the paper | Audit result |
|---|---|---|
| Lemma 4.1 | Every caterpillar in a realization has a path of at least `2k−1` edges. | The leaf-count contradiction in the paper gives the bound. For the path object used by Lemmas 4.5 and 5.1, the two backbone endpoints each have a pendant leaf, so the backbone-plus-end-legs path has the same lower bound. |
| Lemma 4.3 | Unless all rows are path sequences, there is a column with sum `2k−1` whose `1` lies in a nonpath row. | The 2019 paper cites this lemma rather than reproving it. The stated result appears as Lemma 2 in Gollakota–Hardt–Miklós, arXiv:1704.03148. No-common-leaves forces the other entries of that column to be `2`. |
| Lemma 4.5 | Delete the `(1,2,…,2)` column, lower a degree above `2`, then reverse the operation using a size `k−1` rainbow matching on the other colors' backbone-plus-end-leg paths, avoiding the incremented vertex. | The edge edit is as described in the source. Lean accounting covers degrees, edge-disjointness under disjoint endpoints, connectivity, and tree preservation for a single-edge subdivision. It does not yet connect this to the matrix reduction or prove caterpillar-backbone preservation. |
| Lemma 5.1 | After sorting any `k−1` such paths by increasing length, rank `ℓ` has length at least `((ℓ−1)/ℓ)n+2`. | The leaf-count contradiction gives this real lower bound; lengths are integers, so use its ceiling. |
| Theorem 5.2 | A base at order `4k−2` implies every order `n ≥ 4k−1`. | Exact statement confirmed in the 2019 source. Thus an established order-18 base gives all `n ≥ 19`; the separate threshold `396` does not leave an intermediate gap. |

The 2017 source's abstract and Lemma 2 concern edge-disjoint **tree**
realizations. They do not establish the caterpillar conclusion for k=5.
The 2019 paper's reference to that lemma is the structural reduction used in
its induction, not a prior k=5 caterpillar solution.

## The order-17-to-18 matching step

The matching premise of Lemma 4.5 follows from the cited path bounds for every
source order `m ≥ 4k−3` (in particular, `17 → 18` when `k=5`). Let `ℓ` be the
rank among the `k−1` selected colors, ordered by nondecreasing path length.

For `ℓ=1`, Lemma 4.1 gives `L ≥ 2k−1 ≥ 3 = 4ℓ−1`. For `2 ≤ ℓ ≤ k−1`,
`k ≥ ℓ+1` implies `m ≥ 4ℓ+1`. Lemma 5.1 therefore gives

```text
L ≥ ceil((ℓ−1)m/ℓ) + 2
  ≥ ceil((ℓ−1)(4ℓ+1)/ℓ) + 2
  = 4ℓ−1.
```

A path of `L` edges has a matching of size at least
`floor((L−1)/2)` after deleting any prescribed vertex. When `L ≥ 4ℓ−1`,
this is at least `2ℓ−1`. The `ℓ−1` previously selected edges can block at
most `2(ℓ−1)` edges of that matching, leaving one available edge. Greedy
selection gives a rainbow matching of size `k−1` avoiding the prescribed
vertex.

For `k=5` and source order `17`, the lower path lengths by rank are
`9, 11, 14, 15`; the matching capacities after avoiding the prescribed
vertex are `4, 5, 6, 7`, while the greedy thresholds are `1, 3, 5, 7`.
The Lean files `K5BaseShiftBounds.lean` and `PathMatchingAvoidVertex.lean`
formalize the arithmetic and embedded-path matching interfaces, including
monotonicity from source order `4k−3` to any larger order. The exact sources
compile through `lean/verify_k5_lean.ps1` with the receipt in
`lean/LeanNewFiles-verification.json`.

This verifies the matching premise on arbitrary embedded paths. A separate
Lean theorem now proves that subdividing an edge of a finite tree preserves
the tree property, by combining connectivity with the exact edge-count
increase. It does **not** yet formalize Lemmas 4.1, 4.3, or 5.1, the
tree-degree-matrix deletion, or the caterpillar-backbone part of Lemma 4.5.
Therefore the `4k−3 → 4k−2` theorem remains a paper-level candidate, not a
completed Lean theorem.

## Why the proposed `4k−5` base does not follow

At `k=5`, source order `15`, rank `ℓ=4` has only the guaranteed path length
`ceil(3·15/4)+2 = 14`. Its guaranteed matching after avoiding the prescribed
vertex has size `floor((14−1)/2)=6`, but the greedy step needs `7`. The earlier
capacity `ceil((L−1)/2)` is incorrect for even `L`.

This is a failure of that greedy estimate, not a counterexample to the
underlying caterpillar assertion at order `15`. No proof in the dossier
currently lifts order `15` to `16`, so the claim that induction from `15`
fills `16..18` must not be used.

## Finite evidence and priority wording

The independent finite audit covers `n=11..17`; the separate `n=18` audit
partitions all legal orbits into an all-2-column part and a no-all-2-column
part and checks explicit witnesses for both. The classifier's parameterization
and loop bounds are documented in `AUDIT-2026-12-11.md`. These are
certificate-assisted finite computations, not an end-to-end Lean proof.
Together with Theorem 5.2 they give a computationally certified k=5 result
for all orders, conditional on the cited published reductions and the audit
of the finite enumerations.

The literature checks recorded on 2026-12-11 found no relevant post-2021
solution in the sources queried, including Google Scholar, MathSciNet,
OpenAlex, Semantic Scholar, zbMATH, and arXiv. Several indexes may share
metadata, and the MathSciNet “From References” field is ambiguous; these checks
do not prove that no result exists. Use **“To our knowledge”** and describe
this as a finite verification completed in this project until a broader
priority review is done. The proposed one-order strengthening is also not a
novelty claim.

## Next proof work

1. Formalize Lemmas 4.1 and 5.1 in a degree-matrix/caterpillar interface, and
   prove the selected embedded path is exactly the backbone-plus-end-legs path
   required by Lemma 4.5.
2. Done in `lean/CaterpillarSubdivision.lean`: subdivision and attach-leaf
   preserve an abstract backbone (Nodup, ChainAdj, domination). Still missing:
   the selected path is exactly the backbone-plus-end-legs path.
3. Lemma 4.3: `lean/Lemma43ColumnSum.lean` proves the leaf-column sum
   `2k-1`; `lean/Lemma43Deletion.lean` packages the deletion, proving row sums
   drop by 2, the total degree drops by `2k`, positivity is preserved, the
   deleted column has sum 0, other columns lose 1 at `j1`, and no common leaf
   is created (the `2 <` hypothesis is essential). Missing: the graph
   realisation of this deletion and its connection to the edge edit. Only
   after this wrapper compiles should the one-order lift be called
   Lean-formalized.
4. Search for prior work on the one-order strengthening before making any
   novelty claim. The current literature record supports only “To our
   knowledge.”
5. Decide how the audited n=11..17 catalogues and n=18 certificates should be
   represented in a future end-to-end Lean checker.
