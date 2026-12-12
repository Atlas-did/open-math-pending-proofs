# Order 17 to 18: dependency ledger (2026-12-12)

This file records what a complete Lean lift from order 17 to order 18 would
need, and where each piece currently stands. It is a status ledger, not a proof
of the lift.

## Target

If every order-17 caterpillar packing extends to order 18, then the order-18
finite base covers all larger orders through the cited theorem. The lift is a
paper-level candidate; the Lean wrapper below is not complete.

## Dependencies

| Step | Content | Status |
| --- | --- | --- |
| 1 | Order-17 base certificate | Archive evidence, not Lean |
| 2 | Rainbow matching / path-matching premise | Lean: GreedyRainbowMatching, PathMatchingAvoidVertex |
| 3 | Single-edge subdivision preserves tree | Lean: Lemma45EdgeEdit |
| 4 | Subdivision and attach-leaf preserve a backbone | Lean: CaterpillarSubdivision |
| 5 | Lemma 4.3 leaf-column sum, deletion and reindexing | Lean: Lemma43ColumnSum, Lemma43Deletion, Lemma43ReindexedDeletion |
| 6 | Selected edge lies on the backbone-plus-end-legs path | Interface: SelectedPathWitness; path construction open |
| 7 | Endpoint degrees of the subdivided edge | Lean: Lemma45Realization |
| 8 | Cross-colour edge-disjointness after graph edits | Lean under pairwise-distinct subdivision endpoints and leaf-point avoidance |
| 9 | Graph realisation of the degree-matrix deletion | Open |
| 10 | Target caterpillar realisation | Interfaces: Lemma45Input, Lemma45Package |
| 11 | Final order-17-to-18 wrapper | Open |

## Explicitly not claimed

- The `4k-5` base (order 15 for `k=5`) is not proved; the greedy argument
  fails at the last ranked path.
- The `252` threshold is conditional on the paper's Palmer heavy-vertex step.
- The order-17-to-18 lift is not a Lean theorem, and no novelty claim is made.

## Available Lean interfaces

- `SelectedPathWitness`: backbone, end legs, a selected edge on the resulting
  path, and an attachment vertex. Subdivision and attachment preserve
  `IsCaterpillar` for any such witness.
- `Lemma45Input`: deletion data plus a caterpillar realisation of the
  reindexed reduced matrix; the larger realisation is the intended conclusion.
- `LeafColumnDeletion.reindexed`: deletion on `Fin (n+1)` reindexed to `Fin n`,
  with row sums, positivity, and no-common-leaves theorems.
- Degree ledgers for `attachLeafGraph` and `subdivideGraph`: the new vertex has
  degree 1 or 2 and every old vertex keeps its degree.
- `CaterpillarRealization.edge_disjoint_attachLeaf_subdivide` and
  `CaterpillarRealization.edge_disjoint_subdivide`: edited colours remain
  edge-disjoint when the attachment vertex avoids the subdivision endpoints
  and distinct subdivision edges have disjoint endpoint sets.

## Remaining obligations

1. Produce `SelectedPathWitness` from the Lemma 4.1/5.1 path construction.
2. Derive the endpoint-disjointness and avoidance hypotheses from the selected
   rainbow matching, then construct the full edited graph family and prove its
   degree matrix is the original matrix after reindexing.
3. Prove the order-17-to-18 step for the actual packing property, not only the
   graph-edit layer.
4. Keep `4k-5` and the Palmer/252 threshold out of any completed claim.
