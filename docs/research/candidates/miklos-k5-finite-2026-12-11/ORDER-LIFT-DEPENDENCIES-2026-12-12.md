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
| 8 | Graph realisation of the degree-matrix deletion | Open |
| 9 | Target caterpillar realisation | Interface only: Lemma45Input |
| 10 | Final order-17-to-18 wrapper | Open |

## Explicitly not claimed

- The `4k-5` base (order 15 for `k=5`) is not proved; the greedy argument
  fails at the last ranked path.
- The `252` threshold is conditional on the paper's Palmer heavy-vertex step.
- The order-17-to-18 lift is not a Lean theorem, and no novelty claim is made.

## Next Lean targets

1. Endpoint degree lemmas for `subdivideGraph`.
2. A graph-realisation bridge from `LeafColumnDeletion` to `CaterpillarRealization`.
3. The selected-path identity, which needs the Lemma 4.1/5.1 interface.
