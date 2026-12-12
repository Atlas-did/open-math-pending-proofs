# Candidate one-step base shift for Miklós k=5 (2026-12-11)

## Status

The path-matching premise of this one-order lift has now been checked against
the source lemmas and formalized for arbitrary embedded paths and every
source order `m≥4k−3`. Single-edge subdivision of a finite tree is also proved
in Lean. The complete degree-matrix lift is still only a paper-level candidate:
the cited reduction, source path-length lemmas, and caterpillar-backbone
preservation are not yet connected in Lean. This is not a novelty claim. See
the [source-chain audit](LEMMA-CHAIN-AUDIT-2026-12-12.md).

## Current decision on the base order

The claimed `4k−5` base (`n=15` for `k=5`) is not established by the proposed
greedy argument. Its last ranked path may have only 14 edges; after excluding
the prescribed vertex, the guaranteed matching can have size 6, below the
required greedy threshold 7. The current audited bound supports the candidate
one-step lift from order `4k−3` to `4k−2` (order 17 to 18 when `k=5`).

For the k=5 result itself, no base shift is needed if the finite verification
archive is accepted: the main report records exhaustive coverage through
order 18, and Theorem 5.2 then gives every order `n ≥ 19`. The paper's
`n ≥ 396` construction is a separate unconditional route; it does not leave
`19..395` as a gap once the order-18 base has been established. The result is
certificate-assisted, not an end-to-end Lean proof. The order-17-to-18 lift
remains useful as a smaller proof interface and formalization target.

The generic rainbow-matching, forbidden-vertex path-matching, and rank-wise
`4k−3` length-bound interface compile under Lean 4.36.0 with only standard
axioms and no `sorryAx`. A separate edge-set kernel proves the new-vertex and
old-vertex degree changes for the Lemma 4.5 edit, cross-color edge-disjointness
from disjoint source edge sets and new endpoints, and that subdividing one edge
of a finite tree yields a tree. The exact source hashes and compile receipt are
in `lean/LeanNewFiles-verification.json`. The remaining graph bridge must
prove the edit preserves the caterpillar backbone and connect the graph edit
to the Lemma 4.3 matrix reduction.

## Reusable Lean work already found

The earlier claim that no caterpillar graph API exists anywhere was too broad.
Mathlib itself has no `IsCaterpillar` API, but Google DeepMind's
[`formal-papers`](https://github.com/google-deepmind/formal-papers) has a
substantial finite `SimpleGraph` development:

- `PaperLib/Combinatorics/Caterpillar/Basic.lean` defines leaves, non-leaves,
  the spine characterization, and `SimpleGraph.IsCaterpillar`.
- `PaperLib/Combinatorics/Caterpillar/Parameterized.lean` constructs
  `caterpillarGraph p` and proves its degree, tree, leaf, and counting facts.
- `PaperLib/Combinatorics/Caterpillar/Classification.lean` classifies finite
  caterpillars by their spine and pendant-leaf profile.

The inspected `formal-papers` revision is
`7308d778fb017668cbed66cd6ebb2cd693f6d181`; its `lakefile.toml` pins Lean and
Mathlib `v4.36.0`, matching our main Lean toolchain. The repository is Apache
2.0 licensed. Reuse is permitted with the required attribution and license
notices. Directly importing the package also brings its `TauCeti`, `cslib`, and
`cslib-frontier` dependencies because the caterpillar modules import other
PaperLib modules. A small attributed port may be lighter.

The public REUF2F file `miklos2021edge.lean` is only a statement, not a proof.
The GitHub code search found no Lean file for the edge-disjoint caterpillar
theorem. Existing `Walecki` Lean code found by search concerns other
constructions; it is not yet a reusable formalization of this paper's exact
path decomposition.

## Candidate lemma

For `k ≥ 2`, suppose every legal `k × (4k−3)` tree-degree matrix without
common leaves has an edge-disjoint caterpillar realization. The paper's
Lemma 4.3 reduction and Lemma 4.5 extension appear to imply the same statement
for every legal `k × (4k−2)` matrix. This improves the base by one order over
Theorem 5.2's stated `4k−2` base. The source-to-target argument for the
matching premise has now been audited; the full statement must remain
conditional until its reduction and graph-edit steps are proved.

## Audit of the proposed 4k−5 shift

A later proposal claimed that a source base `4k−5` suffices, using a path
matching capacity `ceil((L−1)/2)` after deleting the forbidden vertex. This
capacity formula is false when `L` is even. For a 14-edge path, deleting its
middle vertex leaves two 6-edge paths. Each has maximum matching size 3, so
the total is 6, while `ceil(13/2)=7`.

The proposed pure-path statement with `|E(Pℓ)| ≥ 4ℓ−3` also fails already at
`ℓ=1`: a one-edge path whose endpoint is forbidden contributes no available
edge. A sufficient bound is `4ℓ−1`: deleting any vertex from a path of `L`
edges leaves a matching of size at least `floor((L−1)/2)`, which is at least
`2ℓ−1` for `L ≥ 4ℓ−1`. The previous `ℓ−1` selected edges can block at most
`2(ℓ−1)`, leaving one edge.

This corrected threshold is consistent with a source base `4k−3`, not
`4k−5`. For `2 ≤ ℓ ≤ k−1`, Lemma 5.1 at `m=4k−3` gives
`L ≥ ceil((ℓ−1)(4k−3)/ℓ)+2 ≥ 4ℓ−1`; the shortest path uses Lemma 4.1 and
`k ≥ 2`. At `k=5`, the source order 17 path bounds are `9,11,14,15`, whose
post-forbidden matching capacities are at least `4,5,6,7`, enough for greedy
thresholds `1,3,5,7`. This one-step candidate is still under audit.

Let `D` have order `4k−2`. If every row is a path degree sequence, use Lemma
2.4. Otherwise Lemma 4.3 selects a column to delete and a degree to reduce,
producing a legal matrix `D'` of order `4k−3` with no common leaves. Take a
caterpillar realization of `D'`. Lemma 4.5 reconstructs `D` if the other
`k−1` caterpillars contain a rainbow matching in their specified spine paths,
avoiding the degree-increment vertex `x`.

Order these `k−1` paths by nondecreasing length, with positions
`ℓ = 1, …, k−1`. For the shortest path, Lemma 4.1 gives at least `2k−1`
edges, hence a path matching of size at least `k`; removing `x` loses at most
one matching edge, leaving at least `k−1 ≥ 1` choices.

For `2 ≤ ℓ ≤ k−1`, Lemma 5.1 with source order `m = 4k−3` gives

```text
length(Pℓ) ≥ ((ℓ−1)/ℓ)m + 2.
```

Thus a matching in `Pℓ` has size at least

```text
ceil(((ℓ−1)m)/(2ℓ)) + 1 ≥ 2ℓ,
```

because `m = 4k−3 > 4ℓ` for `ℓ ≤ k−1`. Deleting `x` loses at most one
edge. The `ℓ−1` previously chosen edges block at most `2(ℓ−1)` edges of this
matching, leaving at least

```text
2ℓ − 1 − 2(ℓ−1) = 1
```

available edge. Greedy choice therefore gives the required rainbow matching.

For `k=5`, the source has order 17 and the four path lengths are bounded by
`9, 11, 14, 15` edges. Their path matching sizes are at least `5, 6, 7, 8`;
after avoiding `x`, capacities are `4, 5, 6, 7`. The greedy thresholds are
only `1, 3, 5, 7`.

The path bounds and greedy argument now check out on paper and their
path-matching component is Lean-formalized. The full `n=17` to `n=18` lift is
not yet established in Lean because the published reduction and Lemma 4.5 tree
edit are not formalized. Until then, retain the 481,422-certificate n=18
archive as the finite evidence. The original Theorem 5.2 supplies every
`n ≥ 19` after the n=18 base is established.

## Evidence from the saved n=18 witnesses

An independent scan of all 400,221 saved no-all-2 witnesses built the
available spine-path edge graph in each of the four unaffected colors, removed
the prescribed vertex, and computed its maximum matching number. The sorted
capacity thresholds `1, 3, 5, 7` failed in **zero** records. This is empirical
support for the greedy argument, not its proof; the proof must derive the
capacities from Lemmas 4.1 and 5.1 for an arbitrary realization.

The scan and hash receipt are in `audit_k5_n18_greedy_capacity.py` and
`n18-greedy-capacity-audit.json`.

The check was corrected to use the actual saved **n=17 source** realization
for each reduction, rather than the lifted n=18 target. It verified that the
candidate edge graphs are forests, so repeatedly taking a leaf edge computes
their maximum matching numbers. Across all 400,221 records, the sorted
capacity distribution by rank was:

| rank | capacity counts |
| ---: | --- |
| 1 | 4: 1,174; 5: 46,063; 6: 283,089; 7: 69,873; 8: 22 |
| 2 | 6: 93,086; 7: 304,633; 8: 2,502 |
| 3 | 6: 3,046; 7: 351,295; 8: 45,880 |
| 4 | 7: 165,616; 8: 234,605 |

The threshold failures remain zero, and the smallest first-rank capacity is
four. The receipt uses the n=17 source-catalog and n=18 witness hashes.

## Lean prototype and estimate correction

[`lean/K5BaseShiftBounds.lean`](lean/K5BaseShiftBounds.lean) checks the four
path-length and greedy-threshold calculations in Lean 4.36.0; it also proves
the general arithmetic bound `ceil((ℓ−1)(4k−3)/(2ℓ))+1 ≥ 2ℓ` for
`2 ≤ ℓ < k`. Compilation exits 0. The
[receipt](lean/K5BaseShiftBounds-verification.json) lists only standard
axioms. This is arithmetic, not a graph proof.

The earlier `1.5–3 person-years` estimate for a full formalization was too
confident to present as a fact. The reusable API above and the candidate
one-step reduction change the scope materially. The main unresolved Lean cost
is now demonstrating exhaustive coverage of the finite `n=11..17` base; we
should measure that with a small checker prototype before estimating it.

## Open proof work

1. Formalize the cited source bounds in degree-matrix language, including the
   fact that the long path chosen in Lemmas 4.1 and 5.1 is a path allowed by
   Lemma 4.5.
2. Formalize the Lemma 4.3 reduction, preserving positive degrees, row sums,
   and the no-common-leaves condition; attribute its proof to the 2017 source.
3. Finish Lemma 4.5 at graph level by proving caterpillar-backbone preservation,
   then combine the tree, degree and disjointness accounting with the Lean
   rainbow-matching theorem.
4. Search for prior work on the one-order strengthening before making any
   novelty claim. The literature search recorded so far supports only a
   cautious “To our knowledge” statement.
5. Decide how the audited finite n=11..17 catalogues and n=18 certificates
   will be represented in a future end-to-end Lean checker.

The source cross-check and the precise remaining proof obligations are now
recorded in [LEMMA-CHAIN-AUDIT-2026-12-12.md](LEMMA-CHAIN-AUDIT-2026-12-12.md).
