# Candidate one-step base shift for Miklós k=5 (2026-12-11)

## Status

This is a proof idea extracted from the published path-length lemmas and the
completed `n=17` catalogue. It has not yet been formalized, and it is not a
novelty claim. The main purpose is to identify a smaller proof interface for
the `n=18` step and a focused Lean prototype.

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
Theorem 5.2's stated `4k−2` base. It needs a careful source-to-target audit
before being treated as established.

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

If this argument checks out, the existing finite `n=17` coverage plus the
published reduction and Lemma 4.5 imply the entire `n=18` base without the
481,422 per-orbit `n=18` witness catalogue. The existing n=18 catalogue then
serves as independent computational corroboration. The original Theorem 5.2
still supplies every `n ≥ 19` after the base case is established.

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

## Remaining checks

1. Recheck the exact quantifiers and path definition in Lemmas 4.1, 4.3, 4.5,
   and 5.1; confirm the chosen long path is precisely the path permitted by
   Lemma 4.5, including one-vertex spines.
2. Write the greedy matching argument as a self-contained lemma, with the
   forbidden-vertex loss counted once and endpoint conflicts counted twice
   per previously selected edge.
3. Search the literature for this one-order strengthening before describing
   it as new. The original article's weaker stated base is not evidence that
   the improvement is original.
4. The numerical fragment is now checked. Next formalize the generic greedy
   matching lemma over finite paths, then the n=17-to-18 reduction wrapper.
5. Search the literature for the base shift and decide how the n=11..17
   finite-certificate completeness will be represented in Lean.
