# Miklós k=5 finite cases: n=11–17

Date: 2026-12-11 (Asia/Shanghai)

## Result

The exact finite search now covers all legal degree-matrix classes for
`k = 5` and `11 ≤ n ≤ 17`, up to row and column permutations.

| n | matrix classes | explicit certificates | covered by paper Lemma 2.4 | unresolved |
|---:|---:|---:|---:|---:|
| 11 | 2 | 2 | 0 | 0 |
| 12 | 11 | 11 | 0 | 0 |
| 13 | 54 | 53 | 1 | 0 |
| 14 | 347 | 346 | 1 | 0 |
| 15 | 2,112 | 2,112 | 0 | 0 |
| 16 | 13,347 | 13,347 | 0 | 0 |
| 17 | 81,201 | 81,201 | 0 | 0 |
| 15 | 2112 | 2112 | 0 | 0 |
| 16 | 13347 | 13347 | 0 | 0 |
| 17 | 81201 | 81201 | 0 | 0 |

The all-path class at `n=13,14` is covered by the Walecki construction in
Lemma 2.4 of Miklós–Schlafly–Wang–Wei, *Edge Disjoint Caterpillar
Realizations*, arXiv:1905.05986v1. Every other class has saved edge lists for
five caterpillar trees.

This is a finite, reproducible computational result. It is **not** a Lean
formalization, a new general theorem, or a claim that the open `k=5` problem
has been solved. Each saved positive certificate is independently checked by
plain Python for the exact row degrees, tree connectivity, caterpillar
backbone, and pairwise edge-disjointness. No claim of literature novelty is
made; the follow-up citation search is still incomplete.

## Exhaustive matrix classification

A legal row is a positive integer sequence summing to `2n−2`. If its entries
greater than two are `d`, the number of leaves is
`2 + Σ(d−2)`. Since no column may be a leaf in two rows, for `k=5` the total
branch excess is at most `n−10`.

The enumerator first lists all multisets of branch degrees satisfying that
bound. For each chosen five row shapes, it lists every possible column type
from the allowed row entries `{1, 2} ∪ branchDegrees`, disallowing two 1s in
one column. It then exhausts all multisets of exactly `n` column types whose
non-2 counts match the rows. Finally it takes the canonical representative
under all row permutations and column sorting. The independent checker
recomputes the canonical key and confirms that no emitted orbit is duplicated.

The scripts are intentionally kept with their JSON outputs so the finite
search can be rerun and audited. The recursion is the completeness argument
for the computational classification; the certificate checker validates the
positive realizations separately from the MILP solver.

### Historical scalability probe at n=15

An earlier enumerator was started for `k=5,n=15` and interrupted after
approximately five minutes without completing classification. It emits no
class checkpoints until the entire enumeration returns, so there is no partial
count to report. This is an implementation scalability limit only; it gives
no evidence for or against realizability at `n=15`. A later shape-recursion
enumerator completed n=15, and the exact-max-index enumerator completed n=16
and n=17; the old paragraph is retained only to explain the implementation
change.

### Correction to an attempted all-2-column reduction

The proposed rule “delete a column of all 2s and lift by subdividing an
arbitrary edge in each tree” is not valid for edge-disjoint packings. Two old
edges can share an endpoint, so their subdivisions can share the new edge.
The valid sufficient condition is a rainbow matching of one edge per tree
with pairwise disjoint endpoints, plus extra care for reverse suppression.
See [the correction note](CORRECTION-2026-12-11.md). The restricted n=18
no-all-2 count was stopped and is not a complete base-order enumeration.

## Construction model

For each row, the vertices of degree at least two are fixed as the backbone
set. Binary variables select backbone edges and leaf attachments. Constraints
enforce the prescribed degree at every vertex, `m−1` backbone edges, backbone
degree one or two, and capacity at most one for each undirected edge across
all five trees. A candidate with disconnected backbone components receives
cut constraints and is solved again until every backbone is one path.

The construction uses SciPy's HiGHS MILP interface. The independent checker
does not import SciPy and checks only the saved edge certificates and matrix
orbits. Thus floating-point optimization is used to find witnesses, while the
reported positive instances rest on direct integer edge-list checks.

## Reproduction

From this directory, with Python and SciPy installed:

```powershell
python probe_k5_n13_milp.py
python probe_k5_finite_milp.py 14 60
python enumerate_k5_classes.py 15 matrices_k5_15.json
python verify_k5_certificates.py
python verify_k5_finite_certificates.py 13
python verify_k5_finite_certificates.py 14
```

The first n=14 run enumerates 347 classes in about 75 seconds on the recorded
machine, then writes a checkpoint after each solved class. To resume a
checkpoint, rerun the same command. `results_k5_13_milp.json` and
`results_k5_14_milp.json` contain the degree matrices and edge certificates;
the later n=15–17 archives contain the remaining matrices and certificates.
The `verification_*.json` files record independent checks and SHA256 hashes.

## Relation to the paper's reduction

For `k=5`, the paper's Theorem 5.2 reduces all `n ≥ 19` cases to the base
order `4k−2 = 18`, provided every legal degree matrix at that base order has a
caterpillar realization. Therefore the complete finite base now only requires
`n=18` in addition to the work here. The already checked path case
handles `n=10`; smaller `n` cannot accommodate ten pairwise distinct leaves.
Until n=18 is covered and the reduction is applied, the k=5 conjecture
remains open in this project. The separate all-2-column shortcut is not
currently available.

## Files

- `probe_k5.py`: exhaustive column-type matrix-orbit enumerator and prior
  backtracking experiment.
- `solve_k5_milp.py`: MILP construction model with lazy backbone-connectivity
  cuts.
- `probe_k5_n13_milp.py`, `probe_k5_finite_milp.py`: checkpointed search
  runners.
- `verify_k5_certificates.py`, `verify_k5_n13_certificates.py`,
  `verify_k5_finite_certificates.py`: independent pure-Python verifiers.
- `results_k5_11_12.json`, `results_k5_13_milp.json`,
  `results_k5_14_milp.json`: matrix classes and certificates.
- `verification_k5_11_12.json`, `verification_k5_13.json`,
  `verification_k5_14.json`: verification summaries.



### n=17 completed

`enumerate_k5_classes.py 17` gives **81,201 classes** (437 s, 8 workers).
The MILP solve took about 2 hours wall-clock across two parallel jobs
(81,201 classes, all solved). Time distribution:

| metric | value |
|---|---|
| mean | 1.03 s |
| median | 0.55 s |
| P95 | 3.62 s |
| P99 | 6.85 s |
| max | 34.1 s |
| >10 s | 217 |
| >30 s | 1 |
| >60 s | 0 |

The independent checker validated all 81,201 certificates (0 classes needed
Lemma 2.4). Results are archived compressed as
`results_k5_17_milp.json.gz`; summary in `verification_k5_17.json`.
