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

The safe novelty wording is “a finite verification newly completed in this
project.” Calling it a new mathematical result or the first verification
requires a broader literature and citation search than the current one.

## Exhaustive matrix classification

A legal row is a positive integer sequence summing to `2n−2`. If its entries
greater than two are `d`, its number of leaves is `2 + Σ(d−2)`. Since no
column may be a leaf in two rows, for `k=5` the total branch excess
`E = Σ max(Dᵢⱼ−2,0)` is at most `n−10`.

The max-index enumerator lists every possible **special column**: a length-five
vector with at most one entry equal to `1` and at least one entry at least
`3`. Its weight is the sum of `d−2` over entries `d≥3`; each column has
positive weight, so there are at most `E` special columns. It enumerates every
multiset of special columns whose total weight is at most `n−10`. The remaining
columns contain only 1s and 2s. Up to column permutation, they are determined
by the five row counts `qᵢ` of 1s; the row-sum equation forces
`qᵢ = Sᵢ − 2t + 2`, where `Sᵢ` is the sum in row i over the t special columns.
The condition `Σqᵢ ≤ n−t` is exactly what lets these 1s occupy distinct
remaining columns. The t=0 all-path case is added separately.

To avoid generating the same multiset repeatedly, the max-index enumerator
partitions nonempty special-column multisets by their largest column type and
its multiplicity, then chooses the remaining types below it. It quotients by
all 5! row permutations and sorts columns. This gives a direct completeness
argument for the generated orbit list. The independent certificate checker
then verifies each saved positive realization separately from the MILP.

The scripts are intentionally kept with their JSON outputs so the finite
search can be rerun and audited. The recursion is the completeness argument
for the computational classification; the certificate checker validates the
positive realizations separately from the MILP solver.

The saved n=13–17 class lists were regenerated with `enumerate_k5_maxindex.py`.
For each order, the full row/column orbit sets matched exactly and contained
no duplicate classes; the receipt is
[`orbit-audit-k5-13-17.json`](orbit-audit-k5-13-17.json). This verifies the
reproducibility of the max-index enumeration and agreement with the saved MILP
instances. For n=13,14 this also compares a different enumerator
implementation. For n=15–17 it reruns the same max-index algorithm, so the
combinatorial completeness argument above remains the foundation rather than
an independent second algorithm.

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

The proposed proof “delete a column of all 2s and lift by subdividing an
arbitrary edge in each tree” is invalid: the selected edges can share an
endpoint, and a leg edge whose backbone endpoint is internal can also break
the caterpillar condition. A finite repair now covers the n=18 all-2-column
subfamily only. For every saved n=17 class, the witness file records five
pairwise vertex-disjoint edges, each either a backbone edge or a leg attached
to a backbone endpoint. Subdividing those edges by one new common vertex
preserves the degree matrix, tree property, caterpillar shape and
edge-disjointness. The complete verifier passed all 81,201 lifts:
[receipt](verification_k5_all2_extension.json), [witnesses](all2-extension-k5-n17-to18.json.gz).

This is a finite n=17-to-18 construction for that subfamily. It does not cover
n=18 matrices without an all-2 column, nor justify arbitrary-edge subdivision
in general. No-all-2 classes at E=4..7 were classified as 5, 226, 6,374 and
77,826, with n=17 cross-checks; their realizations are not yet established.
E=8 is still unclassified. See [the lifting note](LIFTING-CERTIFIED-2026-12-11.md)
and [per-excess receipts](n18-noall2-E4.json). The E=4..7 counts were
independently checked against full n=17 orbit sets in
[`verification_n17_noall2_crosscheck.json`](verification_n17_noall2_crosscheck.json).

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
python enumerate_k5_maxindex.py 13 generated
python enumerate_k5_maxindex.py 14 generated
python enumerate_k5_maxindex.py 15 generated
python enumerate_k5_maxindex.py 16 generated
python enumerate_k5_maxindex.py 17 generated
python audit_k5_orbit_classification.py --generated-dir generated --output orbit-audit.json
python enumerate_k5_n18_noall2.py --n 17 --workers 8 --chunks 64 --output-dir n17-crosscheck
python enumerate_k5_n18_noall2.py --n 18 --workers 8 --chunks 128 --output-dir n18-noall2
python verify_k5_certificates.py
python verify_k5_finite_certificates.py 13
python verify_k5_finite_certificates.py 14
python verify_k5_finite_certificates.py 15
python verify_k5_finite_certificates.py 16
python verify_k5_finite_certificates.py 17
python verify_k5_all2_extension.py
python check_k5_all2_extension.py
```

The first n=14 run enumerates 347 classes in about 75 seconds on the recorded
machine, then writes a checkpoint after each solved class. To resume a
checkpoint, rerun the same command. `results_k5_13_milp.json` and
`results_k5_14_milp.json` contain the degree matrices and edge certificates;
the later n=15–17 archives contain the remaining matrices and certificates.
The `verification_*.json` files record independent checks and SHA256 hashes.

## Literature boundary and novelty

The arXiv abstract for Gollakota–Hardt–Miklós, [arXiv:1704.03148](https://arxiv.org/abs/1704.03148),
explicitly describes a computer-aided proof for `k=5` **tree** realizations
through `n=18`. That result concerns arbitrary trees; it does not provide
caterpillar realizations. The relevant caterpillar paper,
Miklós–Schlafly–Wang–Wei, [arXiv:1905.05986](https://arxiv.org/abs/1905.05986),
proves `k≤4`, gives the conditional `n=4k−2` reduction, and proves the stated
large-n theorem. Our finite certificates address the caterpillar restriction.

The current source and citation checks do **not** establish that the
`n=11..17` caterpillar cases were first proved here or that the k=5
caterpillar conjecture remains open as of today. A low citation count and the
absence of a result in a repository are not enough to settle priority. Until
the reference and citing literature are checked more broadly, describe this
work as “finite verification newly completed in this project,” not as a new
mathematical result.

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
- `enumerate_k5_classes.py`, `enumerate_k5_maxindex.py`: two additional
  exhaustive column-type enumerators; the max-index version was used to
  reproduce the n=13–17 orbit sets.
- `enumerate_k5_n18_noall2.py`: exact-excess, checkpointed-by-excess
  classifier for no-all-2-column classes; its output is degree-matrix
  classification, not a realization proof.
- `audit_k5_orbit_classification.py`: compares complete orbit sets between
  freshly generated and saved solver matrices.
- `verify_k5_all2_extension.py`, `check_k5_all2_extension.py`: generates and
  independently checks the finite safe-subdivision witnesses for all n=17
  classes.
- `solve_k5_milp.py`: MILP construction model with lazy backbone-connectivity
  cuts.
- `probe_k5_n13_milp.py`, `probe_k5_finite_milp.py`: checkpointed search
  runners.
- `verify_k5_certificates.py`, `verify_k5_n13_certificates.py`,
  `verify_k5_finite_certificates.py`: independent pure-Python verifiers; the
  latter reads compressed results for n=16 and 17.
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


## Update: n=18 all-2-column subcase (2026-12-11)

The all-2-column lifting is not valid for an *arbitrary* choice of edges, but
it is valid when the five chosen edges have pairwise disjoint endpoints. That
matching was verified for all 81,201 n=17 certificates (0 failures), so every
n=18 matrix with an all-2 column is realizable by subdivision. The remaining
n=18 cases are the no-all-2-column matrices; E=4..7 contribute 32 classes and
E=8 is still open. See [the lifting note](LIFTING-CERTIFIED-2026-12-11.md).
