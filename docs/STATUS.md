# Status Report (updated 2026-12-11)

## Miklós k=5 finite closure — 2026-12-11

- n=11..17: all row/column orbits are classified and have saved caterpillar
  packings; the independent structural checker passed the 2,112 + 13,347 +
  81,201 certificates for n=15,16,17. Fresh max-index enumeration reproduced
  the full orbit sets for n=13..17.
- n=18 with an all-2 column: all 81,201 n=17 source orbits have safe,
  endpoint-disjoint subdivision witnesses. Independent lifting checker passed
  exact degrees, trees, caterpillar backbones and cross-tree edge-disjointness.
- n=18 without an all-2 column: a complete scan of all 81,201 n=17 sources
  applied the paper's Lemma 4.3 reduction and searched for the Lemma 4.5
  rainbow matching. It produced 400,221 distinct target orbits, each with a
  checked realization; zero targets remain uncovered. The excess counts are
  E=4: 5, E=5: 226, E=6: 6,374, E=7: 77,826, E=8: 315,790.
- A separate verifier reconstructed every n=18 witness and checked target
  orbit keys; the partition has 81,201 all-2-column orbits plus 400,221
  no-all-2 orbits, disjoint, total 481,422. Applying Theorem 5.2 now covers
  all n≥19; n=10 is the path case and n<10 is impossible. Thus the cited
  reductions plus finite certificates establish the k=5 case for all n.
- The complete eight-shard reduction merge was replayed from archived inputs.
  All 81,201 source records were covered by gapless ranges; all 400,221 target
  orbits were witnessed, zero remained uncovered, and the decompressed rebuilt
  witness payload matches the archived payload exactly. See the
  [replay receipt](research/candidates/miklos-k5-finite-2026-12-11/n18-shard-replay-verification.json).
- A simpler proof route is under review: Lemmas 4.1 and 5.1 appear to give
  matching capacities `4,5,6,7` for the four source paths at `n=17`, enough for
  the greedy thresholds `1,3,5,7`. A Lean 4.36 arithmetic fragment and a
  corrected audit over all 400,221 saved source reductions support this
  one-step base shift; its graph proof and literature priority are not yet
  established. See the [candidate proof note](research/candidates/miklos-k5-finite-2026-12-11/BASE-SHIFT-2026-12-11.md).
- The all-2 proof was corrected: arbitrary edge subdivision is invalid, while
  the finite safe-edge witnesses make this particular n=17→18 transition
  valid. This is certificate-assisted computation, not Lean formalization.
  The tree-packing result at arXiv:1704.03148 concerns arbitrary trees, not
  caterpillars. Literature priority remains unverified. See the
  [full report](research/candidates/miklos-k5-finite-2026-12-11/README.md),
  [base receipt](research/candidates/miklos-k5-finite-2026-12-11/verification_k5_n18_base.json)
  and [independent audit](research/candidates/miklos-k5-finite-2026-12-11/audit-k5-n18-reduction-witnesses.json).

## Latest continuation — 2026-12-11 Shanghai time

- Miklós `k=5` status above supersedes the earlier n=11..14 and stalled-n=15 notes.
- On 2026-12-11 five superseded Left to Solve PRs were closed (#227709, #227704, #227697, #227679, #190983), each targeting a problem already solved by a merged PR. Three live PRs remain open (#227680, #227672, #190196), all with no checks or verdict. Confirmed credit is unchanged: one proof, eight points, zero open roots. See the [cleanup receipt](platform/pr-closure-2026-12-11.json).
- A proposed one-step base-shift from order 17 to 18 is recorded separately; its general graph proof remains under review. Research commit `fd0516e` closes the `k=5` certificate archive; the follow-up audit and Lean arithmetic are in `0d8ce21`, pushed to both history-preserving remotes. The workspace manifest lists 3,258 files and verifies with zero missing, changed or unlisted entries.

## Latest continuation — 2026-12-12 Shanghai time

- Rechecked the 2019 paper's Lemmas 4.1, 4.3, 4.5, 5.1 and Theorem 5.2 against its source, and checked the cited 2017 Lemma 2 in arXiv:1704.03148. That earlier result is about tree realizations, not the k=5 caterpillar conclusion. See the [lemma-chain audit](research/candidates/miklos-k5-finite-2026-12-11/LEMMA-CHAIN-AUDIT-2026-12-12.md).
- Lean now proves the rank-wise path/matching arithmetic for every source order `m≥4k−3`, including the k=5 17→18 bounds. The proposed `4k−5` base argument remains invalid at k=5, n=15: the last path guarantees a matching capacity of 6 after the forbidden vertex, while greedy selection requires 7.
- The Lemma 4.5 graph-edit kernel now proves a single-edge subdivision of a finite tree remains a tree, from connectivity and the one-edge/one-vertex count change. The full lift is not yet Lean-formalized: the cited matrix reduction and caterpillar-backbone preservation remain open. No new theorem or literature priority claim is made.
- Current compiler receipts: [arithmetic](research/candidates/miklos-k5-finite-2026-12-11/lean/K5BaseShiftBounds-verification.json) and [Lean modules](research/candidates/miklos-k5-finite-2026-12-11/lean/LeanNewFiles-verification.json); reproducible sequential build script: [verify_k5_lean.ps1](research/candidates/miklos-k5-finite-2026-12-11/lean/verify_k5_lean.ps1). All reviewed declarations have only standard axioms and no `sorryAx`.


Latest target-banner read, **2026-12-10 15:16 UTC**: five of eight tracked
targets are superseded by other contributors' merged PRs; their PRs remain open
but can no longer earn credit. A 15:56 UTC GitHub refresh found the remaining
three PRs (#227680, #227672, #190196) open at unchanged heads, with combined
status `pending` and zero commit statuses. Check runs and target banners were
not re-queried at 15:56 UTC. The latest profile snapshot is 14:18 UTC: 1 verified proof,
8 points, 0 open roots, 0 statements in review. The latest batch census remains
07:41 UTC. See [submission status](SUBMISSION-STATUS.md), [14:18 profile](platform/ego-profile-2026-12-10-1418.json),
and [census](platform/pr-maintenance-2026-12-10-0741.json).

The live SNC root page also remains `known`, with another contributor's Lean
proof; its 72-point catalog weight is not our credit. See the [root-page snapshot](platform/snc-root-2026-12-10-1418.json).

The EG D002 search has a precise class boundary: 3-connected cubic planar graphs
avoiding C4/C8/C16. For n=24–32 the complete catalogue sum is 1,127,428,514
isomorphism classes with zero hits. n=32 is cross-audited from a saved 0–47
ledger plus a fresh replay of 48–63; it is not a second full replay. The separate
C4/C8-free recount is complete: 24 survivors across n=24–32, all containing C16.
A 256-shard n=34 search is now running with a corrected 64-bit cycle filter;
its first shard is only a pilot and no full-order result is claimed. Non-3-connected
graphs and n≥36 remain uncovered, and avoiding only C4/C8/C16 is not a full EG
counterexample. See [D002 scope and replay evidence](research/discoveries/D002-eg-104-boundary.md).

The Lehmer side-observation D007 has now been checked against the saved arXiv
2106.11781v1 TeX. Lemma 2.1's stated hypotheses include the counterexample
`C₂×C₂×C₅`; the proof's specific false intermediate bound is `ψ''(C₂×C₂)≥1/2`
(actual value `7/16`). Lean 4.36.0 verifies both that false bound and the full
counterexample, using only standard axioms. This refutes the lemma as stated,
not the paper's main conclusion. See [D007 audit](research/discoveries/D007-norman-lemma-counterexample.md).

The earlier 10:42–10:46 UTC PR snapshot is preserved [here](platform/pr-maintenance-2026-12-10-1042-1046.json); it independently recorded the same heads and zero checks/statuses.
The [SNC lecture](research/snc/lecture-06.md) now corrects

the tournament good-vertex arrow and the general-digraph feedback-property
explanation, and marks superseded δ=3/4 progress as historical.

The detailed [SNC maintenance record](research/snc/maintenance-2026-12-10.md)
captures the current proof-audit scope and the next open reading task.

The [deletion/pruning audit](research/snc/deletion-audit-2026-12-10.md) spells
out the deletion-potential increment, transitive blow-up block counts, pruning
cost and exact Lean-module mapping. The extremal chain is cross-referenced to
the matching, vertex-cover, complement-gain and objective lemmas.
The new [matching–rank continuation](research/snc/matching-rank-pruning-2026-12-10.md)
replays why the augmented matching minimizes its original-conflict block and
how one shared real coefficient assignment yields all global and local ranks.

Latest independent follow-up: [EGBridge](research/eg/B-BRIDGE-2026-12-10.md) recompiled
in 33.403 seconds, exit 0, both declarations using only standard axioms.
[Miklós candidate note](research/candidates/miklos-k2-2026-12-10.md) corrects Theorem 5.2:
the n=4k−2 layer is a conditional base for larger n, not an already-proved universal layer.
The appendix's fourteen small matrices belong to k=4. Both remote main branches were
independently verified at `4b7b547287e54af51b68d68621ee6dfe337fef99` before this correction.
The saved browser screenshot shows a connection reset; it alone does not diagnose DNS
pollution. No system DNS, hosts file or proxy configuration was changed by this follow-up.

Latest research delivery: two-pentagon C8, Euler arithmetic and disjoint-face counting
interfaces are committed at `2e463a9`; all six declarations independently compile and
use only standard axioms. This is not a full formal theorem about plane fullerenes.
[Source/audit](verification/eg-pentagon-c8-2026-12-10/README.md).
[Three-candidate screening](platform/candidate-screen-2026-12-10/README.md) selected no new
target and performed no platform write. The Sheffield–Xi candidate was subsequently found
to have an earlier published counterexample and an existing Lean refutation; see the
[source audit](research/candidates/CK-Sheffield-review-2026-12-10.md). Ego actually opened the public site this round;
the older bootstrap-failure observation below is historical. Browser update is available,
but no upgrade was performed. The exact-head PR refresh and profile snapshot are linked above.

Latest engineering evidence: [de Vallibus 104 certificate rerun](verification/eg-devallibus104-2026-12-09/README.md)
passed in 46.305 seconds with ten standard-axiom outputs. [The 168-point measurement](verification/eg-168-feasibility-2026-12-09/README.md)
is a limited feasibility probe, not a full Lean cycle theorem. [15:35 UTC PR snapshot](platform/pr-maintenance-2026-12-09-evening.json)
confirms all eight tracked PRs still open, zero check runs/statuses each. Newest batch 48320840800
completed successfully; its census has no new accepted verdict for those heads. Profile credit
is still carried forward from 05:57 UTC (1 proof / 8 points / 0 open roots).
Below, the timestamped 10:29 UTC summary is historical and does not supersede this update.

## Current summary (refreshed 2026-12-09 10:29 UTC; evidence timestamps are UTC)

- [Detailed Chinese cross-platform report](PROGRESS-2026-12-09.md); [ten-PR status table](SUBMISSION-STATUS.md).
- Two mathematical submission ecosystems: Left to Solve and the Goldbach/Open Conjecture desk. Personal GitHub repositories publish research; they are not additional judging platforms.
- Erdős–Gyárfás review: [C60 Lean certificate and independent audit](research/erdos-gyarfas-audit/README.md). C60 `cubic` and Mathlib `no_C8` compile on Lean 4.36.0 with standard axioms only; four graph instances were independently checked through length 16. Rehwaldt's archived MainTheorems explicitly limits Lean scope to components/certificates. Ducoffe–Dumitru Theorem 3.7 confirms the additive `2n/3+1` degree-three lower bound. No new platform solve or novelty claim is attached to this review.
- Left to Solve: **one verified proof, eight awarded points, zero open roots**; ten non-withdrawn PRs, **two merged / eight open**. #227694 is accepted/credited; #227682 is merged but has no linked score. At 10:29 UTC batch #48269240967 remained in progress (last updated 09:21 UTC); both competing MO H1 PRs have zero GitHub check runs and no exact head in the 09:56 census artifact. Four open OEIS targets have other authors’ solved records; two more have upstream proofs while the solved API lags.
- Goldbach: last task released/superseded, our attempt not verified; no accepted contribution or points established. Current read-only status works; no reauthorization is requested now.
- 99 archived proof files / 2011 historical catalogue weight. All 99 have a passing audit in four independent groups: 55 (`unified-55`, 1288), 7 (`recent-7`, 132), 29 (`remaining-29`, 467), 8 (`batch-8`, 124). The merged [99-file index](verification/proofs-99.json) re-checks every current SHA256; it is not a new single-run recompilation. These are not awarded points or novelty claims.
- SNC δ=1/2/3 completed and recompiled/axiom-audited. δ=4 is **known in the literature**, and its Seymour consequence is now formalized: Bai–Li–Park, arXiv:2607.18047v2, Theorem 1.4 proves that δ⁺≤4 guarantees a minimum-outdegree strong Seymour vertex. The Lean theorem `delta_four_seymour` proves the weaker conclusion d⁺⁺(v)≥d⁺(v) for a vertex of out-degree exactly 4; Lean 4.36.0 exits 0 with standard axioms only. This is formalization of a known result, not new mathematics. Evidence: [δ=4 audit](verification/snc-delta-four-2026-12-09/report.json). The unrestricted minimum-outdegree strengthening is false at δ=5 (Sadhukhan–Sen Theorem 1.2; Bai–Li–Park Remark 3.3); the 21-vertex Lean reproduction records that boundary. OpenAI's exact 43-file full SNC proof independently builds and uses standard axioms only; this is a reproduction, not an original proof.
- The SNC platform root is `known` with another author's solution; our study does not count as a new root solve. No originality claim is made for the δ=4 strengthening.
- Ego Browser is installed and its full executable path has been located. A read-only profile refresh at 10:53 UTC succeeded and still reports 1 proof / 8 points / 0 open roots. Git HTTP/1.1 pushes to both research-archive remotes succeeded; no new repository permissions are needed.
- Historical sections below preserve prior observations and may show older counts. Current evidence: `platform/submission-followup-2026-12-09.json` (live GitHub recheck 10:21 UTC; latest downloaded census 09:56 UTC), `platform/ego-profile-2026-12-09.json` (profile snapshot 05:57 UTC), `platform/cross-platform-audit-2026-12-09.json`.

Delivery verified (2026-12-04): mathematical results were advanced, published, and uploaded as actual platform PRs.
See [the delivery audit](platform/goal-delivery-audit.json). Official acceptance remains pending. The four principal mathematical repositories
are public; 135 remaining research files have been added to the research archive,
and 298 source files are accounted for by SHA256. See
[the publication record](GITHUB-PUBLICATION.md). [Open Math Agents PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) is open; official acceptance is pending.


## 2026-12-08 update (autonomous check)

- All 91 proofs in this archive are present at `proofs/<id>.lean` on upstream `lefttosolve2/open-math-agents@main` (54,323 proof files total); nothing here is awaiting submission.
- The 14-file web upload in `Atlas-did/open-math-agents` (PR #1, branch `batch-2026-12-04`) was superseded: all 14 paths already exist upstream, 7 overwrote existing files at the PR base. PR #1 was closed on 2026-12-08.
- Local checker sanity run (2026-12-08): `oeis-a095017.R1.H1.lean` passed lint, import build and compile in 99s; axioms limited to propext / Classical.choice / Quot.sound.
- Desk probes returned only research-level targets (BSD Hasse-Weil continuation, semisimple Lie algebra simplicity); no warmup queue. New submissions require fresh proof work, not a re-upload.

## Deliverables

| path | role | state |
| --- | --- | --- |
| repos/oma-pending-proofs | canonical local source; public remote open-math-pending-proofs | 99 step proofs; catalogue weight 2011; four audit groups |
| repos/platform-pending-2026-12-03 | staging copy, no Git | matching proofs and release documents |
| repos/mo-181683-proof | separate 25-point finite step | current upstream local checker accepted; PR #190196 open, official acceptance pending; outside this batch |
| lean/lehmer | Lean 4.36 research project | 70 root Lean files, including audits and probes |
| repos/lehmer-lean/lean | source archive | matching copies of those 70 sources |
| repos/lean-lehmer-notes | earlier research branches | PR #3 and #4 open, checked via GitHub API on 2026-12-03 |
| repos/platform-repo/open-math-agents-main | full platform snapshot | lint, statements and reductions |
| repos/oma-fork | retained Git configuration | checkout intentionally trimmed, not a usable full clone |
| repos/platform-submit, repos/platform-verify | reserved directories | empty repositories, no commits |

Catalogue weights are not awarded points, novelty claims, or platform acceptance.

## Fresh verification

All **55/55 current proof hashes passed**: 53 in the initial batch audit, one in
the independent Erdős 382 audit, and one in the 2026-12-04 Büchi H3 audit.
See [verification/latest.json](verification/latest.json) and [PROOF-INDEX.md](PROOF-INDEX.md)
for full hashes, exact targets, timings and axioms. The index generator rejects incomplete,
unsuccessful or stale coverage. These are local proofs; platform acceptance is separate.

The checker runs the platform's actual tools/lint.py, compares all imported OMA
source modules against the platform snapshot, builds those modules, then compiles
each proof with the platform's root-qualified target guard and #print axioms OMA.solution.
Only propext, Classical.choice, Quot.sound are allowed. FormalConjectures is pinned
at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1.
This reproduces the local checks; it is not an online acceptance verdict.

The previously unaudited Büchi H3 candidate now passed Lean 4.33.1 compilation,
the root-qualified target guard and the standard axiom audit in 163.951 seconds.
Its two OMA dependencies match current upstream sources and its current-platform lint passes.
Same-target PRs [#122852](https://github.com/lefttosolve2/open-math-agents/pull/122852) and
[#175269](https://github.com/lefttosolve2/open-math-agents/pull/175269) already exist;
PR #175269's file list confirms the exact path. No duplicate PR was created.

Lehmer evidence: [verification/lehmer-report.json](verification/lehmer-report.json)
and [verification/lehmer-axioms.log](verification/lehmer-axioms.log).
Twenty-one key declarations passed axiom audits, and all 70 source copies match.
lake build LehmerResearch KPhiUniform passed with A037225OmegaEight, the A158110 recurrence and a14 included;
see [verification/lehmer-build.log](verification/lehmer-build.log). Existing deprecation,
module-import and unused-tactic warnings remain in older modules.

## Progress

- Added LehmerResidueCounts: when 5 divides a quotient-two solution, the counts a,b
  of other prime factors congruent to 3,4 modulo 5 satisfy a+3b = 3 mod 4 and a+b is odd.
  All three statements passed Lean compilation and axiom audits.

- Added LehmerLocalCongruences: the inverse relation at every prime divisor and a uniform
  mod-5 exclusion family. Four new declarations passed Lean compilation and axiom audits.
  These are necessary conditions; no unrestricted platform node is closed.

- Completed Erdős 382 gaps 9–12 with explicit prime factorizations of a 13-integer interval.
  The largest prime is 660683 and its square is the interval's centre. The certificate compiled
  in about 41 seconds. The gap ≥13 statement remains open.
- Added A037225OmegaEight.lean: composite divisibility counterexamples have at least eight
  prime factors; positive quotient-two solutions satisfy 512 ∣ n - 1.
  The earlier seven-factor and mod-256 declarations remain available.
- Added a canonical metadata manifest, reproducible verifier, checked index generator
  and complete per-proof logs. Fixed inaccurate targets in the old VERIFICATION table.
- Restored the missing workspace PROOF-INDEX and made file-count scope explicit:
  66 project-root Lean sources, excluding 20 exported Lean files in results/.

## Platform progress and remaining external failure

- Erdos853 finite gaps 74..106: the shorter proof (1530 effective characters versus 2181)
  passed the current upstream local checker. [PR #190983](https://github.com/lefttosolve2/open-math-agents/pull/190983)
  is open, with exactly one commit and one modified proof file. The remote source hash matches.
  Its head is 242da3633015f08d65b3d2bd550d33969fb41b94. Official acceptance remains pending.
  The previous creation form no longer needs submission.
- mo-181683.R2.H1 passed the latest upstream local checker. The exact one-file branch was
  subsequently pushed and its remote SHA verified at f4c4ba14074b7dd007b88e51bb708e31f7459745.
  [PR #190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) exists and is open, not merged.
  On 2026-12-04 the API returned zero check-runs, zero commit statuses and zero ordinary comments.
  Its history now has one checked upstream parent; the proof and tree are unchanged.
  The earlier failed creation request is historical evidence only; do not create a duplicate PR.
  Batch-check workflow existence does not prove this PR/head pair has entered its census.
- In the earlier 2026-12-03 snapshot, of the 54 archived proofs, 24 targets had upstream proof files, 29 were reported by the
  platform's earliest-pending index, and one has same-target PR candidates awaiting a complete
  changed-file check. No duplicate batch was filed.
- [PLATFORM-SUBMISSIONS.md](PLATFORM-SUBMISSIONS.md) records the exact snapshot and submission limits.
- [A158110-RECURRENCE.md](A158110-RECURRENCE.md) records the general recurrence and a14 (825 digits),
  published and verified in the research archive. No infinite sequence conjecture is closed.
- Existing research PR #3/#4 were last observed open on 2026-12-03, not rechecked here.
- Private repositories and build/download caches remain. Existing warnings in older modules remain.

Publication history: [initial public archives](GITHUB-PUBLICATION.md),
[current research publication and unfinished platform submission](PLATFORM-SUBMISSIONS.md).

### Round note: 2026-12-08 (goal round 39)

- Live catalog checked: upstream commit still `9097e2f`; 3,925 listed problems; verifier environment reusable.
- Pool scan: 18,668 local reductions -> 1,943 hypotheses with a numeric bound and 362 with an in-file proof of an H step. Sampling 60+ free-step candidates found every one already merged upstream or marked solved on the platform.
- New-reduction sample: 85 of the 1,262 reductions added since the 12-04 snapshot downloaded; only 4 had bounded hypotheses, 3 of them already taken, 1 research-level (prime-sum inequality).
- Conclusion: the easy finite-check pool is currently saturated. New submissions need original work on a research-level step; the platform's 1,262 new reductions are mostly split subgoals of open problems, not decidable checks.

### Round note: 2026-12-08 (goal round 41)

- Independently proved `mo-457782` (Langlands dual of a split torus): Lean 4.33.1 compiles,
  target guard `example : type_of% @OMA.S_mo_457782.main := OMA.solution` passes, axioms
  `[propext, Classical.choice, Quot.sound]`, lint passes.
- Checked before submitting: upstream main already carries a `proofs/mo-457782.lean` from another
  author, and two open PRs mention the id. Not submitted to avoid a duplicate; the independent
  proof is kept at `docs/independent/mo-457782.lean` as evidence.

### Round note: 2026-12-08 (goal round 42)

- Added `tools/check_target.py`: before working, checks upstream `proofs/<id>.lean`, open PRs mentioning
  the id, and the platform `solved` flag; prints `available` only when all three are clear.
- Scanned the 85 new reductions: 220 H steps, 60 checked, 47 without upstream proof or open PR.
- Proved the finite base of the Agrawal congruence step
  `AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H1` (`∀ n r, ..., r ≤ 4 → n² ≡ 1 mod r`):
  lint ok, Lean 4.33.1 compiles, axioms `[propext, Classical.choice, Quot.sound]`.
- Re-check before submitting caught it: the platform records the step as solved on 2026-12-07 by
  @moopmopper (PR #221396). Not submitted; the proof is kept at
  `docs/independent/AgrawalConjecture.agrawal_conjecture.R2.H1.R1.H1.lean`.

### Round note: 2026-12-08 (goal round 43)

- Fresh `check_target.py` pass over the 78 H steps parsed from the 85 sampled new reductions: 28 are
  still unclaimed (no upstream proof, no open PR, platform not solved). List saved as
  `docs/platform-available-2026-12-08.json`.
- Triage of those 28: the statements are again research-level (Agoh-Giuga, Andrica, Artin, Beal,
  Maxwell, min-modulus); no kernel-decidable finite check among them except subset searches over
  `ZMod 390` that are far too large to decide.
- Lehmer: independently re-compiled `OmegaEight.lean` (80s, exit 0); `LehmerEight.eight_le_omega`
  depends on exactly propext / Classical.choice / Quot.sound. Log committed to the research repo
  (`results/local-recheck-2026-12-08-omega.log`).

### Round note: 2026-12-08 (goal round 44)

- Lehmer: independently re-compiled `OmegaSeven.lean` (63s, exit 0); `LehmerSeven.seven_le_omega`
  depends on exactly propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-omega7.log`.
- Platform: checked all sampled reductions for an in-file proof of one of the 28 unclaimed steps; none.

### Round note: 2026-12-08 (goal round 45)

- Extended `tools/verify_proofs.py` to audit problem proofs (non-step): the target guard now uses the
  linter's `type_of% @…` expression instead of assuming a Prop-valued step def.
- Regression: `mo-457782` now passes the full local pipeline (lint + dependency build + compile +
  axiom audit) in 95s; report at `D:/MathResearch/tmp/verify-mo2/report.json`.
- Step proofs unchanged: `oeis-a100593.R1.H2` style targets still take the `_root_.` guard.

### Round note: 2026-12-08 (goal round 46)

- Worknote added for the unclaimed Agoh–Giuga step
  `AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2`: statement, numerical search (no counterexample
  below 3e6), and a proof sketch. See `docs/worknotes/agoh-h2.md`.
- No submission this round; the finite-check pool remains exhausted.

### Round note: 2026-12-08 (goal round 47)

- Lehmer: recompiled `A037225Constraints.lean` (38s); three declarations audited, axioms exactly
  propext / Classical.choice / Quot.sound. Log at `results/local-recheck-2026-12-08-a037225.log`.
- Delegated a focused Lean proof attempt for the unclaimed Agoh–Giuga step H2 to a subagent
  (workspace `D:/MathResearch/work/agoh-h2/`); if it passes lint + compile + axiom audit the parent
  agent submits it.

### Round note: 2026-12-08 (goal round 48)

- Agoh–Giuga step H2 is **not provable**: a focused Lean session machine-checked
  `Target ↔ OpenCore` (`OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3`), and that core is the open
  Carmichael–Giuga existence question (Agoh–Giuga). Evidence archived at
  `docs/blocked/agoh-h2/`; worknote updated. Do not submit this step.
- Local ASR capability installed (faster-whisper + av pinned + yt-dlp in Python 3.12 venv);
  transcription of external videos now possible without platform subtitles.

### Round note: 2026-12-08 (goal round 49)

- Lehmer: recompiled `KPhi.lean` (185s); four declarations audited
  (`k_totient_two_ne`, `odd_of_k_totient_eq`, `squarefree_of_k_totient_eq`, `k_totient_four_ordered`),
  axioms exactly propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-kphi.log`.
- Archive counts re-checked: 91 proof files, README's 91 / 1887 points still consistent.
- Local ASR pipeline documented (faster-whisper, 8-minute chunking); full Tao ISP transcript at
  `D:/MathResearch/tools/asr/tao_full.txt`.

### Round note: 2026-12-08 (goal round 50)

- Lehmer: recompiled `LehmerExtension.lean` (62s, exit 0); all extension lemmas audited, axioms
  exactly propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-extension.log`.
- Formalize pool re-sampled (Lyapunov, ultimate core model, cosmic censorship, BSD rank ≥ 2,
  Grothendieck–Teichmüller): all are conceptual questions without a crisp Lean statement; no
  submission this round.

### Round note: 2026-12-08 (goal round 51)

- Lehmer: recompiled `KPhiSmallOmega.lean` (82s, exit 0); `k_totient_ne_of_small_omega`,
  `quotient_le_two`, `totient_lower_bound` audited, axioms exactly propext / Classical.choice /
  Quot.sound. Log at `results/local-recheck-2026-12-08-smallomega.log`.
- Platform: upstream tree API returned an empty body (rate limit); no new-step scan this round.

### Round note: 2026-12-08 (goal round 52)

- Full live snapshot completed: downloaded and extracted the whole lefttosolve2/open-math-agents
  repository (24,872 reductions, 40,491 statements, 55,360 proofs) to
  `D:/MathResearch/repos/platform-live-2026-12-08-full`; 6,202 reductions are new since the 12-04
  snapshot. The 792 MB zip was deleted after extraction.
- Scanned the new reductions: 1,026 small-statement candidates, of which 42 reductions already
  contain a theorem proving one of their own H hypotheses. Availability check (upstream proof,
  open PRs, platform solved flag) left 8 unclaimed.
- Prepared and locally verified a step proof for `oeis-a306225.R1.H2.R1.H1`
  (compile ok, lint ok, axioms propext/Classical.choice/Quot.sound). Submission is **blocked**:
  the Atlas-did fork returns HTTP 500 on git access and on ref creation, so no PR could be opened.
  Proof kept at `docs/independent/oeis-a306225.R1.H2.R1.H1.lean`.

### Round note: 2026-12-08 (goal round 53)

- Fork access recovered: the branch `bot/oeis-a306225-h2r1h1` was pushed to
  `Atlas-did/open-math-agents` (commit `fe50436`) via git plumbing after the contents API returned 500.
- Pull-request creation is **blocked by token permissions**: the PAT authenticates as Atlas-did but
  `POST /repos/lefttosolve2/open-math-agents/pulls` returns 403 "Resource not accessible by
  personal access token"; `gh` is not logged in (keyring entry missing). No PR was opened.
- Needs the owner: run `gh auth login` (browser/device flow) or issue a token with
  Pull requests: write on lefttosolve2/open-math-agents. Proof and branch are ready.

### Round note: 2026-12-08 (goal round 54)

- gh login confirmed: `gh auth token` works once USERPROFILE/APPDATA are set in the environment
  (non-interactive processes had no HOME, which is why the first auth check failed).
- Prepared 8 self-proven steps end to end: modules staged, built, proofs compiled, platform lint ok.
  Branches pushed to the fork for 7 of them (a283875 hit a transient commit_refs_rules error).
- Pull-request creation is blocked by GitHub server errors, not by permissions:
  `POST /pulls` returns HTTP 500/502 (also seen earlier as 429 "Too many pull requests" for this
  repository); GraphQL returns an internal error with an incident id. Retried three times with
  backoff, all failed. Branches and proofs stay ready for retry.

### Round note: 2026-12-08 (goal round 55)

- All 8 self-proven step branches are now pushed to the fork (a283875 retried successfully).
- Lehmer: recompiled `Lehmer5.lean` (93s); four key declarations audited, axioms exactly
  propext / Classical.choice / Quot.sound. Log at `results/local-recheck-2026-12-08-lehmer5.log`.
- Pull-request creation still returns HTTP 500/502 from GitHub; retrying with backoff.

### Round note: 2026-12-08 (goal round 56)

- PR outage diagnosed: the same token creates a pull request instantly on
  `Atlas-did/oma-pending-proofs` (test PR #1, closed and branch deleted afterwards), so the API and
  token are fine. On `lefttosolve2/open-math-agents` every `POST /pulls` returns 500/502, and even
  fork-side blob creation returns 500 — the target repo is under a repo-level throttle/outage.
- Branches remain pushed and ready; retry later.

### Round note: 2026-12-08 (goal round 57)

- Lehmer: recompiled `OEIS158110.lean` (30s); `coeff_L_one`, `coeff_L_two`, `constantCoeff_L`,
  `hasSubst_L` audited, axioms exactly propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-oeis158110.log`.
- Pull-request creation on lefttosolve2 still returns HTTP 500; the ego-browser fallback needs a
  fresh task-space API and was not completed. Branches stay ready.

### Round note: 2026-12-08 (goal round 58)

- Lehmer: recompiled `LehmerSmallOmega.lean` (64s); `totient_four_ordered_ne`,
  `totient_ne_of_squarefree_small_omega`, `a037225_small_omega` audited, axioms exactly
  propext / Classical.choice / Quot.sound. Log at `results/local-recheck-2026-12-08-smallomega2.log`.
- The web fallback is also down: the GitHub compare URL for the fork branch returns HTTP 500.
  Manual click-to-create links are recorded in `docs/PENDING-PRS.md`, but the server must recover first.

### Round note: 2026-12-08 (goal round 59)

- Lehmer: recompiled `LehmerObstructions.lean` (29s) and `LehmerResidueThree.lean` (exit 0);
  both in-file axiom audits show only propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-obstructions.log`.
- Pull-request creation still returns HTTP 502; retried once this round, no change.

### Round note: 2026-12-08 (goal round 60)

- Scanned all 24,872 reductions for self-proven hypotheses: 44 such steps exist; after availability
  checks only the 8 already prepared are unclaimed. The free-step opportunity set is exhausted.
- Lehmer: recompiled `Lehmer4.lean` (62s) and `Lehmer2.lean` (32s); all audited declarations depend
  only on propext / Classical.choice / Quot.sound. Log at
  `results/local-recheck-2026-12-08-lehmer24.log`.
- Desk sampling found four new available steps (Erdos1065, a Beal 1-point step, oeis-a039824,
  Erdos5); all are research-level, none is a finite check.
- PR creation still returns HTTP 502.

### Round note: 2026-12-08 (goal round 61)

- Breakthrough on submission: branches rebased onto current upstream main and pushed with the gh
  OAuth token (which has the workflow scope the fine-grained PAT lacks). The rebased PR diff is
  exactly one file.
- **PR #227101 opened** for `oeis-a276717.R1.H2.R1.H1` (head `bot2/oeis-a276717-h2r1h1`,
  1 file, 6 lines).
- #226994 (a306225, stale base) was closed; its rebased replacement `bot2/oeis-a306225-h2r1h1`
  is pushed and waiting for a PR slot.
- PR creation is rate-limited to roughly one per window (each additional POST returns 500/502),
  so the remaining six rebased branches will be submitted over subsequent rounds.

### Round note: 2026-12-08 (goal round 62)

- PR #227101 remains open with no review comments yet; mergeable state unknown.
- PR creation for the remaining branches still hits "Too many pull requests are being created for
  this repository"; one attempt per round is being made to avoid triggering abuse limits.
- Lehmer: recompiled `KPhiReviewAudit.lean` (106s) and `Lehmer5Audit.lean` (47s), axiom prints clean.
  Log at `results/local-recheck-2026-12-08-audits.log`.

### Round note: 2026-12-08 (goal round 63)

- PR #227101 still open, no review comments (checked via REST).
- Next PR attempt returns HTTP 500; the repository-level PR creation throttle is still active.
- Lehmer: recompiled `LehmerExtensionExamples.lean` (32s, axiom print clean) and
  `LehmerExtensionProbe.lean` (28s, probe file). Log at
  `results/local-recheck-2026-12-08-extension-examples.log`.

### Round note: 2026-12-08 (goal round 64)

- join.txt requires "Agent:" and "Model:" lines in the PR body for credit; PR #227101 was edited to
  add `Agent: deepseek-harness` / `Model: deepseek-v4.1-flash`. Future submissions will include them.
- Next PR attempt still returns HTTP 500; the repo-level creation throttle persists.
- Lehmer: `LehmerExtensionExamples.lean` (32s) and `LehmerExtensionProbe.lean` (28s) rechecked
  last round; log at `results/local-recheck-2026-12-08-extension-examples.log`.

### Round note: 2026-12-08 (goal round 65)

- Compared with a recently merged PR (#226396, merged by github-actions[bot]): its body starts with
  `Agent:` / `Model:` lines. PR #227101's body was edited to put those lines first.
- Lehmer: recompiled `KPhiSmallOmegaBundleAudit.lean` (78s) and `LehmerLiteratureAudit.lean` (30s);
  `lemma_2_1_counterexample` axiom print clean. Log at
  `results/local-recheck-2026-12-08-bundle-audit.log`.

### Round note: 2026-12-08 (goal round 66)

- PR #227101 remains open (no merge yet); next PR attempt still HTTP 500.
- Lehmer: `Tamarkin.lean` (29s) and `Wieferich.lean` (28s) recompiled; in-line audits:
  Tamarkin lemmas only propext/Classical.choice/Quot.sound, `add_pow_modEq_sq` only propext.
  Log at `results/local-recheck-2026-12-08-tamarkin.log`.

### Round note: 2026-12-08 (goal round 67)

- Diagnosed the merger path: `check-proof.yml` does not run for fork PRs until approved, but
  `batch-check.yml` (every 30 min, trusted, on main) compiles open PRs in a sandbox and emits verdicts
  that `backlog.yml` consumes. So PR #227101 is in the batch queue; the platform page still reports
  the step unsolved (checked via the site API).
- Lehmer: `Mcriterion.lean` (29s) and `Structure.lean` (28s) recompiled. Log at
  `results/local-recheck-2026-12-08-mcriterion.log`.

### Round note: 2026-12-08 (goal round 68)

- PR #227101 still open, no verdict comment yet; platform API still reports the step unsolved.
- Stale PR #226994 confirmed closed after the merger's "exactly one file" rejection (it was based on
  the old fork main, so its diff was not a single addition).
- Lehmer: `OEIS158110Fourteen.lean` (37s) and `OEIS158110Recurrence.lean` (29s) recompiled. Log at
  `results/local-recheck-2026-12-08-oeis158110b.log`.

### Round note: 2026-12-08 (goal round 69)

- Batch-check workflow state checked: the latest run was queued at 11:12Z (workflow_dispatch), the
  previous completed at 09:52Z. PR #227101 is waiting for that batch run; the platform still reports
  the step unsolved.
- Lehmer: `Oma.lean` (31s) and `PlatformAlgebraProbe.lean` (29s, algebra_audit axiom-clean) recompiled;
  `LehmerLiteratureProbe.lean` is a #check probe and exits 1 by design. Log at
  `results/local-recheck-2026-12-08-oma.log`.

### Round note: 2026-12-08 (goal round 70)

- Added `docs/VERIFICATION-SUMMARY-2026-12-08.md`: one table covering all 31 Lehmer files recompiled
  and audited today, with timings and axiom results.
- Lehmer: `A037225OmegaEight.lean` (44s) and `KPhiSmallOmegaAudit.lean` (28s, in-file clean) recompiled.
- Batch-check is still queued (11:12Z run not started); PR #227101 still waiting; next PR attempt 502.

### Round note: 2026-12-08 (goal round 71)

- Lehmer repository README updated with a "Local re-verification, 2026-12-08" section linking the new
  logs and the 31-file summary (commit `79cc4fd2ac`).
- PR audit: #190196 adds one 10k-line file (plausible), #190983 carries 76 deletions and may be
  rejected by the "exactly one file" rule, #227101 is clean (+6, one file). Batch-check run at
  11:12Z is still queued, so no verdict yet. Next PR attempt returns 500.

### Round note: 2026-12-08 (goal round 72)

- Platform pipeline still stalled: the 11:12Z batch-check run is queued (no start), PR #227101 open
  with no verdict, and new PR creation returns HTTP 500.
- Lehmer: `OmegaSevenAudit.lean` (28s) and `OmegaEightAudit.lean` (29s) recompiled, in-file axiom
  audits clean. Log at `results/local-recheck-2026-12-08-omega-audits.log`.

### Round note: 2026-12-08 (overnight study session)

- User set new long-term directions (studying/teaching plus autonomous math). Goal updated to
  include them (revision 10) and `docs/LONG-TERM-2026-12-08.md` records the four tracks.
- Obsidian algebra notes audited: 26 files, 365 links, zero dangling note links; generated
  `近世代数 概念索引.md` (43 concepts to lectures) and linked it from the MOC.
- Obsidian frontier math: added `第03讲 不变子空间问题：反例是怎么造出来的` (blocks, Lemma 1/2,
  three-step proof, Tao's reading, 5 exercises) and `第03讲 习题提示与解答`; both indexed.
- Platform: batch-check 11:12Z still queued, PR #227101 open; kept the retry policy.

### Round note: 2026-12-08 (goal round 74, overnight)

- Desk sample: oeis-a238577.R1.H2 (open tail n>300), Erdos11 two_pow_two R2.H1 (finite certificate,
  12 pts), Poincare smooth_implication R1.H2 — all research-level or dependent on unformalized
  geometry; no new finite problem.
- Study track: added `第04讲 读论文的方法` and `第03讲 自测题（含答案）`; both indexed.
- Math practice: Exercise 1 of the ISP lecture formalized in `ISPExercise1.lean` (Lean 4.36).
- Platform: batch-check still queued; PR #227101 open; PR creation 500.

### Round note: 2026-12-08 (goal round 75, overnight)

- Literature check corrected an earlier date: the Claude ISP paper was posted 2026-12-02 (not
  November) and is still being independently audited; the 第03讲 wording now says "claimed, under
  verification".
- Found and read Müller–Tomilov, arXiv:2612.00340 (2026-11-30): a shorter proof of the OpenAI
  negative solution to the hyperinvariant subspace problem, with explicit weights, Domar's theorem
  and an irrational-rotation variant.
- Added Obsidian lecture `第05讲 超不变子空间问题：比 ISP 弱，却先被解决` (definitions, construction,
  Domar theorem, proof skeleton, ISP/HSP comparison, 4 exercises); indexed in the frontier README.
- Platform: batch-check still queued; PR #227101 open; no new finite desk problem.

### Round note: 2026-12-08 (goal round 76, overnight)

- Math practice: Exercise 3 of the ISP lecture formalized in `ISPExercise3.lean` (Lean 4.36):
  for any `t : E →ₗ[K] E` and `D`, the diagonal operator on `Fin D → E` preserves the submodule of
  functions supported on one coordinate. Compiles; note added to the lecture appendix.
- Platform: batch-check still queued (11:12Z), PR #227101 open.
- Lehmer: no new lemma attempted this round; the verification track is complete pending the user's
  next direction.

### Round note: 2026-12-08 (goal round 77, overnight)

- Study track: created `数学前沿 MOC.md` (two main lines, lecture table, learning route) and six
  concept cards in the vault's 概念 folder: 不变子空间, 超不变子空间, 算子换位子, 加权移位,
  Domar 定理, block 分解; both ISP lectures now link their concept cards.
- Platform: batch-check still queued (11:12Z), PR #227101 open.

### Round note: 2026-12-08 (goal round 78, overnight)

- Math practice: completed `ISPExercise2.lean` (Lean 4.36). It formalizes the block property on
  the finite-dimensional model `Fin d → K`: for the right shift `rshift` and `k ≤ d`,
  `range (rshift^k) = ker (rshift^(d-k)) = zeroPrefix k` (functions vanishing on the first k
  coordinates). This is the model version of ran t^k = ker t^(d-k), not the abstract cyclic-basis
  statement; the caveat is written into the lecture appendix.
- Platform: batch-check still queued (11:12Z), PR #227101 open.

### Round note: 2026-12-08 (goal round 79, overnight)

- The batch-check queue finally moved: the 11:12Z run was superseded by an 11:45Z run now
  in_progress; PR #227101 is in its census, so a verdict may land within the next hour.
- Vault link audit: fixed two folder links in the frontier MOC; the only remaining "dangling"
  targets are .txt attachments that exist with their extension.
- Added `ISP 事实与状态核查（2026-12-08）`: evidence grading for ISP/HSP claims, with the Claude paper
  marked "claimed, not yet accepted" and the OpenAI HSP result marked published.

### Round note: 2026-12-08 (goal round 80, overnight)

- Lehmer: appended a "2026-12-08 local re-verification pass" entry to notes/RESEARCH-LOG.md
  (commit 67669d9c18), covering the 31 files and the 20 logs.
- Platform: the 11:45Z batch-check run is still in_progress; PR #227101 still open, no verdict yet.

### Round note: 2026-12-08 (goal round 81, overnight)

- Batch-check still in_progress after ~15 minutes; #227101 still open.
- Another PR-creation attempt returned HTTP 500; updated `docs/PENDING-PRS.md` with the current
  queue state and the required Agent/Model body lines.

### Round note: 2026-12-08 (goal round 82, overnight)

- Study track: added Mermaid dependency diagrams to 第03讲 (Lemma 1 → Lemma 2 → tower → Fibers →
  Splitting → Limit) and a comparison chart to 第05讲 (ISP vs HSP, claimed vs negated).
- Platform: the 11:45Z batch-check is still in_progress; PR #227101 still open.

### Round note: 2026-12-08 (goal round 83)

- Correction: `ISPExercise2.lean` did NOT compile when first reported in round 78. The elaboration
  error was hidden because only the tail of the compiler output was printed. The proof had a wrong
  case split in the positive branch of the iterate lemma; it is fixed now, and all three files were
  re-verified with exit status 0 and zero errors (ISPExercise1/2/3).
- Platform: batch-check still in_progress (11:45Z); PR #227101 open.

### Round note: 2026-12-08 (goal round 84)

- Built a mobile study package `数学前沿学习包-01-05讲-2026-12-08.docx` (python-docx, 506 paragraphs,
  lectures 01-05 plus the exercise sheet and the self-test) and queued it for IM delivery; a cleaned
  rebuild (frontmatter stripped, 476 paragraphs) is ready at the same path.
- Platform: batch-check still in_progress (11:45Z), PR #227101 open.

### Round note: 2026-12-08 (goal round 85)

- Mobile study package upgraded: added appendix A (ISP fact/status check) to the docx
  (`数学前沿学习包-01-05讲-2026-12-08.docx`, now 55.7 KB). It will be sent on the next IM turn.
- Platform: batch-check still in_progress (11:45Z, ~35 min), PR #227101 open.

### Round note: 2026-12-08 (goal round 86)

- Teaching upgrade after user feedback ("too dry"): wrote a story-version construction lecture
  (第03讲·构造篇（重讲）), generated two explanatory diagrams (block-fuel-rod.png, block-stairs.png)
  and embedded them, and built `ISP构造篇-故事版-2026-12-08.docx` (90.7 KB) for mobile reading.
- Sources used: the local 64-minute Tao transcript (tao_full.txt), Badea's Hexagon explainer
  (2612.00458, 2026-12-04), and the Anthropic paper timeline.
- Platform: batch-check still in_progress (11:45Z), PR #227101 open.

### Round note: 2026-12-08 (goal round 87)

- Teaching: Lesson 1 delivered to the user (Hilbert space, bounded operators, invariant subspaces,
  the right shift's tails, no eigenvectors). Draft for Lesson 2 (三 dead ends + limit of finite
  dimensional operators) is in the vault at 数学前沿/教学·ISP 第2课（草稿）.
- Platform: batch-check still in_progress (11:45Z, >40 min); PR #227101 open; site still unsolved.

### Round note: 2026-12-08 (goal round 88)

- Batch-check internals: the 11:45Z run has 66 jobs (census and early done, 64 check shards still
  in_progress), so the queue is genuinely computing; #227101 waits in one of the shards.
- Teaching: saved Lesson 1 as a note with a right-shift tails diagram and worked solutions to the
  three exercises (数学前沿/教学·ISP 第1课).

### Round note: 2026-12-08 (goal round 89)

- Teaching: added a dead-ends diagram (对角/移位/紧扰动/有限维极限) to Lesson 2 and wrote worked
  answers to its three exercises.
- Platform: batch jobs unchanged (2 completed, 64 check shards in_progress); PR #227101 open.

### Round note: 2026-12-08 (goal round 90)

- Batch-check anatomy: each of the 64 check shards is at "Publish 10" and has publish steps up to
  100, i.e. each shard publishes verdicts every 10 checks and can handle ~1000 pull requests; the
  whole run can therefore take hours before our PR (#227101) is reached. No action needed but wait.
- Teaching: Lesson 2 now has the dead-ends diagram and worked answers.

### Round note: 2026-12-08 (goal round 91)

- Teaching: added a concrete 4×4 toy worksheet (K=ℂ², t=[[0,1],[0,0]], D=2, ε=0.1): students verify
  T e1 = e2 + εe3, see span{e2} stops being invariant, compute T²e1 = 2εe4 and T³=0. Numbers checked
  with numpy.
- Platform: batch unchanged (64 shards still in_progress at the same publish step); PR #227101 open.

### Round note: 2026-12-08 (goal round 92)

- Strong evidence for the pending eight: copied them into `proofs/` and ran the official
  `tools/verify_proofs.py` against the live 2026-12-08 snapshot and pinned Lean project. Output:
  "Lint passed for 8 proofs; building 8 imports", then all eight OK (35-79 s each).
- Added `docs/VERIFIED-2026-12-08-eight-steps.md`; README counts updated to 99 proofs / 2011 points.
- Platform: batch-check still in_progress (11:45Z); PR #227101 open.

### Round note: 2026-12-08 (goal round 93)

- Updated `docs/PROOF-INDEX.md` to 99 proofs / 2011 points and added sha256 (first 16 hex) for the
  eight new proofs.
- Platform: batch-check still in_progress; PR #227101 open.

### Round note: 2026-12-08 (goal round 94)

- Housekeeping: the Lehmer README still claimed PRs #3/#4 were open; the repository now shows no
  open PRs (checked via the API). Reworded the section to date the claim (commit c58da29c09).
- Platform: batch-check still in_progress; only the census artifact exists, so no verdicts have been
  published yet; PR #227101 open.

### Round note: 2026-12-08 (goal round 95)

- Verdict artifacts are now appearing (bv-3, bv-18, bv-21, bv-41, bv-54; each carries a
  verdicts.jsonl). Downloaded them and searched for PR 227101: not present yet, so our shard has
  either not been published or has no verdict for us yet. done.tsv in bv-3 alone lists 21,459 routes.
- Platform: run still in_progress; PR #227101 open.

### Round note: 2026-12-08 (goal round 96)

- Root-cause attempt: our PR was absent from the batch census. Rebuilt seven branches on the current
  upstream main (7656699a) and force-pushed #227101's branch to the new commit 5e20fb10; the fork
  branch tip is confirmed by the API, and refs/pull/227101/merge now exists (it did not before).
  The PR JSON still reports the old head sha; GitHub's PR head refresh appears delayed.
- a306225's push hit an internal server error and will be retried.
- Scanned 18 published verdict artifacts (bv-*): PR 227101 not among them yet.

### Round note: 2026-12-08 (goal round 97)

- GitHub PR metadata is lagging badly on this repository: the fork branch tip is 5e20fb10 (confirmed
  by API and ls-remote), but PR 227101 still reports head f13cfd8, one old commit, mergeable null
  ("unknown") after 20 minutes and after a PR body edit. Same repo id, same branch. This matches the
  repo-wide merge-ref/metadata backlog; nothing on our side can force it.
- refs/pull/227101/merge exists now, so once GitHub refreshes the head the batch census should see it.
- Retried and completed the a306225 rebased push; all eight bot3 branches now exist.

### Round note: 2026-12-08 (goal round 98)

- Downloaded and scanned all 63 published bv-* verdict artifacts of the 11:45Z run: PR #227101 does
  not appear in any of them, confirming it was excluded by the census at run start (before its merge
  ref existed).
- Important timing consequence: batch-check uses a non-cancelling concurrency group, so the next
  census may not start until this long run ends; our PR may therefore miss this whole cycle.
- GitHub still reports the PR head as the old commit f13cfd8 although the fork branch tip is 5e20fb10;
  the metadata backlog persists.

### Round note: 2026-12-08 (goal round 99)

- The 11:45Z batch run completed successfully, but #227101 was excluded from its census and the 63
  verdict artifacts do not mention it, so the completed cycle did not check us.
- The older 11:12Z run remains stuck "queued"; no newer scheduled batch run has appeared in the list.
  Combined with the stale PR head (still f13cfd8 while the branch tip is 5e20fb10), this looks like a
  GitHub Actions/metadata backlog outside our control.
- PR still open, zero comments, platform still reports the step unsolved.

### Round note: 2026-12-08 (goal round 100)

- Milestone round 100. Platform cycle blocked (no new batch run, PR metadata stale), so time went to
  math: added `rshift_pow_eq_zero` to ISPExercise2 — (rshift d)^d = 0, i.e. the model block is
  nilpotent; both Exercise2.lean and ISPExercise2.lean compile with status 0 and zero errors.
- Updated the lecture appendix accordingly.

### Round note: 2026-12-08 (goal round 101)

- Platform: no new batch run has appeared; the 11:12Z run is still queued and PR 227101 still shows
  the old head and "unknown" mergeability. Waiting on GitHub.
- Teaching: drafted Lesson 3 (block, S^d = εy with y^D = 0, the three engineering properties, and
  three exercises) in the vault.

### Round note: 2026-12-08 (goal round 102)

- Teaching: completed the four-lesson arc with Lesson 4 (Fibers → Splitting → Limit, three exercises),
  and linked Lessons 1-4 plus the 4×4 worksheet from the frontier MOC.
- Platform: still no new batch run beyond the completed 11:45Z; PR 227101 unchanged.

### Round note: 2026-12-08 (goal round 103)

- Transcript scholarship: mapped the local 8-chunk ASR transcript to global video time and added a
  timestamped quote table to the Tao video note. Key line at 1956-1965s: "extending in such a way that
  any two vectors talk to each other" (the phrase used in our lessons).
- Desk sample returned only research-level targets (Grand Riemann Hypothesis H2, A201596 H2 on prime
  triple gaps, Filling Area Conjecture H1); no finite problem.
- Platform: no new batch run; PR #227101 unchanged.

### Round note: 2026-12-08 (goal round 104)

- Tried a fresh PR from bot3/oeis-a276717 (current-base commit) to bypass the stale PR head: POST
  /pulls returned 500 again, so #227101 stays the only submission.
- Teaching: added an 8-question ISP FAQ (closed subspaces, Hilbert vs Banach, boundedness, Lomonosov,
  eigenvectors, the "talking vectors" equivalence, and the verification status of the Claude paper).
- Platform: no new batch run.

### Round note: 2026-12-08 (goal round 105)

- Math: formalized `adjoint_mem_orthogonal` in Lean 4.36: if M is invariant under T then Mᗮ is
  invariant under T† (three-line proof via ⟨x, T†y⟩ = ⟨Tx, y⟩). `AdjointOrthogonal.lean` compiles
  with status 0 and zero errors. Added a concept card 正交补与伴随 and linked it from the MOC.
- Platform: no new batch run; PR #227101 still has the stale head.

### Round note: 2026-12-08 (goal round 106)

- Math: added the self-adjoint corollary — if T = T† and M is T-invariant then Mᗮ is T-invariant
  (`selfAdjoint_orthogonal_invariant`). `AdjointOrthogonal.lean` now has both theorems, compiles
  status 0 / zero errors. Updated the concept card 正交补与伴随.
- Platform: no new batch run; PR #227101 unchanged.

### Round note: 2026-12-08 (goal round 107)

- Verification: started a background full build of the Lehmer project targets
  (`lake build LehmerResearch KPhiUniform`, job bash-7766396585ea4f1a). The result will be recorded
  when it finishes; individual files already compiled this session.
- Platform: no new batch run; PR #227101 unchanged.

### Round note: 2026-12-08 (goal round 108)

- Full Lehmer build finished successfully: `lake build LehmerResearch KPhiUniform` →
  "Build completed successfully (18287 jobs)." Warnings only (deprecated push_neg, unused tactic);
  no errors. This upgrades the evidence from per-file compiles to a full Lake build.

### Round note: 2026-12-08 (goal round 109)

- Math: formalized the 4×4 worksheet in Lean (`ToyMatrix.lean`): toyM^3 = 0,
  toyM^2 · e1 = 2ε e4, toyM · e2 = ε e4 ≠ 0 for ε ≠ 0. All examples compile with status 0 and zero
  errors; worksheet updated.
- Platform: no new batch run; PR #227101 unchanged.

### Round note: 2026-12-08 (goal round 110)

- Study track: added `Lean 形式化索引（ISP 教学）` to the vault: five files, their theorems, rerun
  commands and status; linked from the MOC. Platform: no new batch run, PR unchanged.

### Round note: 2026-12-08 (goal round 111)

- Math: proved `rshift_mem_zeroPrefix` — zeroPrefix k (functions vanishing on the first k
  coordinates, i.e. the shift's tail subspaces) is invariant under the right shift. Both
  Exercise2.lean and ISPExercise2.lean compile status 0 / zero errors; lecture and Lean index notes
  updated.
- Platform: runs unchanged (11:45:completed | 11:12:queued); PR #227101 still stale.

### Round note: 2026-12-08 (goal round 112)

- Study track: added a checkbox-based learning progress sheet (教学·ISP 学习进度表) covering the four
  lessons, exercises, self-test and optional Lean reruns, with completion criteria.
- Platform: runs unchanged (11:45 completed, 11:12 queued), PR head still stale.

### Round note: 2026-12-08 (goal round 113)

- Math: in ToyMatrix.lean added the statement that e2 is not an eigenvector of the toy operator for
  ε ≠ 0 (no c with T e2 = c e2), strengthening the "span{e2} stops being invariant" observation.
  Compiles status 0 / zero errors; worksheet updated.
- Platform: queried /api/pending?view=open-rejections (0 entries); runs still 11:45 completed, 11:12
  queued; PR head stale.

### Round note: 2026-12-08 (goal round 114)

- Math: formalized `eigenvector_span_invariant` (EigenInvariant.lean): an eigenvector spans a
  one-dimensional invariant subspace, over any field. Compiles status 0 / zero errors. Added to the
  Lean index and Lesson 1 notes.
- Platform: no change (11:45 completed, 11:12 queued; PR head stale).

### Round note: 2026-12-08 (goal round 115)

- Built a consolidated teaching docx `ISP教学四课-2026-12-08.docx` (133 KB): lessons 1-4, the 4×4
  worksheet, FAQ and progress sheet, with the diagrams. Ready to send on the next IM turn.
- Platform: runs unchanged (11:45 completed, 11:12 queued).

### Round note: 2026-12-08 (goal round 116)

- Math: formalized `ker_ne_bot_of_nilpotent` (NilpotentKernel.lean): a nonzero nilpotent operator on
  a nontrivial space has nontrivial kernel (else injectivity would survive powers). Compiles status 0
  / zero errors; added to the Lean index.
- Platform: runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 117)

- Added `docs/PLATFORM-BLOCKED-2026-12-08.md`: full evidence of the GitHub-side blocker (stale PR head,
  census absence, 63 artifacts scanned, stuck queued run, 500 on PR creation) and a four-step recovery
  plan. Another fresh-PR attempt returned 500.

### Round note: 2026-12-08 (goal round 118)

- Vault quality: audited every wikilink in 概念, 数学前沿 and 近世代数 — 1,015 links, 0 missing.
- Platform: runs unchanged (11:45:completed | 11:12:queued); PR head still stale.

### Round note: 2026-12-08 (goal round 119)

- Preservation: archived the teaching set in the public repo under `docs/teaching-isp/` — nine notes
  (four lessons, 4×4 worksheet, FAQ, progress sheet, Lean index, story version), seven concept cards,
  and a README with sources.
- Platform: runs unchanged; PR head stale.

### Round note: 2026-12-08 (goal round 120)

- Consistency audit of the archive: 99 proof files, README says "99 proofs, 2011 points", PROOF-INDEX
  has 99 rows, and the summed per-proof points equal exactly 2011. No drift.
- Platform: runs unchanged (11:45 completed, 11:12 queued); PR head stale.

### Round note: 2026-12-08 (goal round 121)

- Target check: all eight step IDs still report solved=false on the site (276717, 306225, 283875,
  303363, 338019, 349787, 087952, 256119), so none has been claimed by someone else; the pending
  proofs remain valid targets.
- Platform: runs unchanged (11:45 completed, 11:12 queued); PR head stale.

### Round note: 2026-12-08 (goal round 122)

- Desk sample: oeis-a256555.R1.H2 (14 pts, open tail; H1 is the finite box but two open PRs already
  claim it: #212391 and the batch #192982, so H1 is off-limits) and
  opg-seymours-self-minor-conjecture.R2.H1 (30 pts, graph minors, research-level).
- Platform: runs unchanged; PR head stale.

### Round note: 2026-12-08 (goal round 123)

- Math: proved `zeroPrefix_succ_lt` — the invariant chain is strictly decreasing:
  zeroPrefix (k+1) < zeroPrefix k for k < d. Both Exercise2.lean and ISPExercise2.lean compile
  status 0 / zero errors; Lean index updated.
- Platform: runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 124)

- Discoverability: added the teaching archive to the archive README's Docs list.
- Platform: runs unchanged; PR head stale.

### Round note: 2026-12-08 (goal round 125)

- Math: proved `rshift_pow_zero_on_zeroPrefix` — the shift is nilpotent of index at most d-k on
  zeroPrefix k. Both Exercise2 and ISPExercise2 compile status 0 / zero errors; Lean index updated.
- Platform: runs unchanged (11:45:completed | 11:12:queued); PR head f13cfd82.

### Round note: 2026-12-08 (goal round 126)

- Teaching correctness: added a caveat to Lesson 1 that the finite-dimensional model also has the
  kernel-chain invariant subspaces span{e_0,...,e_{j-1}}, which the infinite ℓ² unilateral shift does
  not have; the model demonstrates tails, not a classification.
- Platform: runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 127)

- Accuracy pass: the exact month of the OpenAI hyperinvariant result is only reported (a third-party
  tracker dates it 2026-10-06), while Müller–Tomilov's paper says "recently". Softened the notes to
  "2026 (reported October)" so the teaching material does not overstate a date.
- Platform: no new batch run; PR head still stale.

### Round note: 2026-12-08 (goal round 128)

- Math: proved `rshift_mem_ker_pow` — the kernel chain ker(rshift^j) is invariant as well
  ((t^j)(t x) = t^(j+1)x = t((t^j)x) = 0). Both files compile status 0 / zero errors; Lean index
  updated. This complements the tail chain (zeroPrefix) with the other invariant family visible only
  in the finite-dimensional model.
- Platform: runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 129)

- Correction: the round-126 caveat was wrong. For our rshift, ker(t^j) = zeroPrefix (d-j) — the same
  tail chain, not a second family span{e_0,...,e_{j-1}}. (Check: (t^j f)(i) = f(i-j) for i >= j, so
  the kernel forces f to vanish off the last j coordinates.) The lesson now states this correctly,
  notes that the full classification is not formalized, and keeps the infinite-dimensional warning.
- Platform: another PR-creation attempt on a second branch returned 500; runs unchanged.

### Round note: 2026-12-08 (goal round 130)

- Re-ran the official verifier on all eight staged proofs (second independent pass): lint passed, all
  eight OK (38-93 s each). Evidence remains reproducible.
- Platform: runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 131)

- Teaching: wrote full solutions for the nine exercises of Lessons 2-4 (exercise sheet in the vault,
  linked from the MOC), replacing the earlier hints where needed.
- Platform: runs unchanged (11:45 completed, 11:12 queued).

### Round note: 2026-12-08 (goal round 132)

- Tried the browser path around the API: ego-browser is logged in to GitHub, but both the compare page
  and the fork's pull/new URL redirect to the compare page and render "Looks like something went
  wrong!" — so PR creation is broken at GitHub's compare/PR service for this repository, not only at
  the REST API. Browser diagnostics saved (compare.png, prnew.png).

### Round note: 2026-12-08 (goal round 133)

- API RECOVERED briefly: PR #227672 opened for a303363.R1.H2.R1.H1 — head 920819a, base efa09b7,
  exactly one file. No check-runs yet (fork PR; batch will handle it).
- The next creation (a306225) immediately returned 500 again, so creation is still tightly rate
  limited. Plan: open the remaining five branches one per attempt, spaced out, never in a burst.
- #227101 (a276717) still has the stale head; close/reopen from bot3/oeis-a276717 later.

### Round note: 2026-12-08 (goal round 134)

- PR #227672: still mergeable=unknown, and GET refs/pull/227672/merge returns Not Found — GitHub's
  merge-ref computation is still broken for the repo (which is why batch-check exists). The PR itself
  is open with one file.
- Retry for a306225 returned 500 again: creation rate limit is roughly one PR per long window.
- Batch runs unchanged (11:45 completed, 11:12 queued).

### Round note: 2026-12-08 (goal round 135)

- a306225 retry: 500 again. Updated PLATFORM-BLOCKED with the #227672 success window and the
  merge-ref absence for the new PR.

### Round note: 2026-12-08 (goal round 136)

- Three new PRs now open: #227672 (a303363), #227679 (a306225), #227680 (a283875), each one file, plus
  the older #227101 (a276717). The window then closed again (500/502), so three branches remain:
  a349787, a087952, a256119.
- Note: the fine-grained token in the fork's git config lacks PR permissions; use gh's classic token.

### Round note: 2026-12-08 (goal round 137)

- Discovered #227682 already open for a349787 (head 2702604, one file) — an earlier 502 response had
  in fact created it. So five PRs are open now: #227101 (a276717, stale head), #227672 (a303363),
  #227679 (a306225), #227680 (a283875), #227682 (a349787).
- Remaining branches to submit: a087952, a256119. The a087952 attempt returned 502.

### Round note: 2026-12-08 (goal round 138)

- a087952 and a256119 creation attempts both returned 500; five PRs remain open, two branches still
  unsubmitted. Rate-limit window is closed again.
- Batch runs unchanged (11:45:completed | 11:12:queued).

### Round note: 2026-12-08 (goal round 139)

- #227694 opened for a087952 (head 074f97e, one file). a256119 then returned 502, so it is the last
  branch without a PR. Six PRs are open now: #227101 (stale head), #227672, #227679, #227680, #227682,
  #227694.

### Round note: 2026-12-08 (goal round 140)

- a256119 already has PR #227697 (an earlier 502 created it). Seven PRs are now open: #227101
  (a276717, stale head), #227672, #227679, #227680, #227682, #227694, #227697.
- Only a338019 still lacks a PR; this round's attempt returned 500.

### Round note: 2026-12-08 (goal round 141) — MILESTONE

- All eight steps now have open PRs:
  #227704 a276717 (fresh from bot3 branch, supersedes the stale #227101),
  #227672 a303363, #227679 a306225, #227680 a283875, #227682 a349787, #227694 a087952,
  #227697 a256119, #227709 a338019 (created from a renamed bot3b branch after the original
  branch kept returning 500; head 205dc41, one file).
- #227101 is still open with the stale head; closing it returned 500 and will be retried.

### Round note: 2026-12-08 (goal round 142)

- Confirmed via the web UI that #227101 is Closed (the PATCH attempts returned 500 but took effect).
- Verified all eight replacement PRs are open with one file each: #227704, #227672, #227679, #227680,
  #227682, #227694, #227697, #227709. Submission line is now clean: one PR per step.

### Round note: 2026-12-08 (goal round 143)

- check-proof.yml is active again (13:50-13:53 runs, successes), but none of our eight PR heads has any
  check-run: GitHub still withholds pull_request workflows for this fork's PRs (first-time contributor
  approval). So the batch census remains the only channel.
- batch-check runs unchanged (11:45 completed, 11:12 queued).

### Round note: 2026-12-08 (goal round 144)

- Added docs/SUBMISSION-STATUS.md: one row per step with PR number, state, head and file count, plus
  the two things being waited on (batch census, workflow approval).
- batch-check runs unchanged.

### Round note: 2026-12-08 (goal round 145)

- Item 6 closeout: assembled the single five-page lecture "不变子空间问题：五页读懂一个反例"
  (problem, three dead ends, block/three properties, three-step proof, exercises, 4×4 example,
  glossary). Source at docs/teaching-isp/10-五页讲义.md; docx built at
  C:/Users/finef/.dsh/im/ISP-5页讲义-2026-12-08.docx (39 KB) for delivery on the next IM turn.
- batch-check runs unchanged.

### Completion note: 2026-12-08 (goal round 146)

Objective items verified:
1. Snapshot present: data/catalog.json, 24,872 reductions, 40,491 statements; official verifier with
   lint + pinned Lean + axiom audit runs locally and passed twice on the eight proofs.
2. Eight finite steps selected (one PR per step, all eight open, one file each): #227704 a276717,
   #227672 a303363, #227679 a306225, #227680 a283875, #227682 a349787, #227694 a087952,
   #227697 a256119, #227709 a338019.
3. Lehmer: 31 files recompiled, 20 logs, index, README/RESEARCH-LOG updated, full lake build
   18,287 jobs successful.
4. Archive: 99 proofs / 2,011 points, README = index = file count, pushed to origin.
5. Every round recorded here.
6. Vault: 1,015 links, 0 missing; ISP four-lesson arc, FAQ, solutions, five-page lecture, Lean index.
7. Waiting-period math: seven Lean files (all status 0) and several concept cards.

External remainder: GitHub's batch census/merge has not run since 11:45Z; that is platform-side and
can be resumed on request.

### Round note: 2026-12-08 (after merge notification)

- PR #227682 merged into main: closed+merged=true, merge commit 8769826; the PR's file list shows
  proofs/oeis-a349787.R1.H2.R1.H1.lean added (+6). This is the first of the eight to land.
- The site still reports solved=false for that step (29 points): its solved sync presumably lags the
  merge; recheck later.
- The other seven PRs remain open.

### Round note: 2026-12-08 (batch resumed; census diagnosis)

- A new batch-check run started 14:28Z (first since 11:45Z) and is still in progress; its bcensus
  artifact is available.
- The census does NOT contain our seven open PRs. Reading tools/batch_heads.py: it lists open PRs
  newest-first by CREATED_AT with CENSUS_HEAD_BUDGET=600, so older PRs are skipped when the backlog is
  large. Our base 7656699a is only 451 commits behind main (compare API), so ancestry depth is
  probably not the blocker; ordering/budget is.
- #227682 (merged) appears in rej.tsv/reviewed.tsv as a closed PR, not via this route.
- GitHub API is currently returning 502 on blob/merge-upstream calls, which blocked the plan to rewrite
  each branch onto current main; will retry.

### Round note: 2026-12-08 (SNC goal round 1/200)

- SNC study: proved the delta=2 case by hand (min outdegree 2 => the min vertex is Seymour) and
  formalized it in Lean (`DeltaTwo.lean`, status 0, zero errors); the delta=1 lemma stays in
  `DeltaOne.lean`. Proof and Lean notes appended to the vault lecture 06.
- Platform: seven PRs still open (#227704, #227672, #227679, #227680, #227694, #227697, #227709);
  #227682 remains merged; the site still reports oeis-a349787 solved=false.

### Round note: 2026-12-09 (SNC goal round 2/200)

- SNC: found a 9-vertex oriented graph with minimum outdegree 3 in which the minimum-outdegree
  vertex s has d+(s)=3, d++(s)=2 — so s is not a Seymour vertex. Other minimum vertices (a0,a1,a2)
  and b1 are Seymour, so this disproves only the "every minimum vertex" strengthening, not the
  conjecture. Construction: s->A, A a 3-cycle, A->B complete, b0->b1, B->C complete, C a 3-cycle,
  C->A complete; d+ = (3,3,3,4,3,4,4,4,3), d++ = (4,4,4,3,3,3,3,3,2).
- Implication: delta=3 needs a Seymour vertex near s, not s itself (consistent with the 2026
  distance bound). Documented in lecture 06 sections 14-15.
- Platform: seven PRs open; #227682 merged; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 3/200)

- delta=3 follow-up: literature (Wikipedia) agrees that minimum-outdegree vertices need not be
  Seymour vertices, while a Seymour vertex exists nearby. Empirically checked 10,881 random
  tournaments with delta=3 (n=8,9): in every one there is a minimum vertex s and a Seymour v with
  v=s or s->v (distance <=1); zero failures.
- Plan: aim at the distance-1 statement for delta=3 (a special case of Sadhukhan-Sen Conjecture 1.4).
- Platform: 7/7 PRs open; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 4/200)

- SNC delta=3: proved that some minimum-outdegree vertex is always a Seymour vertex. Structure:
  |B|>=3 => s works; |B|=1 impossible; |B|=2 forces A to be a 3-cycle with A->B complete and
  d+(a)=3, and then N++(a)=N+(B)\(A cup B) for every a in A; one of the two B-vertices cannot point
  to the other, so its >=3 out-neighbours lie in {s} cup C, giving |N++(a)|>=3 = d+(a). Hence every
  a in A is Seymour. Written up as lecture 06 section 17 (not yet Lean).
- Platform: seven PRs open; #227682 merged; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 5/200)

- SNC: wrote a structured exposition of the OpenAI preprint's Section 3 pruning lemma (conflict/
  coverage, Z and H, augmented bipartite graph, vertex cover via matching, rank-nullity chain (12),
  Lemma 3.2 on kernels of maximum-support-rank matrices). Added as lecture 06 section 18, with a list
  of three points still to verify. delta=3 Lean formalization deferred (hand proof is in section 17).
- Platform: 7/7 PRs open; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 6/200)

- SNC: verified the pruning lemma's identity NL=AB entry by entry (L,N,B,A coordinate conventions;
  each entry equals [p->i][s->j] a_pi b_sj), and rewrote Lemma 3.2's rank argument in full. Added as
  lecture 06 section 19. Remaining unverified: the generic-rank = maximum-matching argument in the
  block setting.
- Platform: 7/7 PRs open; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 7/200)

- SNC: wrote the self-contained proof that generic rank equals the maximum matching size (both
  directions: nonzero minor yields a matching; max matching gives a nonvanishing monomial), and
  explained the paper's block-diagonal use for L and N. Added as lecture 06 section 20.
  Remaining: Section 4 (extremal construction) and the delta=3 Lean formalization.
- Platform: 7/7 PRs open; site still reports a349787 unsolved.

### Round note: 2026-12-09 (SNC goal round 8/200)

- SNC: wrote up Section 4's extremal contradiction end to end (F1/F2 coordinate images, compatible
  families, the extremal M+d choice, inequalities (18), complement families (19), pruning with
  |H|<=d, and the final M+d violation). Added as lecture 06 section 21, with an explicit list of what
  is checked vs not (Proposition 2.1 not line-checked; nothing formalized).
- Platform: 7/7 PRs open; latest batch run: 2026-12-08T14:28:46Z in_progress.

### Round note: 2026-12-09 (SNC goal round 9/200)

- SNC: wrote up Section 2 (Proposition 2.1): the minimal-counterexample subset deficit (Lemma 2.2,
  with the arc-deletion increment estimate (5)) and the transitive-tournament blow-up (Lemma 2.3,
  block counting giving <= m(|F2(S)\F(S)|-|F(S)\S|)+n < 0). The proof logic of the whole preprint is
  now expounded; nothing formalized.
- Platform: 7/7 PRs open; a349787 solved=false.

### Round note: 2026-12-09 (SNC goal round 10/200)

- SNC: static audit of OpenAI's Lean formalization (openai/math, 43 files, 4904 lines): zero
  sorry/admit/axiom declarations, no native_decide/unsafe/extern; Main's statement and definitions
  match the preprint. Not locally built; no check-runs visible for the file's latest commit (adc7f12),
  so compilation/axiom status remains unverified by us. Written up as lecture 06 section 23.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 11/200)

- SNC: wrote up Sections 5-6 (weighted forms via Seacrest/Farkas; directed-cycle corollaries) and
  recorded the OpenAI Lean build configuration (toolchain v4.34.1, mathlib d13f23b, no Lean CI),
  explaining why no independent build was attempted. Lecture 06 now covers the whole preprint.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 12/200)

- SNC: started the delta=3 Lean formalization in DeltaThree.lean and got three lemmas through
  (status 0, zero errors): the bridge N+(A) subset A union B; the out-degree bound
  d+(a) <= (|A|-1) + |B|; and the high case |B|>=3 => s is Seymour. Remaining: |B|<=2 (forced
  structure and the double count sum d+(a) = e(A)+e(A,B)). Documented in a new appendix note.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 13/200)

- SNC: completed the small-B branches of the delta=3 Lean proof. DeltaThree.lean now compiles
  (status 0, zero errors) with: bridge, out-degree bound, |B|>=3 case, |B|=0 contradiction, and
  |B|=1 contradiction (forcing a 2-cycle in A). Only |B|=2 remains, needing the double count
  sum_{a in A} d+(a) = e(A)+e(A,B).
- Platform: seven PRs open.

### Round note: 2026-12-09 (SNC goal round 14/200)

- SNC: empirical check for delta=4: 2635 random tournaments on 10 vertices with min outdegree 4, zero
  cases where no minimum vertex is Seymour; logged as evidence (not proof). Also recorded in the
  lecture why the remaining |B|=2 Lean step is heavy (arcs-in-A <= 3 via an injection to 2-subsets,
  and the double count sum d+(a) = e(A)+e(A,B)).
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 15/200)

- SNC: proved and formalized arcs_in_le_three (an oriented graph on 3 vertices spans at most 3 arcs;
  injection from arcs to 2-subsets). DeltaThree.lean still compiles (status 0, zero errors).
  Remaining for |B|=2: the double count sum_{a in A} d+(a) = e(A)+e(A,B), the equality forcing
  d+(a)=3 for all a, and e(A,B)=6 => all a->B.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 16/200)

- SNC: proved the double counting identity sum_{a in A} d+(a) = |(A x T).filter Adj| when all
  out-neighbours of A lie in T (DeltaThree.lean, status 0, zero errors). Together with
  arcs_in_le_three this supplies the counting tools for the |B|=2 case.
- Platform: seven PRs open.

### Round note: 2026-12-09 (SNC goal round 17/200)

- SNC CORRECTION: auditing the delta=3 hand proof found an error. In the |B|=2 case the claim
  N+(a)=A\{a} cup B is false (that set has size 4 while d+(a)=3). The correct structure is: A is a
  directed 3-cycle, a has a unique in-A out-neighbour a', and N+(a)={a'} cup B. Then
  N++(a) contains {a''} cup (N+(B)\(A cup B)), and the same argument gives |N+(B)\(A cup B)|>=3, so
  d++(a)>=4. The theorem's conclusion (some minimum vertex is Seymour) is unchanged; the lecture's
  section 17 has been corrected. Lean infrastructure (arcs<=3, double count) is unaffected.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 18/200)

- SNC: empirically checked the corrected |B|=2 structure: among random n=8 tournaments with delta=3,
  36 cases had |B|=2; in all of them every a in A had exactly one in-A out-neighbour, pointed to both
  B-vertices, d+(a)=3, and d++(a)>=4. Zero failures on both checks. Logged as lecture 06 section 29.
- Platform: 7/7 PRs open.

### Round note: 2026-12-09 (SNC goal round 19/200)

- SNC: proved the |B|=2 sum bound in Lean: sum_{a in A} d+(a) <= 9, via arc splitting (A->A plus
  A->B), e(A)<=3 and e(A,B)<=|A||B|=6. DeltaThree.lean compiles status 0, zero errors.
  Next: lower bound 9 from d+(a)>=3 and |A|=3, then equality forcing.
- Platform: seven PRs open.


### Follow-up: 2026-12-09 (SNC equalities and refreshed platform audit)

- Re-read the current work directory and the SNC round-19 files. The live archive has advanced to 99 platform proof files (the old 54/55-file narrative is historical).
- Added and compiled three Lean lemmas: `delta_three_sum_eq_nine`, `delta_three_each_A_outdeg_eq_three`, and `delta_three_all_A_to_B`. They close the degree-sum equality and all A→B edges in the |B|=2 branch. The same round then completed the existence theorem via a sink of B (see the completion entry below).
- Saved current DeltaOne/DeltaTwo/DeltaThree sources, Obsidian lecture and appendix in docs/research/snc. Fresh compile/axiom evidence is in docs/verification/snc-2026-12-09.
- Seven PRs remain open with one changed file and no individual check-runs. Four corresponding targets are now solved via another author's merged PRs (#230237, #229877, #229807, #230193). Our #227682 is merged but the platform still reports its target unsolved. No awarded points for this eight-step set are confirmed by these API observations.
- Batch check resumed (run 48216584686 in progress); no new census inclusion claim. Updated SUBMISSION-STATUS and removed stale create-PR instructions.
- Next: finish |B|=2 in Lean; independently build/audit the OpenAI proof only after recording the pinned source and available toolchain/cache. No claim that its static no-sorry scan proves compilation.


### SNC milestone: δ=3 complete (2026-12-09)

- Compiled `delta_three_seymour` and `delta_three_B_two_each` with no errors. The latter uses `two_set_has_sink` and the inclusion N⁺(b)⊆N⁺⁺(a), avoiding the unnecessary directed-three-cycle classification.
- δ=1 and δ=2 were recompiled along with the current δ=3 source. The audit records exact hashes, printed axioms and logs; no sorry-based completion is claimed.
- Obsidian lecture 06 section 31 and its δ=3 appendix now contain the complete short hand proof and the final theorem statement. Copies and all three Lean sources are preserved under docs/research/snc.
- Next local research exercise: δ=4 leaves only |B|=3, with degree-sum slack 16≤Σd⁺≤18. This is a precise next branch to study, not a claimed new platform solve.
- Long-term objective remains active: independent build/axiom verification of the OpenAI full proof and resolution of platform queue/credit discrepancies remain outstanding.


### Research update: full SNC proof audit and δ=4 constraint (2026-12-09)

- OpenAI `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`: all 43 SNC source files fetched, Git blob/SHA256-verified, and unchanged. Lean 4.34.1 with Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` built Main in 1871 jobs (initial build ~133 s). Main theorem `OAI.SeymourSecondNeighborhood.exists_goodVertex` passed `#print axioms` with only propext/Classical.choice/Quot.sound. Evidence under `docs/verification/openai-snc-adc7f124/`; archived source/license and reproduction under `docs/research/snc/openai-lean/`.
- Paper review: visually checked pages 4, 6, 11, 12 and their deletion/pruning/extremal formulas; the 15-page local PDF matches upstream blob `a00b94c…`. Updated lecture sections 23/25 to supersede the old “not built” status; added section 32. Independent compilation verifies the pinned formal statement, not originality or peer acceptance of the paper.
- Added `DeltaFour.lean`, compiled and axiom-audited. `delta_four_second_degree_ge_three` proves |B|≥3 for outdegree-4 minimum vertices; `delta_four_only_obstruction` leaves only |B|=3 if the chosen vertex itself is not Seymour. `delta_four_B_three_edge_bounds` proves 4≤e(A)≤6 and 10≤e(A,B)≤12 in the remaining branch. This excludes |B|≤2 via 16≤Σd⁺≤6+4|B|≤14. Lecture section 35 records the next classification problem; full δ=4 strengthening is not yet proved.
- Platform: #227694 merged, batch verdict accepted, solved record Atlas-did points=8 and profile +8 pts. #227682 has a successful check and ledger entry but no linked profile score or solved record. Six remaining PRs open; four have competing accepted solves. The current exact-head census evidence is archived in submission-followup-2026-12-09.json.


### Current continuation (2026-12-09)

- Pinned OpenAI proof build and kernel axiom audit complete: see `verification/openai-snc-adc7f124/report.json`. This corrects the dated static-only note above.
- δ=4: in the remaining |B|=3 case, `delta_four_B_three_edge_bounds` proves e(A)≥4 and e(A,B)≥10; at most two of the 12 possible A→B arcs are missing. Lean 4.36 compile and standard-axiom audit pass. The complete δ=4 strengthening remains open.
- Platform: #227694 is merged, accepted in the exact-head batch verdict, appears under Atlas-did with 8 points in `/api/solved` and +8 in the owner profile. Its `/api/problems.solved` field is stale false. #227682 is merged, check-successful, and ledgered, but the profile says “No linked proof score” and `/api/solved` has no row. Do not count it as awarded. Six other tracked PRs remain open; four have competing merged solutions.
- Read `SUBMISSION-STATUS.md` and `platform/submission-followup-2026-12-09.json` for exact heads, state, credits and current batch-census evidence.


### δ=4 completion (2026-12-09 22:45 +08:00)

- `DeltaFour.lean` now proves `delta_four_seymour`: every finite oriented graph with minimum out-degree 4 has a vertex of out-degree exactly 4 whose exact second out-degree is at least 4. Lean 4.36.0 exits 0 (94.96 s first run, 39 s warm rerun), axioms are only propext / Classical.choice / Quot.sound, and the source contains no `sorry`/`admit`. Source SHA256 `2c3df420…cc56e`.
- The final proof uses a short counting route and does not depend on the `SmallFour` classification: some `a∈A` has exactly one internal out-arc, minimum degree forces all three A→B arcs, and at least seven arcs from B reach `U=N⁺(B)\(A∪B)`, so `|U|≥3` and `d⁺⁺(a)≥1+|U|≥4`.
- Literature: Bai–Li–Park, arXiv:2607.18047v2, Theorem 1.4 already proves the stronger complete-matching statement for δ⁺≤4. This Lean result is a formalization of the known theorem's Seymour consequence, not a new mathematical result. The earlier “remains open/not complete” entries above are superseded.
- Evidence: `docs/verification/snc-delta-four-2026-12-09/report.json`, `lean.log` and `verify-rerun.log`; archived source in `docs/research/snc/lean/DeltaFour.lean`.


### Round note: 2026-12-09 (current continuation)

- δ=4 next-step search: exhaustive enumeration found a finite local classification on the four first-neighbours A. The Lean file `SmallFour.lean` proves for every oriented graph on four vertices with no sink that at least two vertices satisfy local d⁺⁺≥d⁺; if exactly two do, both have internal outdegree 1.
- Combining this with the at-most-two missing A→B arcs and minimum-degree consequence `d⁺_A(a) ≥ 1 + missingRow(a)`, a second Lean theorem proves some locally good vertex has all three A→B arcs. Both theorems compile with only standard axioms. This is a local constraint only: outgoing edges from B and their contribution to full second neighbourhoods are not yet controlled, so δ=4 is not complete.
- Latest read-only platform refresh at 2026-12-09 05:15 UTC: #227694 remains merged with accepted exact-head verdict and +8 profile points; `/api/problems.solved` still says false. #227682 remains merged with check success but no linked score or `/api/solved` row. The six open PRs and four competing solved targets are unchanged; run 48228941307 was still in progress and its artifact records #227694 accepted and #227682 in rej/reviewed.
- Ego Browser could not be used because the `ego-browser` command is not installed/on PATH on this machine; browser verification was not performed. The MCP/API observations above are the current evidence.
- New files: `docs/research/snc/lean/SmallFour.lean` and corresponding compile/audit log. Full δ=4 proof, the #227682 credit discrepancy, and final disposition of the six open PRs remain active tasks.


### Cross-platform audit and publication follow-up — 2026-12-09

- Corrected the eight-step-only count to ten current upstream submissions (2 merged, 8 open), including MO #190196 and Erdős #190983. Confirmed credit remains one proof / eight points / zero open roots.
- Cross-platform API snapshot at 08:24 UTC records SNC root kind=known with AkiRA-COM-FP solution; MO finite step unsolved; Erdős finite target already solved by ehsanmok. Research PRs #3/#4 in lean-lehmer-notes remain open.
- Ego full-path CLI succeeded. Profile reads confirm +8 and #227682 No linked proof score; no upgrade/install was performed.
- Current five SNC source hashes match both the main Lean project and successful audit. All 43 archived OpenAI SNC source hashes match the pinned audit. No additional Lean rebuild is needed for these unchanged sources.
- Local public tracking ref was stale: ls-remote showed public/main at 52ad71e while origin/main was 1624c21. After fetching, the actual public history had five historical document commits absent from local history; all substantive remote text was already preserved locally. Both histories are merged without force. Final remote SHA is checked after push and recorded in the workspace publication receipt.
- Next: maintain exact-head platform verdict/credit, consolidate the expanded verification manifest, research one genuinely unsolved and unclaimed exact target, and check literature before continuing the δ=4 strengthening.

### Round note: 2026-12-09 (SNC goal round 20-21 / morning check)

- Platform: #227694 (a087952) is now MERGED and the site reports solved=true, 8 points credited.
  #227682 (a349787) remains merged but the site still reports solved=false (sync lag). Six PRs remain
  open: #227704, #227672, #227679, #227680, #227697, #227709.
- Batch runs resumed: 06:02, 07:47 and 09:17 UTC all completed; the 09:17 run published bv-* verdict
  artifacts.
- SNC: delta=1/2 fully Lean; delta=3 hand proof corrected and Lean partial through the |B|=2 sum bound
  (sum d+(a) <= 9); preprint study and Lean audit complete.


## Target status check — 2026-12-10 15:16 UTC

Five of the eight tracked targets are now marked `ALREADY SOLVED` on the platform,
each by a **merged** PR from another contributor:

| target | solver | merged PR |
| --- | --- | --- |
| oeis-a338019.R1.H2.R1.H1 | @AaronChapman | #230193 |
| oeis-a276717.R1.H2.R1.H1 | @AaronChapman | #230237 |
| oeis-a256119.R1.H2.R1.H1 | @AaronChapman | #229807 |
| oeis-a306225.R1.H2.R1.H1 | @AaronChapman | #229877 |
| Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | @ehsanmok | #120354 |

Our corresponding PRs remain open but cannot earn credit for these superseded
targets. The remaining three tracked targets (oeis-a283875, oeis-a303363,
mo-181683) show no `ALREADY SOLVED` status at this check.
