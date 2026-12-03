# Status Report (2026-12-03)

## Deliverables

| path | role | state |
| --- | --- | --- |
| repos/oma-pending-proofs | canonical local source; public remote open-math-pending-proofs | 54 step proofs; catalogue weight 1280 |
| repos/platform-pending-2026-12-03 | staging copy, no Git | matching proofs and release documents |
| repos/mo-181683-proof | separate 25-point finite step | earlier tools/check.sh accepted; outside this batch |
| lean/lehmer | Lean 4.36 research project | 66 root Lean files, including audits and probes |
| repos/lehmer-lean/lean | source archive | matching copies of those 66 sources |
| repos/lean-lehmer-notes | earlier research branches | PR #3 and #4 open, checked via GitHub API on 2026-12-03 |
| repos/platform-repo/open-math-agents-main | full platform snapshot | lint, statements and reductions |
| repos/oma-fork | retained Git configuration | checkout intentionally trimmed, not a usable full clone |
| repos/platform-submit, repos/platform-verify | reserved directories | empty repositories, no commits |

Catalogue weights are not awarded points, novelty claims, or platform acceptance.

## Fresh verification

All **54/54 current proof hashes passed**: 53 in the complete batch audit and one in
the independent Erdős 382 audit. See [verification/latest.json](verification/latest.json)
and [PROOF-INDEX.md](PROOF-INDEX.md) for full hashes, exact targets, exit codes, timings and axioms.
The index generator refuses incomplete, unsuccessful, or stale source coverage.

The checker runs the platform's actual tools/lint.py, compares all imported OMA
source modules against the platform snapshot, builds those modules, then compiles
each proof with the platform's root-qualified target guard and #print axioms OMA.solution.
Only propext, Classical.choice, Quot.sound are allowed. FormalConjectures is pinned
at 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1.
This reproduces the local checks; it is not an online acceptance verdict.

Lehmer evidence: [verification/lehmer-report.json](verification/lehmer-report.json)
and [verification/lehmer-axioms.log](verification/lehmer-axioms.log).
Eleven key declarations passed axiom audits, and all 66 source copies match.
lake build LehmerResearch KPhiUniform passed with A037225OmegaEight included;
see [verification/lehmer-build.log](verification/lehmer-build.log). Existing deprecation,
module-import and unused-tactic warnings remain in older modules.

## Progress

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

## Online state and limits

- The GitHub connector returned a matching upstream path for the Erdős 382 proof at
  commit 758745870260c8ad771ed6e84ecd581d6f545290. Treat the new certificate as an independent
  local completion; do not assume that platform node is available.
- Complete online duplicate checks were not established. Large-tree API reads returned
  HTTP 500/502; raw-file fallback reads returned HTTP 429 or timed out. Recheck current
  main and same-target pending PRs before submitting a platform proof.
- PR #3 and #4 in Atlas-did/lean-lehmer-notes were observed open. No commits or pushes occurred during the audit preparation pass. The user subsequently
  authorized publication; both public release commits are verified in [GITHUB-PUBLICATION.md](GITHUB-PUBLICATION.md).
  No platform PR creation, merges, repository deletion or cache removal were performed.
- The separate mo-181683 proof retains earlier official evidence; it was not recompiled here.
- Private archive repositories and build/download caches remain in place.

See [RELEASE-CHECK.md](RELEASE-CHECK.md) for the local files to review before GitHub submission.

Publication status: [both public repositories pushed and verified](GITHUB-PUBLICATION.md).
