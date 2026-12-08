# Platform submission blocker — evidence and recovery plan (2026-12-08)

## Facts

- PR #227101 (`oeis-a276717.R1.H2.R1.H1`) is open with exactly one added file (+6 lines).
- The fork branch `bot2/oeis-a276717-h2r1h1` tip is `5e20fb10` (API and ls-remote agree), whose parent
  is the then-current upstream main `7656699a`.
- The PR API still reports head `f13cfd8` (the previous commit) and `mergeable: null`,
  `mergeable_state: unknown`, hours after the force push and a PR body edit.
- `refs/pull/227101/merge` exists.
- The 11:45Z batch-check run completed; its census does not mention PR 227101 in any file
  (heads.tsv, routes.tsv, recheck.tsv, rej.tsv, reviewed.tsv, done.tsv), and none of the 63 published
  `bv-*` verdict artifacts contains it.
- The older 11:12Z batch run is stuck in the queued state; no newer scheduled run has appeared.
- POST /pulls returns HTTP 500 (repo-level rate limit) for new PRs; /api/pending open-rejections for
  Atlas-did returns 0 entries, so the platform has not registered the PR as pending either.

## Update (21:4x local)

- A brief API window allowed creating PR #227672 for a303363.R1.H2.R1.H1 (head 920819a, one file).
- The next creations returned 500 again, so the window is roughly one PR per long interval.
- Even the new PR has no refs/pull/227672/merge and mergeable=unknown: merge-ref computation is
  broken repo-wide, which is exactly why the batch census exists.

## Interpretation

Two independent GitHub-side failures: (1) stale PR metadata and (2) batch census not picking the PR
up. Neither is a permissions or proof-quality problem: the official verifier passes all eight proofs
against the live snapshot.

## Recovery plan

1. When POST /pulls works again, open PRs for the remaining seven `bot3/` branches (based on current
   main; one file each).
2. Re-check PR #227101's head; if it stays stale, close it and open a fresh PR from the same commit.
3. Wait for a new batch-check census that includes the PRs; then watch for `bv-*` artifacts containing
   the PR numbers.
4. If check-proof still never runs and census keeps skipping, ask the maintainers for a manual workflow
   dispatch on the PR (the only remaining lever).

## Do not

- Re-push or edit the PR repeatedly; that worsens the metadata backlog.
- Open duplicate PRs for the same step.
