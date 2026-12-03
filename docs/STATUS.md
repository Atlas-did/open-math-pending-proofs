# Status Report (2026-12-03)

## 1. Deliverables and repositories

| path | role | state |
| --- | --- | --- |
| repos/oma-pending-proofs (public) | source of truth for deferred submission | 53 proofs / 1252 points + docs |
| repos/platform-pending-2026-12-03 | staging copy of the same proofs (no git) | 53 files, README + docs synced |
| repos/mo-181683-proof | 25-point step, official tools/check.sh accepted | proof + notes + results |
| repos/lehmer-lean | Lehmer/KPhi/A037225/Omega7/Omega8/A158110 Lean sources | 65 lean files + notes + results |
| repos/lean-lehmer-notes | paper notes; PR #3 (A037225), PR #4 (omega>=8) open | awaiting merge |
| repos/platform-repo/open-math-agents-main | full platform snapshot for scanning + lint workdir | 18,668 reductions / 31,150 statements |
| repos/oma-fork | token + remote config source ONLY | working tree trimmed to .git + proofs/, not a usable clone |
| repos/platform-submit, repos/platform-verify | reserved names | empty, no commits |

oma-fork clarification: it was cloned from Atlas-did/open-math-agents at commit 5cad840 and is
kept only because its .git/config carries the fine-grained token used for pushes. Its checkout
shows thousands of deleted files by design; do not treat it as a repository. Use
platform-repo/open-math-agents-main for any full-tree work.

## 2. Verification matrix

- 53/53 pending proofs: `python -I tools/lint.py` returns ok:true (re-run 2026-12-03).
- Every proof was compiled with `lake env lean` against pinned commit
  9097e2f90e66d2f6244209cb1c07f7120d17ec53 (Lean 4.33.1) and axiom-audited:
  `#print axioms OMA.solution` lists only propext, Classical.choice, Quot.sound.
- mo-181683.R2.H1: official `tools/check.sh` accepted; results recorded in that repo.
- Static scan: no sorry / admit / axiom in pending proofs or Omega7/Omega8 sources.
- TODO: full recompile of all 53 today was not repeated (lint only); online PR status not checked.

## 3. Audit responses (2026-12-03)

- Root README lag: rewritten; now records omega>=8, A037225, A158110 a0..a13, 53 proofs.
- Pending manifest: synced from 29 to 53 entries with points and lint status.
- oma-fork: documented above as token-only.
- Empty repositories labeled as reserved.

## 4. Submission plan (after the platform UI recovers)

1. `cp proofs/<id>.lean <clone>/proofs/`
2. `cd <clone> && tools/oma.sh submit`
   (or open a PR that adds exactly `proofs/<id>.lean`).
3. Record the PR number here.

## 5. Known gaps

- Three private leftover repos (oma-pending-proofs, mo-181683-proof, lehmer-lean) cannot be
  deleted with the current token (needs Administration scope or the web UI).
- Erdos382 gap 9-12 (28 points): attempted 2026-12-03. The interval factorization is known
  (13 factors, all prime factors <= 660683) and the Icc-product rewrite works, but kernel
  evaluation of maxPrimeFac over the 13 factors exceeds 400 s; the factor-based rewrite path
  (maxPrimeFac_mul / maxPrimeFac_pow / Prime.maxPrimeFac_eq_self) is prototyped, not finished.
