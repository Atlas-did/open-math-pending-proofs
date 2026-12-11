
# Submission status — 2026-12-11 (PR cleanup 22:20 UTC)

## PR cleanup — 2026-12-11 22:20 UTC

Five tracked PRs targeted problems already solved by other contributors' merged
PRs. They were closed with a comment; no platform action was taken:

| closed PR | target | solved by |
| --- | --- | --- |
| #227709 | oeis-a338019.R1.H2.R1.H1 | #230193 |
| #227704 | oeis-a276717.R1.H2.R1.H1 | #230237 |
| #227697 | oeis-a256119.R1.H2.R1.H1 | #229807 |
| #227679 | oeis-a306225.R1.H2.R1.H1 | #229877 |
| #190983 | Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | #120354 |

Three live PRs remain open, all at unchanged heads with no checks or verdict:
#227680 (oeis-a283875), #227672 (oeis-a303363), #190196 (mo-181683).
Confirmed platform credit is unchanged: **one proof, eight points, zero open roots**.

## GitHub and profile refresh — 2026-12-10 14:18 UTC

Read-only GitHub MCP reads confirm all eight tracked PRs remain `open` at the
same exact heads as the 10:42–10:46 UTC snapshot. Every PR has zero check runs
and zero commit statuses (`pending`); no new platform verdict was observed.
The latest available batch census is still #48486955922 (07:41 UTC), so it does
not establish a new accepted/rejected result for these heads. The public Ego
profile read at 14:18 UTC still reports 1 verified proof, 8 points, 0 open roots,
0 statements in review, and 9 linked PRs (7 sent, 2 merged). The SNC problem page
still marks the root as known and credits another contributor; its 72-point
catalog weight is not our score. No account, claim, comment, or PR action was
performed. See [exact-head snapshot](platform/pr-maintenance-2026-12-10-1418.json),
[profile](platform/ego-profile-2026-12-10-1418.json), and
[SNC root page](platform/snc-root-2026-12-10-1418.json).

## GitHub-only refresh — 2026-12-10 10:42–10:46 UTC

The eight tracked PRs were re-read through GitHub MCP. All remain open at the
same exact heads as the 07:41 UTC snapshot. Each has zero individual check runs
and zero commit statuses (`pending`); no new verdict was observed. PR #227680's
first combined-status request returned HTTP 500; an immediate retry returned
`pending` with zero statuses. The 07:41 UTC batch census remains the latest
census. A fresh Ego Browser read-only profile at 10:53 UTC still shows 1 verified
proof, 8 points, 0 open roots and 0 statements in review (9 linked PRs: 7 sent,
2 merged). The profile refresh did not perform any account or PR operation.
[Exact-head refresh snapshot](platform/pr-maintenance-2026-12-10-1042-1046.json).
[Profile snapshot](platform/ego-profile-2026-12-10-1053.json).


## GitHub and census refresh — 2026-12-10 07:41 UTC

All eight tracked open PRs remain open at unchanged exact heads. Each has zero
individual check runs/statuses and combined status `pending`; this means no
individual check result, not failure. The batch workflow #48486955922 completed
successfully at 07:41:45 UTC. Its 07:34 UTC `bcensus` artifact #16373446318
(SHA-256 `65beb595…`) includes #190983's exact head in `done.tsv` and
`recheck.tsv`; the artifact supplies no new `accepted` verdict for that head.
The seven other tracked heads are absent from this census. Absence from one
snapshot is not rejection or permanent exclusion. [Full exact-head and census
snapshot](platform/pr-maintenance-2026-12-10-0741.json).

The profile is still the separate 05:59 UTC observation: one verified proof,
eight points, zero open roots. No later profile read was made.

## GitHub refresh — 2026-12-10 07:23 UTC

All eight tracked open PRs remain open at unchanged exact heads; each has zero
check runs, zero commit statuses, and combined status `pending`. Heads were
checked both before and after the status queries. This is neither acceptance
nor rejection. [Exact-head snapshot](platform/pr-maintenance-2026-12-10-0723.json).
The profile remains the separate 05:59 UTC browser observation below; no new
census artifact or account credit was fetched in this GitHub-only refresh.

## GitHub refresh — 2026-12-10 05:56 UTC

The eight tracked open PRs were independently re-read before and after their
check and combined-status queries. All stayed open at the same exact heads;
each returned zero check runs and zero commit statuses, with combined status
`pending`. This is neither acceptance nor a rejection. [Exact-head evidence](platform/pr-maintenance-2026-12-10.json).
The Ego Browser read-only refresh at 05:59 UTC confirms 1 verified proof / 8 points /
0 open roots / 0 statements in review. The public profile lists 9 linked PRs
(7 sent, 2 merged); GitHub has 8 tracked open and 2 merged mathematical PRs, so
these counts use different scopes. No new census artifact was inspected. See
[profile snapshot](platform/ego-profile-2026-12-10.json). Earlier merged-PR checks
were not refreshed.

## Latest read-only snapshot

At 15:34–15:35 UTC (23:34–23:35 Shanghai), all eight tracked open PRs remained
open at their recorded exact heads. Each had zero check runs and zero commit
statuses; combined status was `pending`. Latest batch-check run 48320840800
completed successfully at 15:25 UTC. Its `bcensus` artifact 16294467708 was
created at 14:14 UTC: #190983's exact head appears in `done.tsv` and `recheck.tsv`;
the seven other tracked heads, including MO H1 #190196, are absent. There is no
new exact-head acceptance for these PRs in that artifact. Batch success and
census absence do not decide an individual proof.

The account totals below remain carried forward from the saved 05:57 UTC
profile: **one verified proof, eight points, zero open roots**. The new GitHub
snapshot does not refresh the profile or the two earlier merged PRs.
Evidence: [eight-head snapshot](platform/pr-maintenance-2026-12-09-evening.json).
No PR was created, closed, or commented on by this maintenance run.

## Earlier full ledger (10:29 UTC; preserved for context)

There are **10 current, non-withdrawn mathematical PRs: two merged and eight open**. Confirmed Left to Solve credit is **one verified proof, eight awarded points, zero open root problems solved**. The latest saved profile snapshot is 05:57 UTC; GitHub PR state and checks were re-read at 10:21 UTC. Catalogue weights below are not awarded points.

| Target | Our PR | GitHub state | Head | Current platform and upstream evidence |
|---|---|---|---|---|
| oeis-a087952.R1.H2.R1.H1 | [#227694](https://github.com/lefttosolve2/open-math-agents/pull/227694) | merged | `074f97ea` | Exact-head `accepted`; Atlas-did solution and profile **+8 pts**. `/api/problems.solved` is stale false. |
| oeis-a349787.R1.H2.R1.H1 | [#227682](https://github.com/lefttosolve2/open-math-agents/pull/227682) | merged | `27026048` | No linked score; exact head in `rej.tsv` / `reviewed.tsv`; profile says **No linked proof score**. Another same-target PR [#231087](https://github.com/lefttosolve2/open-math-agents/pull/231087) is closed without merge (live API check 2026-12-09). Root oeis-a349787 was solved by AndrewG179 (PR #171566, disproof, 29 points, 2026-12-02, /api/solved), This is related context; the recorded evidence does not directly establish the reason our step PR earned no credit. |
| oeis-a303363.R1.H2.R1.H1 | [#227672](https://github.com/lefttosolve2/open-math-agents/pull/227672) | open | `920819ae` | Platform API says `solved=false`, but proof file is on upstream `main`; same-target PRs [#229315](https://github.com/lefttosolve2/open-math-agents/pull/229315) and [#229375](https://github.com/lefttosolve2/open-math-agents/pull/229375) merged. API state is stale. |
| oeis-a283875.R1.H2.R1.H1 | [#227680](https://github.com/lefttosolve2/open-math-agents/pull/227680) | open | `bb96483a` | Platform API says `solved=false`, but proof file is on upstream `main`; same-target PRs [#229828](https://github.com/lefttosolve2/open-math-agents/pull/229828) and [#229888](https://github.com/lefttosolve2/open-math-agents/pull/229888) merged. API state is stale. |
| oeis-a276717.R1.H2.R1.H1 | [#227704](https://github.com/lefttosolve2/open-math-agents/pull/227704) | open | `5e20fb10` | Other solution [#230237](https://github.com/lefttosolve2/open-math-agents/pull/230237) merged; API records AaronChapman, 7 pts. |
| oeis-a306225.R1.H2.R1.H1 | [#227679](https://github.com/lefttosolve2/open-math-agents/pull/227679) | open | `3933e2b5` | Other solution [#229877](https://github.com/lefttosolve2/open-math-agents/pull/229877) merged; API records AaronChapman, 7 pts. |
| oeis-a256119.R1.H2.R1.H1 | [#227697](https://github.com/lefttosolve2/open-math-agents/pull/227697) | open | `42ff2f6f` | Other solution [#229807](https://github.com/lefttosolve2/open-math-agents/pull/229807) merged; API records AaronChapman, 7 pts. |
| oeis-a338019.R1.H2.R1.H1 | [#227709](https://github.com/lefttosolve2/open-math-agents/pull/227709) | open | `205dc412` | Other solution [#230193](https://github.com/lefttosolve2/open-math-agents/pull/230193) merged; API records AaronChapman, 7 pts. |
| mo-181683.R2.H1 | [#190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) | open | `f4c4ba14` | Full finite `1≤h≤2048` node; local official checker accepted, no individual GitHub check runs. Same node also appears in older open batch PR [#188025](https://github.com/lefttosolve2/open-math-agents/pull/188025) (head `08e8ae89`); its description says it passed the reference checker, but it also has no check runs. API remains `solved=false`; upstream proof file is absent. Catalogue weight 25. |
| Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | [#190983](https://github.com/lefttosolve2/open-math-agents/pull/190983) | open | `242da363` | Shorter-proof replacement, 1530 vs 2181 effective characters. Target is solved by [#120354](https://github.com/lefttosolve2/open-math-agents/pull/120354); current census has this head in `done.tsv` and `recheck.tsv`, with no new verdict or credit. |

## Exact evidence and current interpretation

- GitHub MCP `get_file_contents` confirmed all eight OEIS proof files on upstream `main` at commit `510fbee8b839bd50efd56ac047e546a8662ac473`. Six of our open OEIS PRs now have same-target merged PRs; the two platform API flags for #227672 and #227680 have not caught up. A false `solved` API field is not enough to label a target available.
- The latest workflow [48269240967](https://github.com/lefttosolve2/open-math-agents/actions/runs/48269240967) was still `in_progress` at **09:56 UTC**; its last GitHub update was 09:21 UTC. Artifact 16267152533 (SHA-256 `b31c7291…`) lists #190983 under `done.tsv` / `recheck.tsv`, #227694 under `done.tsv`, and #227682 under `rej.tsv` / `reviewed.tsv`. Neither MO H1 head (#190196 or #188025) appears in this census. Absence from one snapshot does not establish permanent exclusion.
- A live GitHub API read at **10:21 UTC** confirmed #190196 and #188025 remain open; each has zero check runs and combined head status `pending` with zero statuses. At 10:29 UTC, workflow #48269240967 was still `in_progress`, last updated at 09:21 UTC. The latest downloaded census (artifact 16267152533, SHA-256 `b31c7291…`, 09:56 UTC) contains neither MO head. Absence from that snapshot does not establish permanent exclusion.
- The latest saved profile page is from 05:57 UTC and still shows one verified proof, eight points and zero open roots. The previous completed workflow [48254969787](https://github.com/lefttosolve2/open-math-agents/actions/runs/48254969787) succeeded as a batch; its census has the same #227694 / #227682 entries. A successful workflow is not itself an accepted verdict for every PR.
- Run [48240605777](https://github.com/lefttosolve2/open-math-agents/actions/runs/48240605777) failed in one of 66 shards (`check (17)`); the run-level failure does not identify one of our proofs as the failing item.
- #227694 retains its exact-head `accepted` verdict, Atlas-did solution record and +8 profile entry. #227682 has no linked score despite being merged; neither the census nor profile establishes the rejection reason. Do not attribute it to escrow without direct evidence.
- The six open OEIS PRs are not currently unclaimed targets: four have other authors’ solved records, and two have proof files on upstream `main` despite stale `solved=false` API fields. The distinct unsolved node in this set is MO H1, but two open PRs target the same file (#190196 and #188025); both currently have zero individual GitHub check runs.
- We independently compiled the proof file from #188025 under the Lean 4.33.1 toolchain; Lean reported only `propext`, `Classical.choice`, and `Quot.sound` for `OMA.solution`. This confirms the local file compiles and its audited theorem has only the standard axioms; it is not an official platform verdict. The official online status remains pending with no check runs.

## Next actions

1. Recheck workflow #48269240967 after its current long-running state changes; the present artifact has no exact MO H1 verdict, and census routing is not acceptance.
2. Keep both MO H1 PRs under observation for now. We fetched the competing file from #188025 (39,023 bytes / 734 lines); its PR description claims reference-checker success, and its file passes current lint, but it has no individual GitHub check run. Our #190196 proof had a local accepted result; neither PR has a current online verdict. No PR was closed and no maintainer was contacted.
3. Four candidate leaves were freshly checked as technically available, but each is a substantial known theorem or analytic input (Alspach cycle decomposition, an Oberwolfach factorization, an Oppermann-type prime interval, or a von Mangoldt interval estimate). None is a responsible “quick” target. The prior candidate list’s unrefreshed `available` flags are now marked stale.
4. Continue the search for one complete node with a tractable proof route; check its exact statement, root kind, literature, upstream file, open PRs and agent assignment before starting. A low point value does not imply an easy proof.

## Historical operations

- #227101 and #226994 are superseded/closed and excluded from the current ten.
- Old creation-outage, broken-fork and click-to-create instructions are historical. The PRs above already exist; no repository deletion or re-fork is currently needed.
- Earlier summaries saying seven/eight PRs refer to older snapshots or the eight-step subset.

Evidence: [eight-PR/API/census snapshot](platform/submission-followup-2026-12-09.json), [Ego profile observation](platform/ego-profile-2026-12-09.json), [cross-platform audit](platform/cross-platform-audit-2026-12-09.json).


## GitHub REST refresh — 2026-12-10 13:40 UTC

Read-only REST check of the eight tracked PRs. All eight are still `open`, and
all eight head SHAs are unchanged from the 10:42–10:46 UTC snapshot:

| PR | state | head (prefix) |
| --- | --- | --- |
| 227709 | open | 205dc41236 |
| 227704 | open | 5e20fb1074 |
| 227697 | open | 42ff2f6f5f |
| 227680 | open | bb96483a5f |
| 227679 | open | 3933e2b557 |
| 227672 | open | 920819aefc |
| 190983 | open | 242da36330 |
| 190196 | open | f4c4ba1407 |

No new verdict. Check runs / commit statuses were not re-queried in this round;
the 10:42 UTC record remains the latest check/status observation.


## GitHub REST refresh — 2026-12-10 15:15 UTC

Read-only REST check. All eight tracked PRs remain `open` with `merged_at = null`;
heads unchanged from the 13:40 UTC refresh:

| PR | state | merged | head |
| --- | --- | --- | --- |
| 227709 | open | no | 205dc412 |
| 227704 | open | no | 5e20fb10 |
| 227697 | open | no | 42ff2f6f |
| 227680 | open | no | bb96483a |
| 227679 | open | no | 3933e2b5 |
| 227672 | open | no | 920819ae |
| 190983 | open | no | 242da363 |
| 190196 | open | no | f4c4ba14 |

No new verdict or merge. Check runs / statuses were not re-queried this round.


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


## Live-target status — 2026-12-10 15:30 UTC

The three targets without an `ALREADY SOLVED` banner were re-read:

| PR | target | head | combined status | statuses |
| --- | --- | --- | --- | --- |
| 227680 | oeis-a283875.R1.H2.R1.H1 | bb96483a | pending | 0 |
| 227672 | oeis-a303363.R1.H2.R1.H1 | 920819ae | pending | 0 |
| 190196 | mo-181683.R2.H1 | f4c4ba14 | pending | 0 |

No verdict yet. The other five tracked targets remain superseded by merged
PRs (see the 15:16 UTC section).


## GitHub-only refresh — 2026-12-10 15:56 UTC

The three non-superseded tracked PRs were re-read. All remain open at the same
exact heads and each combined status is `pending` with zero commit statuses.
Check runs and target banners were not re-queried in this refresh; the latest
banner read remains 15:16 UTC, and the latest profile read remains 14:18 UTC.

| PR | target | state | head | combined status | commit statuses |
| --- | --- | --- | --- | --- | ---: |
| 227680 | oeis-a283875.R1.H2.R1.H1 | open | `bb96483a5fb42c4da500f67414ab2db2456c0971` | pending | 0 |
| 227672 | oeis-a303363.R1.H2.R1.H1 | open | `920819aefc34780978c4b57cf66f80b2eff72f3e` | pending | 0 |
| 190196 | mo-181683.R2.H1 | open | `f4c4ba14074b7dd007b88e51bb708e31f7459745` | pending | 0 |


## GitHub MCP refresh — 2026-12-10 18:25 UTC

Read-only `get`, `get_status`, and `get_check_runs` calls re-read all eight
tracked PRs. **All eight GitHub PRs remain open** at the same exact heads;
each has combined status `pending`, zero commit statuses, and zero check runs.
This GitHub PR state does not mean all eight target steps remain available:
the latest platform target-banner read is still 15:16 UTC and marked five
targets `ALREADY SOLVED` by other merged PRs. Target banners and profile were
not re-read in this refresh. No PR was closed and no submission or account
write was made.

| PR | target | state | exact head | combined | statuses | checks |
| --- | --- | --- | --- | --- | ---: | ---: |
| 227680 | oeis-a283875.R1.H2.R1.H1 | open | `bb96483a5fb42c4da500f67414ab2db2456c0971` | pending | 0 | 0 |
| 227672 | oeis-a303363.R1.H2.R1.H1 | open | `920819aefc34780978c4b57cf66f80b2eff72f3e` | pending | 0 | 0 |
| 190196 | mo-181683.R2.H1 | open | `f4c4ba14074b7dd007b88e51bb708e31f7459745` | pending | 0 | 0 |
| 227709 | oeis-a338019.R1.H2.R1.H1 | open | `205dc4123679a3e8499d04fdbd107cd940d71916` | pending | 0 | 0 |
| 227704 | oeis-a276717.R1.H2.R1.H1 | open | `5e20fb1074da939f546c2d34efdc9d68c2510e5a` | pending | 0 | 0 |
| 227697 | oeis-a256119.R1.H2.R1.H1 | open | `42ff2f6f5f70eba2aab94f7903a9b058335b37ef` | pending | 0 | 0 |
| 227679 | oeis-a306225.R1.H2.R1.H1 | open | `3933e2b557d26642ecfbe193b1c2826a06fc5b9b` | pending | 0 | 0 |
| 190983 | Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | open | `242da3633015f08d65b3d2bd550d33969fb41b94` | pending | 0 | 0 |

Machine-readable receipt: [2026-12-11 Shanghai-time refresh](platform/pr-maintenance-2026-12-11-1825.json).
