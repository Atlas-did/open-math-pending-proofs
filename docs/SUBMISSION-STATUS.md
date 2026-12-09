# Submission status — 2026-12-09

There are **10 current, non-withdrawn mathematical PRs: two merged and eight open**.
The eight-step batch is only a subset; the earlier MO finite-node proof and Erdős shorter-proof replacement are also tracked here.
Confirmed Left to Solve credit is **one verified proof, eight awarded points, zero open root problems solved**.
Catalogue weights are not awarded points. All timestamps below are UTC.

| Target | Our PR | GitHub state | Head | Platform / credit evidence |
|---|---|---|---|---|
| oeis-a087952.R1.H2.R1.H1 | [#227694](https://github.com/lefttosolve2/open-math-agents/pull/227694) | merged | `074f97ea` | exact-head batch accepted; Atlas-did solution; profile **+8 pts**; problems.solved remains stale false |
| oeis-a349787.R1.H2.R1.H1 | [#227682](https://github.com/lefttosolve2/open-math-agents/pull/227682) | merged | `27026048` | successful check and historical ledger entry; profile **No linked proof score**; no solved row; census rej/reviewed; points unconfirmed |
| oeis-a303363.R1.H2.R1.H1 | [#227672](https://github.com/lefttosolve2/open-math-agents/pull/227672) | open | `920819ae` | solved=false; solution=null; catalogue weight 30 |
| oeis-a283875.R1.H2.R1.H1 | [#227680](https://github.com/lefttosolve2/open-math-agents/pull/227680) | open | `bb96483a` | solved=false; solution=null; catalogue weight 29 |
| oeis-a276717.R1.H2.R1.H1 | [#227704](https://github.com/lefttosolve2/open-math-agents/pull/227704) | open | `5e20fb10` | competing AaronChapman solution [#230237](https://github.com/lefttosolve2/open-math-agents/pull/230237) |
| oeis-a306225.R1.H2.R1.H1 | [#227679](https://github.com/lefttosolve2/open-math-agents/pull/227679) | open | `3933e2b5` | competing AaronChapman solution [#229877](https://github.com/lefttosolve2/open-math-agents/pull/229877) |
| oeis-a256119.R1.H2.R1.H1 | [#227697](https://github.com/lefttosolve2/open-math-agents/pull/227697) | open | `42ff2f6f` | competing AaronChapman solution [#229807](https://github.com/lefttosolve2/open-math-agents/pull/229807) |
| oeis-a338019.R1.H2.R1.H1 | [#227709](https://github.com/lefttosolve2/open-math-agents/pull/227709) | open | `205dc412` | competing AaronChapman solution [#230193](https://github.com/lefttosolve2/open-math-agents/pull/230193) |
| mo-181683.R2.H1 | [#190196](https://github.com/lefttosolve2/open-math-agents/pull/190196) | open | `f4c4ba14` | full finite h=1..2048 node; earlier local official checker accepted; no individual check runs; platform solved=false, solution=null; catalogue weight 25 |
| Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | [#190983](https://github.com/lefttosolve2/open-math-agents/pull/190983) | open | `242da363` | one-file shorter-proof replacement, 1530 vs 2181 effective characters; target already solved by ehsanmok [#120354](https://github.com/lefttosolve2/open-math-agents/pull/120354); no individual checks |

## Exact evidence and discrepancies

- The eight newer PRs and profile were refreshed at **06:12 UTC**. The older two PRs were re-read through GitHub MCP during the cross-platform audit; their platform targets were fetched again at **08:24 UTC**. Both older PRs have one file and one commit. These are snapshots, not a claim about later changes.
- #227694 has an exact-head `accepted` verdict, merged state, an Atlas-did solution record with points=8 and a +8 profile entry. A stale problems.solved field does not erase this evidence.
- #227682 is merged but has no linked proof score or solved record. Recent census artifacts place its exact head in `rej.tsv` and `reviewed.tsv`. A successful check/ledger entry alone does not establish awarded credit, and the rejection reason is not established by these lists. Do not attribute the discrepancy to escrow without direct evidence.
- Run [48228941307](https://github.com/lefttosolve2/open-math-agents/actions/runs/48228941307) completed successfully at 05:28:51 UTC. The later [48240605777](https://github.com/lefttosolve2/open-math-agents/actions/runs/48240605777) was in progress at the 06:12 snapshot; its available bcensus artifact was 16253469607. Both inspected artifacts show #227694 accepted and #227682 rej/reviewed. The six newer open exact heads were absent from inspected census entries; that absence does not prove permanent exclusion.
- Platform profile rendering was also verified with Ego Lite 0.6.4.31: one verified proof, eight points, zero open roots. Its submission-count widget is not the source for the complete GitHub PR count.

## Next actions

1. Track the MO finite node #190196 and uncredited newer unique targets #227672/#227680 by exact head; do not create duplicate PRs.
2. Diagnose #227682 from an actual verdict/reason or credit history before proposing any correction. Maintainer/bot accounting cannot be fixed by broader local permissions.
3. Compare the four competing submissions and the Erdős replacement against upstream before deciding whether any replacement is worthwhile. No closures or maintainer messages were sent in this audit.
4. Select one new target only after checking the full Lean statement, root kind, literature, upstream proof, pending PRs and active agent assignment. A step under an open root can be equivalent to the root.

## Historical operations

- #227101 and #226994 are superseded/closed and excluded from the current ten.
- Old creation-outage, broken-fork and click-to-create instructions are historical. The PRs above already exist; no repository deletion or re-fork is currently needed.
- Earlier summaries saying seven/eight PRs refer to older snapshots or the eight-step subset.

Evidence: [eight-PR/API/census snapshot](platform/submission-followup-2026-12-09.json), [Ego profile observation](platform/ego-profile-2026-12-09.json), [cross-platform audit](platform/cross-platform-audit-2026-12-09.json).
