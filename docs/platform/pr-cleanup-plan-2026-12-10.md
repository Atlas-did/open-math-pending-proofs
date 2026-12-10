# PR cleanup plan — dead targets (2026-12-10)

Five of the eight tracked PRs target problems already solved and merged by
other contributors. They cannot earn credit; closing them reduces noise.

| our PR | target | solved by | merged PR |
| --- | --- | --- | --- |
| #227709 | oeis-a338019.R1.H2.R1.H1 | @AaronChapman | #230193 |
| #227704 | oeis-a276717.R1.H2.R1.H1 | @AaronChapman | #230237 |
| #227697 | oeis-a256119.R1.H2.R1.H1 | @AaronChapman | #229807 |
| #227679 | oeis-a306225.R1.H2.R1.H1 | @AaronChapman | #229877 |
| #190983 | Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | @ehsanmok | #120354 |

Keep open (no ALREADY SOLVED banner as of 2026-12-10 15:16 UTC):

- #227680 — oeis-a283875.R1.H2.R1.H1
- #227672 — oeis-a303363.R1.H2.R1.H1
- #190196 — mo-181683.R2.H1

## When github.com is reachable

```
gh pr close 227709 -R lefttosolve2/open-math-agents -c "Target already solved by #230193."
gh pr close 227704 -R lefttosolve2/open-math-agents -c "Target already solved by #230237."
gh pr close 227697 -R lefttosolve2/open-math-agents -c "Target already solved by #229807."
gh pr close 227679 -R lefttosolve2/open-math-agents -c "Target already solved by #229877."
gh pr close 190983 -R lefttosolve2/open-math-agents -c "Target already solved by #120354."
```

Do not close the remaining three until their status changes.
