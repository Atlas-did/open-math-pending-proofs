# Platform candidate pools (digest)

Crawled from `/api/problems` on 2026-12-04; each step statement is the frozen proposition shown
by the platform.

## Counts

| pool | unsolved steps | file |
| --- | --- | --- |
| OEIS namespace | 1336 | platform-steps-oeis.json |
| MathOverflow (mo-) | 726 | platform-steps-mo.json |
| total | 2062 | |

## Statement shapes

| category | count | comment |
| --- | --- | --- |
| universal | 774 | mostly research-level |
| bounded-large | 763 | mostly research-level |
| bounded-small | 262 | witness-friendly candidates |
| other | 170 | mostly research-level |
| existential | 93 | mostly research-level |

## Rejected families and reasons

- `0 < a n` on ranges 10^8 / 10^9 / 3^45: not finite checks; kernel enumeration impossible,
  and analytic proofs are research-level.
- Counting-sequence positivity where the defining sum has millions of terms: use technique 4
  instead of kernel evaluation.
- Statements needing `Nat.nth Nat.Prime` or `Nat.primeCounting` at large arguments: kernel
  cannot evaluate them in reasonable time.
- `a n = 1 → n ∈ finite set` (only-if directions): requires global control over an unbounded
  sequence; out of reach.
- Prime existence in intervals of size 10^12..10^18: constructive search infeasible.

## Shortlist for slower rounds

1. `OeisA238568.conjecture_1.R2.H1` — card-of-filter positivity, technique 4 (witness k with
   `n^2 - π(k n)` prime); witnesses computed for n = 2..60.
2. `OeisA160324.conjecture3.R1.H1` — needs equality `a n = k` with n up to 14696; only viable
   with a smarter representation count, not kernel eval.
3. `OeisA230507` siblings — check whether H2 has any finite first segment with the same witness
   structure.
