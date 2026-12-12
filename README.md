# Pending Open-Math Proofs

Verified Lean proofs of open step problems from [lefttosolve.com](https://lefttosolve.com),
archived here with verification evidence; submission and credit status are tracked separately.

- Pinned upstream: `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
- 99 archived proof files; historical catalogue weight 2011, not awarded points or first-solve claims.
- Exact target declarations and proof scopes are recorded per file. All 99 files have a passing audit in one of four independent groups: 55 in the unified 2026-12-04 release, 7 in the recent-seven audit, 29 in the remaining-29 audit, and 8 in the 2026-12-08 batch. The merged [99-file index](docs/verification/proofs-99.json) re-checks every current SHA256; a fresh single-run 99-file recompilation is not claimed.
- Confirmed platform credit: **one verified proof, eight awarded points, zero open roots solved**. Read [the cross-platform report](docs/PROGRESS-2026-12-09.md).

## Current work (refreshed 2026-12-12)

- [Miklós `k=5` caterpillar case](docs/research/candidates/miklos-k5-finite-2026-12-11/README.md): all `481,422` legal degree-matrix orbits at the `n=18` conditional base are covered by explicit edge certificates or verified reductions; the paper's Theorem 5.2 then covers all `n≥19`. The result is a certificate-assisted proof of the `k=5` case, not a Lean formalization. Literature priority remains unverified.
- The complete `k=5` audit archive was published as [`fd0516e`](https://github.com/Atlas-did/oma-pending-proofs/commit/fd0516e2daf87a0871f620c0df19ebeaba1bd51d); both remotes were first synchronized at common history-preserving head [`69dee0d`](https://github.com/Atlas-did/oma-pending-proofs/commit/69dee0ddf482bfecca1486701beb094b3e021631). Follow-on publication heads are recorded in [GITHUB-PUBLICATION.md](docs/GITHUB-PUBLICATION.md).
- [Candidate order-`4k−3`→`4k−2` lift](docs/research/candidates/miklos-k5-finite-2026-12-11/LEMMA-CHAIN-AUDIT-2026-12-12.md): the rank-wise path/matching bounds are now Lean-checked for every source order `m≥4k−3`, and the single-edge subdivision of a finite tree is formally shown to remain a tree. The `4k−5` greedy argument fails at k=5, n=15 (capacity 6 versus 7 required). The complete matrix reduction and caterpillar-backbone preservation remain unformalized, so the n=17→18 lift is still a paper-level candidate. No novelty claim is made.
- [Latest PR read at 2026-12-10 18:25 UTC](docs/platform/pr-maintenance-2026-12-11-1825.json): all eight tracked PRs remain open at unchanged heads, with pending combined status and zero status/check-run records. Five underlying targets were previously marked solved by other contributors; GitHub PR state and target availability are distinct. No PR was closed.
- Research archive commits: [`9c8acf1`](https://github.com/Atlas-did/oma-pending-proofs/commit/9c8acf1ab25cc33a08cca7f11705d3c40ba225af) and public mirror [`6cb6982`](https://github.com/Atlas-did/open-math-pending-proofs/commit/6cb698278e16e43ac539622df019c1d4c0aabe04); the n=15-limit note was added in [`190c21c`](https://github.com/Atlas-did/oma-pending-proofs/commit/190c21c8aac1a78dca7f5ec7dcdcb8b7c5edc0b6) and [`b3d9d6b`](https://github.com/Atlas-did/open-math-pending-proofs/commit/b3d9d6bc6fc33890c7685ad778ec573aca752835).

- [Latest read-only platform refresh, 14:18 UTC](docs/platform/pr-maintenance-2026-12-10-1418.json): all eight tracked PRs are still open at unchanged exact heads, with zero check runs and zero commit statuses. The [14:18 profile read](docs/platform/ego-profile-2026-12-10-1418.json) still shows 1 verified proof / 8 points / 0 open roots. The latest census remains the 07:41 artifact; no new verdict or census has been observed.
- [SNC root page refresh, 14:18 UTC](docs/platform/snc-root-2026-12-10-1418.json): the root remains a known literature result, credited to another author; this project has no SNC root solve or points.
- [SNC maintenance note](docs/research/snc/maintenance-2026-12-10.md) records the corrected lecture, Lean audit boundary and next paper-reading task.
- [SNC deletion and pruning audit](docs/research/snc/deletion-audit-2026-12-10.md) spells out the deletion-potential increment, block-count estimates, pruning cost and exact Lean-module mapping.
- This 18-file research snapshot was published to [oma-pending-proofs](https://github.com/Atlas-did/oma-pending-proofs/commit/a1c1edd105339894a5d2ad7e21a2714ce36b61c8) and mirrored to [open-math-pending-proofs](https://github.com/Atlas-did/open-math-pending-proofs/commit/dd21ae9d18f91cf1d4ca5ecee97d38589edc2190) using the GitHub MCP API after Git transport reset.
- The completed deletion/blow-up/pruning audit and refreshed SNC status were published as [9ddc974](https://github.com/Atlas-did/oma-pending-proofs/commit/9ddc97457d1bf969de3c8123234f2b70ecde86cf) and mirrored as [957a0ab](https://github.com/Atlas-did/open-math-pending-proofs/commit/957a0ab44393e42aa622b45c3ff818b442c2f91a).

- [EG degree-three bridge](docs/research/eg/B-BRIDGE-2026-12-10.md): both declarations independently recompiled in 33.403 seconds with standard axioms. [Miklós literature correction](docs/research/candidates/miklos-k2-2026-12-10.md) separates the conditional finite reduction from the unconditional large-n theorem; k=2 is known, and random k=5 samples do not resolve the conjecture.
- EG interfaces: [two-pentagon C8 and conditional 60-vertex counting lemmas](docs/verification/eg-pentagon-c8-2026-12-10/README.md) independently compile with standard axioms. Plane embeddings, Euler's formula itself and the face-intersection bridge remain outside the formalization. Research commit `2e463a9`; no platform solve is claimed.
- [New candidate screening](docs/platform/candidate-screen-2026-12-10/README.md) selected no target. The Sheffield–Xi candidate is withdrawn: an earlier public paper gives the same counterexample and a Lean refutation. See the [CK/Sheffield source audit](docs/research/candidates/CK-Sheffield-review-2026-12-10.md) and [local finite-witness/statement-bridge verification](docs/verification/sheffield-a4-2026-12-10/README.md). CK uses the imported `New.grh` theorem; its full local rebuild remains incomplete.

- SNC: δ=1/2/3 and now δ=4 minimum-outdegree Seymour existence theorems are formalized. `SNC.DeltaFour.delta_four_seymour` handles every finite oriented graph with minimum outdegree exactly four. Its direct counting proof requires no finite classification; Lean 4.36.0 exits 0 with standard axioms only. This is the cardinality consequence of Bai--Li--Park, arXiv:2607.18047v2, Theorem 1.4; the stronger matching conclusion is not formalized here. [Completion and exact compiler receipt](docs/research/snc/DELTA4-COMPLETION.md).
- The OpenAI SNC proof's pruning step now has a separate [matching–rank audit](docs/research/snc/matching-rank-pruning-2026-12-10.md), clarifying the minimum-conflict matching exchange, simultaneous coefficient choice despite shared variables, and the kernel-dimension bound. This is a review of the pinned known proof, not a new theorem.
- [SNC sources and lecture](docs/research/snc/README.md); [δ=1–4 and finite-configuration audit](docs/verification/snc-2026-12-09/report.json).
- OpenAI’s exact 43-file SNC proof independently built at pinned Lean 4.34.1 / Mathlib d13f23b; main theorem axioms are standard only. [Source/build instructions](docs/research/snc/openai-lean/README.md); [report](docs/verification/openai-snc-adc7f124/report.json).
- Platform: the 15:16 UTC banner read found five tracked targets superseded by others' merged PRs; a 15:56 UTC GitHub read found the other three PRs still open at unchanged heads, with `pending` combined status and zero commit statuses. Target banners and checks were not re-read at 15:56. The latest profile read (14:18 UTC) shows one verified proof / eight points / zero open roots. See [submission status](docs/SUBMISSION-STATUS.md) for timestamp and scope distinctions.
- The SNC platform root is `known` and has another author's solution. Our SNC work is independent study/formalization and reproduction, not a new platform root solve.
- EG side question D002 is a finite search over **3-connected cubic planar graphs avoiding C4, C8 and C16**. It found zero hits at every even order 4–34: 8,603,394,379 isomorphism classes in total, including 977,526,957 at n=32 and 7,475,907,149 at n=34. The n=32 total has a shard-sum cross-audit, not a second full replay; n=34 is a complete 256-shard run verified shard by shard, and its class count matches OEIS A000109. The C4/C8-free subclass counts are 1, 0, 8, 2, 13 and 83 at n=24, 26, 28, 30, 32 and 34; all contain C16. The 104- and 168-vertex records also contain C32 and C64, so they are not Erdős–Gyárfás counterexamples. Orders 36–102 and non-3-connected graphs remain unsearched, so 104 stays an upper bound, not a proven minimum. [Scope and audit receipts](docs/research/discoveries/D002-eg-104-boundary.md).
- Lehmer discovery D007: a checked counterexample refutes arXiv:2106.11781v1, Lemma 2.1 as stated (`C₂×C₂×C₅`, n=5); it does not refute the paper's main theorem. The exact Sylow-bound error and Lean 4.36 certificate are archived in [the audit](docs/research/discoveries/D007-norman-lemma-counterexample.md).
- [Current per-PR status](docs/SUBMISSION-STATUS.md).
- Erdős–Gyárfás: [independent graph and source-scope audit](docs/research/erdos-gyarfas-audit/README.md), including a Lean 4.36.0 C60 `no_C8` certificate, four-graph DFS replay, the corrected Theorem 3.7 bound, and limitations of the planar manuscript's formalization. These are research reproductions, not additional platform credit.
- The EG audit also records the hand argument that a C8-free fullerene has at least 60 vertices. Its planar-topology dependencies and the uniqueness of the 60-vertex case are not formalized here.
- Existing de Vallibus 104 certificate freshly compiled: 46.305 seconds, exit 0, ten standard-axiom outputs; [exact source, memory measurements and scope](docs/verification/eg-devallibus104-2026-12-09/README.md). The 168-vertex C16 [feasibility probe](docs/verification/eg-168-feasibility-2026-12-09/README.md) covers only a root-zero Boolean Lean computation, not a completed graph theorem.

## Merged upstream

- oeis-a087952.R1.H2.R1.H1 — PR #227694; accepted and credited 8 points.
- oeis-a349787.R1.H2.R1.H1 — PR #227682 (2026-12-08, merge commit 8769826); linked score unconfirmed.

## Eight-step batch, 2026-12-08

| step | points | idea |
| --- | --- | --- |
| `oeis-a087952.R1.H2.R1.H1` | 8 | finite range, reduction's H1_holds |
| `oeis-a256119.R1.H2.R1.H1` | 7 | finite range, reduction's H1_holds |
| `oeis-a276717.R1.H2.R1.H1` | 7 | finite range, reduction's H1_holds |
| `oeis-a283875.R1.H2.R1.H1` | 29 | finite range, reduction's H1_holds |
| `oeis-a303363.R1.H2.R1.H1` | 30 | finite range, reduction's H1_holds |
| `oeis-a306225.R1.H2.R1.H1` | 7 | finite range, reduction's H1_holds |
| `oeis-a338019.R1.H2.R1.H1` | 7 | finite range, reduction's H1_holds |
| `oeis-a349787.R1.H2.R1.H1` | 29 | finite range, reduction's H1_holds |

See `docs/VERIFIED-2026-12-08-eight-steps.md`; official verifier passes all 8 with the live snapshot.

## Docs

- docs/STATUS.md — repository map, verification matrix, audit responses
- docs/PROOF-INDEX.md — per-proof sha256 and lint status
- docs/FINDINGS.md — false/skipped steps
- docs/teaching-isp/ — self-contained ISP course (lessons, worksheet, FAQ, Lean index)

| step | points | idea |
| --- | --- | --- |
| `arxiv-2511.05603.R1.H1` | 30 | two primes between n^2 and (n+1)^2, n<=100 |
| `arxiv-2512.22413.R1.H1` | 30 | Sierpinski H1, n<=60 |
| `arxiv-2602.08286.R1.H1` | 30 | Sun x^2+ny^2, n<=100 |
| `Buchi.buchi_problem_M5.R1.H2.R1.H3` | 8 | finite check on the smallest normalized half-drop |
| `Erdos382.erdos_382.parts.ii.R1.H2.R1.H1` | 28 | gaps 9..12: prime-factor certificates on [436502026483,436502026495] |
| `Erdos853.erdos_853.parts.i.R1.H2.R1.H1` | 57 | prime gaps 74..106, explicit witnesses |
| `mo-258197.R1.H1` | 22 | rows 2..100 of the odd-number triangle contain two primes (explicit witnesses) |
| `mo-450771.R1.H1` | 22 | n! + 1 triangular only for n = 2 (n <= 100) |
| `mse-1348354.R1.H1` | 18 | n! + 1 square only for n = 4, 5, 7 (n <= 150) |
| `oeis-a005563.R1.H1` | 15 | n^2 = k! + 1 for k <= 7 only at (5,4),(11,5),(71,7) |
| `oeis-a005843.R2.H1` | 29 | Goldbach for 2n, 3<=n<=51 |
| `oeis-a007491.R1.H1` | 35 | prime between n^2 and (n+1)^2, n<=100 |
| `oeis-a007491.R2.H2` | 17 | Legendre gap n^2..(n+1)^2 for n <= 100 (explicit prime) |
| `oeis-a008621.R1.H1` | 17 | primes in (n(n-1), n^2) and (n^2, n(n+1)) for 2 <= n <= 300 |
| `oeis-a022552.R1.H1` | 16 | n <= 500 as x^2+y^2+z^3 or +2 (explicit witnesses) |
| `oeis-a032448.R1.H1` | 16 | prime p <= 300: explicit prime q <= p^2-1 with p | q+1 |
| `oeis-a059965.R1.H1` | 24 | three primes sum to n, n<=250 |
| `oeis-a062251.R1.H1` | 32 | primes p,q with p+1 = n(q+1) |
| `oeis-a063793.R1.H1` | 16 | prime gaps p+1 for odd primes p<=100 |
| `oeis-a063897.R1.H1` | 20 | k = 65704 has prime k - F_j for Fermat numbers j <= 4 |
| `oeis-a065382.R1.H1` | 32 | prime between consecutive triangular numbers |
| `oeis-a069160.R1.H1` | 24 | prime between n^2 and (n+1)^2, n<=300 |
| `oeis-a073316.R1.H1` | 25 | d with 2j+d and 2n+d prime, n<=25 |
| `oeis-a077391.R1.H1` | 10 | a(1), a(2) nonzero: finite search by decide |
| `oeis-a077510.R1.H1` | 32 | next prime within pi(k) after k |
| `oeis-a078611.R1.H1` | 12 | prime p in (3,500]: k with p-k and p+k prime |
| `oeis-a083382.R1.H2.R1.H1` | 22 | prime in (row*n, (row+1)*n], n<=60 |
| `oeis-a083396.R1.H1` | 16 | for k <= 150 an n with n and n+2k brilliant (explicit factorisations) |
| `oeis-a083414.R1.H1` | 16 | i*n+k prime for coprime k, n<=30 |
| `oeis-a087811.R1.H1` | 26 | primes in (n(n-1),n^2) and (n^2,n(n+1)), n<=200 |
| `oeis-a087952.R1.H1` | 32 | prime = 1 mod n in (n^2, 2n^2) |
| `oeis-a088910.R1.H1` | 16 | n <= 100 as signed sum of at most 5 distinct prime squares |
| `oeis-a090530.R1.H1` | 16 | prime p <= 300: explicit multiple k with k-1, k+1 prime |
| `oeis-a092950.R1.H1` | 32 | alternating-sum prime reached, n<=300 |
| `oeis-a095017.R1.H1` | 16 | twin primes in (2^n, 2^(n+1)], n<=24 |
| `oeis-a099501.R1.H1` | 32 | subset with product twice a square, n<=30 |
| `oeis-a100801.R1.H1` | 12 | digit-sum iteration reaches a multiple of n for n <= 200 |
| `oeis-a101183.R1.H1` | 16 | single digits: f(n)=2n |
| `oeis-a103274.R1.H1` | 32 | prime p<=400 is 2q+r |
| `oeis-a108068.R1.H1` | 24 | a(720)=6 via factorial bound, so 6 is in the range |
| `oeis-a133411.R1.H1` | 32 | b(1) = a(1): both first terms are definitionally 1 |
| `oeis-a154257.R1.H1` | 30 | n<=300: p + fib s + fib t |
| `oeis-a154258.R1.H1` | 30 | n<=300: p + fib s + fib t^2 |
| `oeis-a154285.R1.H1` | 30 | n<=300: p + lucas s + lucas t |
| `oeis-a154940.R1.H1` | 30 | p + Lucas + Catalan, n<=300 |
| `oeis-a155860.R1.H1` | 36 | odd m<=300: p+2^x+3*2^y |
| `oeis-a155904.R1.H1` | 18 | odd m <= 500 as p + 2^x + 5*2^y (explicit witnesses) |
| `oeis-a159802.R1.H1` | 14 | prime in [4m^2+1, (2m+1)^2-2m) for 1 <= m <= 500 |
| `oeis-a182049.R1.H1` | 29 | 41! omits digit 9 |
| `oeis-a188861.R1.H1` | 24 | n=1: all 16 arrays avoid the pattern |
| `oeis-a204844.R1.H1` | 29 | 999331 circular but not absolute |
| `oeis-a205321.R1.H1` | 14 | twin primes (2^n+k)2^n +-1 |
| `oeis-a212487.R1.H1` | 29 | twin primes (5^n+k)5^n +-1 |
| `oeis-a212488.R1.H1` | 14 | twin primes (5^n-k)5^n +-1 |
| `oeis-a213883.R1.H1` | 14 | primes (10^k-j)10^n - 1 |
| `oeis-a214495.R1.H1` | 14 | twin primes (3^n-k)3^n +-1 |
| `oeis-a214496.R1.H1` | 14 | twin primes (3^n+k)3^n +-1 |
| `oeis-a214498.R1.H1` | 14 | twin primes (3^n+k)2^n +-1 |
| `oeis-a216539.R1.H1` | 19 | 37 has no 3-term prime AP |
| `oeis-a224794.R1.H1` | 14 | odd non-cubes m <= 300 are 2p - q^3 (explicit primes) |
| `oeis-a228144.R1.H1` | 14 | primes j*10^k + m*10^n - 1 |
| `oeis-a228428.R1.H1` | 14 | n <= 300 as x+y with p(99,x)+p(100,y) prime |
| `oeis-a228429.R1.H1` | 14 | n <= 300 as x+y with p(39,x)+p(40,y) prime |
| `oeis-a230140.R1.H1` | 14 | n in (2,200] as x+y+z with 6x-1, 6y-1, 6z-1 in A230138 |
| `oeis-a230223.R1.H1` | 14 | even n in (35,300] as four-term sums of A230223 terms |
| `oeis-a232186.R1.H1` | 14 | n=p+q and p^3+nq^2 prime, n<=100 |
| `oeis-a234429.R1.H1.R1.H1` | 15 | digitSum(p^2)=m, m≡1 mod 9, m<=109 |
| `oeis-a234429.R1.H2.R1.H1` | 15 | m≡4 mod 9, m<=112 |
| `oeis-a234429.R1.H3.R1.H1` | 15 | m≡7 mod 9, m<=115 |
| `oeis-a237710.R1.H1` | 14 | pi(n-p) a square, n<=100 |
| `oeis-a238268.R1.H1` | 14 | n in [4,300] as sum of two numbers of the form p or 2p |
| `oeis-a240130.R1.H1` | 15 | prime p <= 500: explicit k with p^2 + k^2 prime |
| `oeis-a240232.R1.H1` | 23 | prime p <= 300: explicit a with p+a and p+a^2 prime |
| `oeis-a240708.R1.H1` | 11 | 2n for 3 <= n <= 300 as sum of two A240699 terms |
| `oeis-a240712.R1.H1` | 11 | 2n for 4 < n <= 300 as sum of two A240710 terms |
| `oeis-a241535.R1.H1` | 14 | even semiprimes 22 < n <= 600 are sums of two semiprimes |
| `oeis-a243374.R1.H1` | 14 | n <= 200 ending in 1,3,7,9: k with both concatenations prime |
| `oeis-a258173.R1.H1` | 15 | empty walk weight 1 |
| `oeis-a261176.R1.H1` | 12 | Delacorte layouts for n<=6 |
| `oeis-a279040.R1.H1` | 22 | 503222=2*251611, least Goldbach prime 523 |
| `oeis-a307542.R1.H1` | 14 | 63274 = 293 + 62981 |
| `oeis-a316141.R1.H1` | 14 | n in (3,300] as p + F(k)*L(m) with p an odd prime |
| `oeis-a361930.R1.H1` | 14 | P^4 = p + q^2 + r^3, primes P <= 100 |
| `oeis-a362018.R1.H1` | 29 | 327^2 digits not a subsequence of 2^327 |
| `oeis-a369831.R1.H1` | 16 | 24 first rows give 23 permanents |
| `oeis-a389835.R1.H1` | 29 | wt(Fib 4366)=1611, 1611e>4366 |
| `OeisA120424.conjecture2.R2.H1` | 18 | unit gap at n = 14 witnesses M < 14 |
| `OeisA230507.conjecture_1.R2.H1` | 12 | positivity for n in (2,200] via explicit admissible triples |
| `OeisA237720.conjecture_2.R1.H1` | 28 | prime-count-one indices 6,23,24,111..120 verified by computation |
| `OeisA255916.conjecture_1.R2.H1` | 18 | positivity for n <= 40 |
| `OeisA93818.conjecture.R1.H1` | 28 | harmonic-gcd sequence hits 3,5,7,11,13 (witnesses 7,20,42,77,156) |

## Layout

```
proofs/<step id>.lean     submit as a PR adding this exact path
VERIFICATION.md           lint output for every file
```

## Submit later

```
cp proofs/<id>.lean <open-math-agents clone>/proofs/
cd <clone> && tools/oma.sh submit
```
