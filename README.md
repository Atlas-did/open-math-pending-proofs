# Pending Open-Math Proofs

54 local Lean step proofs from lefttosolve.com; catalogue weight 1280.
Weights are not awarded points, originality claims, or platform acceptance.

All current proof hashes passed a fresh local release audit: the platform linter,
Lean 4.33.1 compilation, the root-qualified target guard, and an axiom audit within
propext, Classical.choice, Quot.sound. FormalConjectures is pinned at
9097e2f90e66d2f6244209cb1c07f7120d17ec53.

The added Erdős 382 certificate proves gaps 9–12 using explicit factorizations;
the gap ≥13 statement remains open. An upstream matching proof path was reported,
so do not treat this local completion as a newly available platform node.

## Review and reproduce

- [Verification and commands](VERIFICATION.md)
- [Per-proof index with SHA256](docs/PROOF-INDEX.md)
- [Machine-readable audit](docs/verification/latest.json)
- [Workspace documentation hub](docs/INDEX.md)
- [Submission review notes](docs/RELEASE-CHECK.md)
- [Verified GitHub publication](docs/GITHUB-PUBLICATION.md)
- [Metadata manifest](proofs.json)

tools/verify_proofs.py checks the actual proof files against an existing local
platform snapshot and prepared pinned Lean checkout. tools/refresh_docs.py only
generates a verified index if all current proof hashes have successful evidence.
No network writes or Git operations are performed by these tools.

## Proofs

| step | catalogue weight | idea |
| --- | --- | --- |
| `Erdos382.erdos_382.parts.ii.R1.H2.R1.H1` | 28 | gaps 9..12: prime-factor certificates on [436502026483,436502026495] |
| `Erdos853.erdos_853.parts.i.R1.H2.R1.H1` | 57 | prime gaps 74..106, explicit witnesses |
| `arxiv-2511.05603.R1.H1` | 30 | two primes between n^2 and (n+1)^2, n<=100 |
| `arxiv-2512.22413.R1.H1` | 30 | Sierpinski H1, n<=60 |
| `arxiv-2602.08286.R1.H1` | 30 | Sun x^2+ny^2, n<=100 |
| `oeis-a005843.R2.H1` | 29 | Goldbach for 2n, 3<=n<=51 |
| `oeis-a007491.R1.H1` | 35 | prime between n^2 and (n+1)^2, n<=100 |
| `oeis-a059965.R1.H1` | 24 | three primes sum to n, n<=250 |
| `oeis-a062251.R1.H1` | 32 | primes p,q with p+1 = n(q+1) |
| `oeis-a063793.R1.H1` | 16 | prime gaps p+1 for odd primes p<=100 |
| `oeis-a065382.R1.H1` | 32 | prime between consecutive triangular numbers |
| `oeis-a069160.R1.H1` | 24 | prime between n^2 and (n+1)^2, n<=300 |
| `oeis-a073316.R1.H1` | 25 | d with 2j+d and 2n+d prime, n<=25 |
| `oeis-a077510.R1.H1` | 32 | next prime within pi(k) after k |
| `oeis-a083382.R1.H2.R1.H1` | 22 | prime in (row*n, (row+1)*n], n<=60 |
| `oeis-a083414.R1.H1` | 16 | i*n+k prime for coprime k, n<=30 |
| `oeis-a087811.R1.H1` | 26 | primes in (n(n-1),n^2) and (n^2,n(n+1)), n<=200 |
| `oeis-a087952.R1.H1` | 32 | prime = 1 mod n in (n^2, 2n^2) |
| `oeis-a092950.R1.H1` | 32 | alternating-sum prime reached, n<=300 |
| `oeis-a095017.R1.H1` | 16 | twin primes in (2^n, 2^(n+1)], n<=24 |
| `oeis-a099501.R1.H1` | 32 | subset with product twice a square, n<=30 |
| `oeis-a101183.R1.H1` | 16 | single digits: f(n)=2n |
| `oeis-a103274.R1.H1` | 32 | prime p<=400 is 2q+r |
| `oeis-a108068.R1.H1` | 24 | a(720)=6 via factorial bound, so 6 is in the range |
| `oeis-a154257.R1.H1` | 30 | n<=300: p + fib s + fib t |
| `oeis-a154258.R1.H1` | 30 | n<=300: p + fib s + fib t^2 |
| `oeis-a154285.R1.H1` | 30 | n<=300: p + lucas s + lucas t |
| `oeis-a154940.R1.H1` | 30 | p + Lucas + Catalan, n<=300 |
| `oeis-a155860.R1.H1` | 36 | odd m<=300: p+2^x+3*2^y |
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
| `oeis-a228144.R1.H1` | 14 | primes j*10^k + m*10^n - 1 |
| `oeis-a232186.R1.H1` | 14 | n=p+q and p^3+nq^2 prime, n<=100 |
| `oeis-a234429.R1.H1.R1.H1` | 15 | digitSum(p^2)=m, m≡1 mod 9, m<=109 |
| `oeis-a234429.R1.H2.R1.H1` | 15 | m≡4 mod 9, m<=112 |
| `oeis-a234429.R1.H3.R1.H1` | 15 | m≡7 mod 9, m<=115 |
| `oeis-a237710.R1.H1` | 14 | pi(n-p) a square, n<=100 |
| `oeis-a258173.R1.H1` | 15 | empty walk weight 1 |
| `oeis-a261176.R1.H1` | 12 | Delacorte layouts for n<=6 |
| `oeis-a279040.R1.H1` | 22 | 503222=2*251611, least Goldbach prime 523 |
| `oeis-a307542.R1.H1` | 14 | 63274 = 293 + 62981 |
| `oeis-a361930.R1.H1` | 14 | P^4 = p + q^2 + r^3, primes P <= 100 |
| `oeis-a362018.R1.H1` | 29 | 327^2 digits not a subsequence of 2^327 |
| `oeis-a369831.R1.H1` | 16 | 24 first rows give 23 permanents |
| `oeis-a389835.R1.H1` | 29 | wt(Fib 4366)=1611, 1611e>4366 |

## Platform submission

This repository is a local proof archive. Before filing a platform PR, check the
current upstream proof path, same-target pending PRs and platform state. Full online
duplicate checks were not completed because of API errors, timeouts and rate limits.
The separate mo-181683 proof is not part of this batch.

Current follow-up: [platform screening and incomplete submission](docs/PLATFORM-SUBMISSIONS.md), [A158110 recurrence and a14](docs/A158110-RECURRENCE.md). The archive is not a list of 54 newly available platform solves.

The owner is publishing personal work now and deferring official platform submission. [The complete mathematical research archive](https://github.com/Atlas-did/lehmer-phi-lean/tree/main/archive) includes the remaining notes, historical package and process experiments.
