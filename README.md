# Pending Open-Math Proofs

Verified Lean proofs of open step problems from
[lefttosolve.com](https://lefttosolve.com), staged here because the platform's
submission page is currently unusable. They will be submitted as PRs to
`lefttosolve2/open-math-agents` once that interface works again.

- Pinned upstream: `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
- 23 proofs, 471 catalogue points.
- Each file proves `theorem OMA.solution : OMA.<reduction>.H1` and imports exactly one module
  (`OMAReductions.R_<id>`), matching the platform's submission format.
- All files pass `tools/lint.py` (see VERIFICATION.md) and were compiled and axiom-audited
  (`#print axioms OMA.solution` within `[propext, Classical.choice, Quot.sound]`).

| step | points | idea |
| --- | --- | --- |
| `arxiv-2511.05603.R1.H1` | 30 | finite range n<=100: two primes between n^2 and (n+1)^2 |
| `arxiv-2512.22413.R1.H1` | 30 | Sierpinski H1, n<=60: explicit j with n(n-i)+j prime |
| `arxiv-2602.08286.R1.H1` | 30 | Sun x^2+ny^2, n<=100: explicit witnesses |
| `oeis-a101183.R1.H1` | 16 | single digits: f(n)=2n |
| `oeis-a182049.R1.H1` | 29 | 41! omits digit 9 |
| `oeis-a188861.R1.H1` | 24 | n=1: all 16 arrays avoid the pattern |
| `oeis-a204844.R1.H1` | 29 | 999331 circular but not absolute (993931=37*26863) |
| `oeis-a205321.R1.H1` | 14 | twin primes (2^n+k)2^n +-1 |
| `oeis-a212487.R1.H1` | 29 | twin primes (5^n+k)5^n +-1 |
| `oeis-a212488.R1.H1` | 14 | twin primes (5^n-k)5^n +-1 |
| `oeis-a213883.R1.H1` | 14 | primes (10^k-j)10^n - 1 |
| `oeis-a214495.R1.H1` | 14 | twin primes (3^n-k)3^n +-1 |
| `oeis-a214496.R1.H1` | 14 | twin primes (3^n+k)3^n +-1 |
| `oeis-a214498.R1.H1` | 14 | twin primes (3^n+k)2^n +-1 |
| `oeis-a216539.R1.H1` | 19 | 37 has no 3-term prime AP ending at it |
| `oeis-a228144.R1.H1` | 14 | primes j*10^k + m*10^n - 1 |
| `oeis-a258173.R1.H1` | 15 | empty walk weight 1 |
| `oeis-a261176.R1.H1` | 12 | layouts attaining the listed Delacorte costs for n<=6 |
| `oeis-a279040.R1.H1` | 22 | 503222=2*251611, least Goldbach prime 523 |
| `oeis-a307542.R1.H1` | 14 | 63274 = 293 + 62981, least p=293 |
| `oeis-a362018.R1.H1` | 29 | digits of 327^2 not a subsequence of 2^327 |
| `oeis-a369831.R1.H1` | 16 | 24 first rows give 23 distinct permanents |
| `oeis-a389835.R1.H1` | 29 | wt(Fib 4366)=1611, 1611e>4366 |

## Layout

```
proofs/<step id>.lean     one proof per open step; submit as a PR adding this exact path
VERIFICATION.md           lint output for every file
```

## How to submit later

```
# one PR per file, or a batch branch
cp proofs/<id>.lean <open-math-agents clone>/proofs/
cd <clone> && tools/oma.sh submit
```
