# Proof Index (2026-12-04)

55 proofs; catalogue weight 1288.
Points are catalogue weights, not awarded points or evidence of platform acceptance.

All current source hashes passed lint, Lean 4.33.1 compilation, the root-qualified target guard,
and an axiom audit limited to `propext`, `Classical.choice`, `Quot.sound`.

Evidence: [verification/latest.json](verification/latest.json).

| step | points | verification | sha256[:12] | idea |
| --- | --- | --- | --- | --- |
| `Buchi.buchi_problem_M5.R1.H2.R1.H3` | 8 | lint + kernel + axioms ok | ca68264fbe37 | c<=6: exhaustive normalized half-drop exclusion; same-target PRs already pending |
| `Erdos382.erdos_382.parts.ii.R1.H2.R1.H1` | 28 | lint + kernel + axioms ok | c4d20d569e13 | gaps 9..12: prime-factor certificates on [436502026483,436502026495] |
| `Erdos853.erdos_853.parts.i.R1.H2.R1.H1` | 57 | lint + kernel + axioms ok | 60cff800a408 | prime gaps 74..106, explicit witnesses |
| `arxiv-2511.05603.R1.H1` | 30 | lint + kernel + axioms ok | 0d888c59d2d8 | two primes between n^2 and (n+1)^2, n<=100 |
| `arxiv-2512.22413.R1.H1` | 30 | lint + kernel + axioms ok | 610e49f49fa2 | Sierpinski H1, n<=60 |
| `arxiv-2602.08286.R1.H1` | 30 | lint + kernel + axioms ok | da5199a07868 | Sun x^2+ny^2, n<=100 |
| `oeis-a005843.R2.H1` | 29 | lint + kernel + axioms ok | 5bb60a5bd890 | Goldbach for 2n, 3<=n<=51 |
| `oeis-a007491.R1.H1` | 35 | lint + kernel + axioms ok | 83650e6835e4 | prime between n^2 and (n+1)^2, n<=100 |
| `oeis-a059965.R1.H1` | 24 | lint + kernel + axioms ok | 79ade4468339 | three primes sum to n, n<=250 |
| `oeis-a062251.R1.H1` | 32 | lint + kernel + axioms ok | 72608c179ac4 | primes p,q with p+1 = n(q+1) |
| `oeis-a063793.R1.H1` | 16 | lint + kernel + axioms ok | e56ca088c7bd | prime gaps p+1 for odd primes p<=100 |
| `oeis-a065382.R1.H1` | 32 | lint + kernel + axioms ok | a4fc84ee9148 | prime between consecutive triangular numbers |
| `oeis-a069160.R1.H1` | 24 | lint + kernel + axioms ok | ad927cbf8858 | prime between n^2 and (n+1)^2, n<=300 |
| `oeis-a073316.R1.H1` | 25 | lint + kernel + axioms ok | 1770206bf61d | d with 2j+d and 2n+d prime, n<=25 |
| `oeis-a077510.R1.H1` | 32 | lint + kernel + axioms ok | a09b8a8a9b4f | next prime within pi(k) after k |
| `oeis-a083382.R1.H2.R1.H1` | 22 | lint + kernel + axioms ok | 87972219bf1e | prime in (row*n, (row+1)*n], n<=60 |
| `oeis-a083414.R1.H1` | 16 | lint + kernel + axioms ok | e115c8304607 | i*n+k prime for coprime k, n<=30 |
| `oeis-a087811.R1.H1` | 26 | lint + kernel + axioms ok | 04969f6e12c8 | primes in (n(n-1),n^2) and (n^2,n(n+1)), n<=200 |
| `oeis-a087952.R1.H1` | 32 | lint + kernel + axioms ok | c581639c181b | prime = 1 mod n in (n^2, 2n^2) |
| `oeis-a092950.R1.H1` | 32 | lint + kernel + axioms ok | 797c05247a2f | alternating-sum prime reached, n<=300 |
| `oeis-a095017.R1.H1` | 16 | lint + kernel + axioms ok | 39b84060be35 | twin primes in (2^n, 2^(n+1)], n<=24 |
| `oeis-a099501.R1.H1` | 32 | lint + kernel + axioms ok | 8c100e8eee10 | subset with product twice a square, n<=30 |
| `oeis-a101183.R1.H1` | 16 | lint + kernel + axioms ok | 6fec63a3597a | single digits: f(n)=2n |
| `oeis-a103274.R1.H1` | 32 | lint + kernel + axioms ok | 10fa1831febe | prime p<=400 is 2q+r |
| `oeis-a108068.R1.H1` | 24 | lint + kernel + axioms ok | d24180319b26 | a(720)=6 via factorial bound, so 6 is in the range |
| `oeis-a154257.R1.H1` | 30 | lint + kernel + axioms ok | c6178e2259a7 | n<=300: p + fib s + fib t |
| `oeis-a154258.R1.H1` | 30 | lint + kernel + axioms ok | 3029d345b156 | n<=300: p + fib s + fib t^2 |
| `oeis-a154285.R1.H1` | 30 | lint + kernel + axioms ok | 6086d0424c84 | n<=300: p + lucas s + lucas t |
| `oeis-a154940.R1.H1` | 30 | lint + kernel + axioms ok | 5d88afbee497 | p + Lucas + Catalan, n<=300 |
| `oeis-a155860.R1.H1` | 36 | lint + kernel + axioms ok | b2c9aa920e0b | odd m<=300: p+2^x+3*2^y |
| `oeis-a182049.R1.H1` | 29 | lint + kernel + axioms ok | 34685a70a4fb | 41! omits digit 9 |
| `oeis-a188861.R1.H1` | 24 | lint + kernel + axioms ok | 591ae8a4fafe | n=1: all 16 arrays avoid the pattern |
| `oeis-a204844.R1.H1` | 29 | lint + kernel + axioms ok | fc0218439a88 | 999331 circular but not absolute |
| `oeis-a205321.R1.H1` | 14 | lint + kernel + axioms ok | 1217a4b8cb86 | twin primes (2^n+k)2^n +-1 |
| `oeis-a212487.R1.H1` | 29 | lint + kernel + axioms ok | a792e0a7a8ed | twin primes (5^n+k)5^n +-1 |
| `oeis-a212488.R1.H1` | 14 | lint + kernel + axioms ok | 2a7b0f882b95 | twin primes (5^n-k)5^n +-1 |
| `oeis-a213883.R1.H1` | 14 | lint + kernel + axioms ok | 009cfb52d50c | primes (10^k-j)10^n - 1 |
| `oeis-a214495.R1.H1` | 14 | lint + kernel + axioms ok | ca1c20029c2e | twin primes (3^n-k)3^n +-1 |
| `oeis-a214496.R1.H1` | 14 | lint + kernel + axioms ok | 0f9b08684302 | twin primes (3^n+k)3^n +-1 |
| `oeis-a214498.R1.H1` | 14 | lint + kernel + axioms ok | eb209849248d | twin primes (3^n+k)2^n +-1 |
| `oeis-a216539.R1.H1` | 19 | lint + kernel + axioms ok | 0f1f3ced571f | 37 has no 3-term prime AP |
| `oeis-a228144.R1.H1` | 14 | lint + kernel + axioms ok | e199b395b5e4 | primes j*10^k + m*10^n - 1 |
| `oeis-a232186.R1.H1` | 14 | lint + kernel + axioms ok | 21975374d041 | n=p+q and p^3+nq^2 prime, n<=100 |
| `oeis-a234429.R1.H1.R1.H1` | 15 | lint + kernel + axioms ok | 8aadd9a5fc20 | digitSum(p^2)=m, m≡1 mod 9, m<=109 |
| `oeis-a234429.R1.H2.R1.H1` | 15 | lint + kernel + axioms ok | 37522d1455a4 | m≡4 mod 9, m<=112 |
| `oeis-a234429.R1.H3.R1.H1` | 15 | lint + kernel + axioms ok | 0cee285018d9 | m≡7 mod 9, m<=115 |
| `oeis-a237710.R1.H1` | 14 | lint + kernel + axioms ok | bc78a340b309 | pi(n-p) a square, n<=100 |
| `oeis-a258173.R1.H1` | 15 | lint + kernel + axioms ok | b1360b4663f7 | empty walk weight 1 |
| `oeis-a261176.R1.H1` | 12 | lint + kernel + axioms ok | 8b68e05f14e5 | Delacorte layouts for n<=6 |
| `oeis-a279040.R1.H1` | 22 | lint + kernel + axioms ok | e47f74a563c1 | 503222=2*251611, least Goldbach prime 523 |
| `oeis-a307542.R1.H1` | 14 | lint + kernel + axioms ok | f160a207f039 | 63274 = 293 + 62981 |
| `oeis-a361930.R1.H1` | 14 | lint + kernel + axioms ok | 9b079d10a469 | P^4 = p + q^2 + r^3, primes P <= 100 |
| `oeis-a362018.R1.H1` | 29 | lint + kernel + axioms ok | 33b8f841c7ef | 327^2 digits not a subsequence of 2^327 |
| `oeis-a369831.R1.H1` | 16 | lint + kernel + axioms ok | dd6b53379aeb | 24 first rows give 23 permanents |
| `oeis-a389835.R1.H1` | 29 | lint + kernel + axioms ok | 7e023bd62c5d | wt(Fib 4366)=1611, 1611e>4366 |

This is a local verification index. Recheck upstream main and pending PRs before platform submission.
