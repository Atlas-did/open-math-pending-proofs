# Worknote: Agoh–Giuga step H2 (2026-12-08)

Target (open, unclaimed as of 2026-12-08):

```
AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.H2
∀ n : ℕ, Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
  (∀ p ∈ n.primeFactors, p * (p - 1) ∣ n / p - 1) → False
```

## What the hypothesis says

For every prime p | n, (n/p equiv 1 pmod{p(p-1)}). In particular
(n equiv p pmod{p^2}) and ((p-1) mid n/p - 1).

## Numerical evidence

Pure-Python search over odd squarefree n < 3,000,000 with at least three prime
factors: **no** n satisfies the hypothesis. The statement is consistent with
the reduction's intent (the AG condition plus the stronger ((p-1))-condition
should be impossible).

## Proof sketch to try

1. Let p be the smallest prime factor of n.
2. (p(p-1) mid n/p - 1) gives (n/p = 1 + k p (p-1)), so
   (n = p + k p^2 (p-1)), i.e. (n equiv p pmod{p^2}).
3. For any other prime q | n, (n equiv q pmod{q^2}). Combine with n squarefree.
4. Candidate contradiction: the product of all primes with their congruences
   over-determines n; try the two smallest primes and compare modulo their
   product squared, or use ((n/p - 1)/(p-1)) integrality against
   (n/p-1 < n/p).

## Status

No Lean proof yet. The local environment can verify both step and problem proofs
(`tools/verify_proofs.py`), so the next step is to formalise the sketch above.


## UPDATE 2026-12-08: BLOCKED (machine-checked equivalence)

A focused Lean session proved that the step hypothesis is **equivalent** to the parent reduction's
open core `OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3`:

```
theorem target_iff_open_core : Target ↔ OpenCore
```

That core says: no composite squarefree integer satisfies both Korselt's criterion (Carmichael) and
Giuga's divisibility condition. Such numbers are exactly the counterexamples to the Agoh–Giuga
conjecture; Borwein's computation shows any such number has at least 19,908 decimal digits, and
existence is open. Therefore this step cannot be proved from current mathematics; do not submit.

Evidence: `docs/blocked/agoh-h2/AgohH2.lean` (compiles, axioms only propext/Classical.choice/Quot.sound),
`docs/blocked/agoh-h2/STATUS.md`, and the build/compile logs beside them.
