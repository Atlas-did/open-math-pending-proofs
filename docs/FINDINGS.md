# Findings / skipped candidates

## 2026-12-04 — Erdos366 weaker H1 appears false

Step `Erdos366.erdos_366.variants.weaker.R1.H1` (17 points, open) states

`∃ n, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n+1)`

where `Nat.Full k n := ∀ p ∈ n.primeFactors, p^k ∣ n`.

Exhaustive check up to 100000 finds **no** pair of consecutive 3-full numbers (two independent
sieve/factorisation checks agree). The comment in the reduction calls it "a finite search that can
be settled by computation", which suggests the intended statement may have been the 2-full
(powerful) version — consecutive powerful pairs do exist, e.g. (8, 9), (288, 289).

Consequence: the step cannot be proven; it can only be refuted. No formalisation was attempted
because the submission format expects a proof of the stated H1.

## 2026-12-04 — skipped: Andrica R2.H1

Reason: witness needs `Nat.nth Nat.Prime`, which is noncomputable; `decide` cannot evaluate it.

## 2026-12-04 — skipped: oeis-a146126 H2-H4

Reason: `a` is `Nat.card` over a function type (finite but huge); no computational route.

## 2026-12-04 — skipped: oeis-a086554 H1

Reason: `T` is defined via `sInf`; no computable evaluation.
