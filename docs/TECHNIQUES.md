# Proof techniques used in this repository

Five reusable templates, with exemplars and cost notes. Keep this file in sync with new proofs.

## 1. Bounded enumeration with explicit witnesses

Statement shape: `∀ n, n ≤ K → ∃ x ..., P x` with small K and decidable P.

Tactic: `interval_cases n` then per case `exact ⟨witness, by norm_num, ...⟩`, or `Finset.one_lt_card`
plus explicit members. Watch out: `interval_cases` only generates cases allowed by all bound
hypotheses, so the generated bullets must start at the effective lower bound.

Exemplars: `oeis-a008621.R1.H1`, `mo-258197.R1.H1`, `OeisA237720.conjecture_2.R1.H1`.

## 2. Bracketing (squares / factorials)

Statement shape: `f n = m ^ 2` (or `m!`) over a finite range, where f n is computable.

Tactic: pick J = floor(sqrt(f n)) (or largest j with j! ≤ f n) in JS, then prove
`J^2 < f n < (J+1)^2` by `norm_num` and split `m ≤ J ∨ J+1 ≤ m` with `omega`, closing by
`Nat.pow_le_pow_left` + `linarith` (or `Nat.factorial_le`).

Exemplars: `mse-1348354.R1.H1`, `oeis-a005563.R1.H1`, `mo-450771.R1.H1`.

## 3. decide / decide +kernel

Statement shape: a closed or finite proposition over terms Lean can fully evaluate
(search, digits, gcd, harmonic numbers, ...).

- plain `decide` when the terms reduce definitionally;
- `decide +kernel` when the value is stuck behind `Rat`/quotient machinery
  (e.g. `OeisA93818.a 156 = 13`);
- raise `maxRecDepth` (100000) and sometimes `maxHeartbeats` (8M).

Exemplars: `oeis-a077391.R1.H1`, `OeisA93818.conjecture.R1.H1`, `OeisA255916.conjecture_1.R2.H1`.

## 4. Witness inside a counting sum

Statement shape: `0 < a n` where `a n` is a sum/card of an indicator.

Tactic: do NOT evaluate the sum. Exhibit an index (x, y) satisfying the condition, prove the
indicator equals 1 by `norm_num`, then `Finset.single_le_sum` twice and
`lt_of_lt_of_le` to conclude the sum is positive.

Exemplar: `OeisA230507.conjecture_1.R2.H1` (198 cases, 97 s total).

## 5. Definitional equality and unfold

Statement shape: `f k = g k` where both sides are definitionally the same.
`unfold` both definitions, then `rfl`.

Exemplar: `oeis-a133411.R1.H1`.

## File conventions (enforced by tools/lint.py)

- first line must be exactly `import OMAReductions.R_<id>`, then `import Mathlib`;
- no `sorry`, `native_decide`, custom syntax/macros, non-@[simp] attributes;
- only `maxHeartbeats` / `maxRecDepth` set_options, each with trailing `in`;
- the file must prove `theorem OMA.solution : OMA.<namespace>.H<k>`.
