# Agoh-Giuga step H2 - status: NOT PROVABLE (open problem), equivalence machine-checked

Target (2026-12-08):

    forall n : Nat, Odd n -> Squarefree n -> 3 <= n.primeFactors.card ->
      (forall p in n.primeFactors, p * (p - 1) | n / p - 1) -> False

Module: OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
(the reduction file exists only in D:/MathResearch/repos/live-reductions/, not in the
pinned platform snapshot; it was staged into the Lean project under OMAReductions/.)

## Result

No proof of the step exists to be found: the step is logically equivalent to the
parent reduction's H3, which the platform reduction file itself calls the

> Open arithmetic core: no composite squarefree integer satisfies both Korselt's
> criterion and Giuga's divisibility condition.

and that core is exactly the non-existence of numbers that are both Giuga and
Carmichael numbers, i.e. the counterexample case of the Agoh-Giuga conjecture
(catalogue entry AgohGiuga.agoh_giuga is category "research open").

Machine-checked statement (file AgohH2.lean, namespace AgohH2):

    theorem target_iff_open_core : Target <-> OpenCore

with

    Target   := OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H2
    OpenCore := OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1.H3

Axiom audit:

    'AgohH2.target_iff_open_core' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AgohH2.carmichael_giuga_of_target_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]

Only the three allowed axioms; no sorry/admit/axiom/native_decide/unsafe in the file.

## Proof of the equivalence (what the Lean file checks)

Step hypotheses -> open core. card >= 3 gives n composite (three distinct prime
factors; a prime n has card 1). From p*(p-1) | n/p - 1:
- p | n/p - 1 (Giuga's divisibility condition);
- p - 1 | n/p - 1, and
  n - 1 = (p-1)*(n/p) + (n/p - 1), so p - 1 | n - 1 (Korselt's criterion).

Open core -> step hypotheses. Given composite, squarefree, Korselt and Giuga:
- Odd: if n were even, take an odd prime factor p (it exists because n is composite
  squarefree, hence not 2 and not a power of 2); p - 1 is even and divides n - 1,
  which is odd - contradiction.
- 3 <= card: card = 1 forces n prime; card = 2 gives n = p*q and Korselt gives
  p - 1 | q - 1 and q - 1 | p - 1, hence p = q - contradiction.
- p*(p-1) | n/p - 1: both p and p - 1 divide n/p - 1, and gcd(p, p-1) = 1, so
  p*(p-1) divides n/p - 1.

## Why this is the open Agoh-Giuga core (mathematics + literature)

For squarefree n, summing i^(n-1) over i < n modulo p | n gives
(n/p) * sum_{a=1}^{p-1} a^(n-1) mod p. The inner sum is 0 unless p - 1 | n - 1,
and is -1 when p - 1 | n - 1. Hence

    n | 1 + sum_{i=1}^{n-1} i^(n-1)   <=>   squarefree n and
        (p - 1 | n - 1 and p | n/p - 1 for every prime p | n).

The right-hand side is exactly the hypothesis bundle of the platform's H3, i.e. the
hypotheses of the step. So the step says: no composite squarefree n is both a Giuga
number (p | n/p - 1) and a Carmichael number (Korselt). Those are exactly the
counterexamples to Giuga's 1950 primality conjecture:

- J. Borwein (2013), computations: "any counterexample to Giuga's 1950 primality
  conjecture must have at least 19,908 decimal digits. Equivalently, any number which
  is both a Giuga and a Carmichael number must have at least 19,908 decimal digits."
  (carmamaths.org/resources/jon/giuga2013.pdf) - existence is open.
- Wikipedia "Giuga number": Giuga number = composite n with p | n/p - 1 for all p | n.
- The platform's own chain: R1 (Agoh's form) reduces to R1.H2 = "no strong Giuga
  number"; R1.H2.R1 reduces that to its H3 (the open arithmetic core above). The
  reduction R1.H2.R1.H3.R1 defines the step as its H2 together with the trivial
  wrapper H1 : H2 -> H3.

Consequently a proof of the step would settle the open core (and, with the already
merged steps and Kellner's equivalence, the Agoh-Giuga conjecture). No such proof can
be produced from the current state of mathematics, and no counterexample can be
searched for either: the known lower bound is 19,908 digits.

## Commands run and output (Lean 4.33.1 + Mathlib v4.33.1)

Working directory: D:/MathResearch/lean/platform-check/formal-conjectures-9097e2f90e66d2f6244209cb1c07f7120d17ec53

1) Staging the reduction chain (module names per platform sanitisation):

    OMAReductions/R_AgohGiuga_agoh_giuga_R1.lean
      <- reductions/AgohGiuga.agoh_giuga.R1.lean
    OMAReductions/R_AgohGiuga_agoh_giuga_R1_H2_R1.lean
      <- reductions/AgohGiuga.agoh_giuga.R1.H2.R1.lean
    OMAReductions/R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.lean
      <- repos/live-reductions/AgohGiuga.agoh_giuga.R1.H2.R1.H3.R1.lean

2) lake build OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1
   exit code 0; tail: "Build completed successfully (8990 jobs)."
   (the only other output is the repository's copyright-header style warning)

3) lake env lean D:/MathResearch/work/agoh-h2/AgohH2.lean
   exit code 0; output:

    'AgohH2.target_iff_open_core' depends on axioms: [propext, Classical.choice, Quot.sound]
    'AgohH2.carmichael_giuga_of_target_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]

Logs: work/agoh-h2/deps-build.log, work/agoh-h2/AgohH2.compile.log.

## Status of the requested deliverable

- The reduction chain compiles in the pinned project (done).
- D:/MathResearch/work/agoh-h2/AgohH2.lean compiles and proves the machine-checked
  equivalence Target <-> OpenCore plus the "already Carmichael + Giuga" unpacking.
- The requested theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1.H2
  does not exist and cannot exist: proving it is proving the open Agoh-Giuga core.
  No target-guard / axiom audit for OMA.solution can be produced.

## Recommendation

Do not submit a proof of this step. If the goal is to attack Agoh-Giuga, the honest
formulation of the remaining task is H3 of R1.H2.R1 (no Carmichael-Giuga number);
the live reduction R1.H2.R1.H3.R1.H2.R1 further splits it by quadratic reciprocity
into 1 mod 4 / 3 mod 4 branches, both still open.
