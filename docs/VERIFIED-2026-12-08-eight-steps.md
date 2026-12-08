# Eight-step verification, 2026-12-08

Command:

    python tools/verify_proofs.py \
        --platform <snapshot 2026-12-08> \
        --lean-project <pinned formal-conjectures 9097e2f> \
        --output <dir> \
        --only oeis-a276717.R1.H2.R1.H1.lean ... (8 files)

Result: "Lint passed for 8 proofs; building 8 imports", then:

| proof | time |
| --- | --- |
| oeis-a087952.R1.H2.R1.H1.lean | 78.8s |
| oeis-a256119.R1.H2.R1.H1.lean | 79.2s |
| oeis-a283875.R1.H2.R1.H1.lean | 34.8s |
| oeis-a276717.R1.H2.R1.H1.lean | 35.6s |
| oeis-a306225.R1.H2.R1.H1.lean | 34.8s |
| oeis-a303363.R1.H2.R1.H1.lean | 35.7s |
| oeis-a338019.R1.H2.R1.H1.lean | 35.1s |
| oeis-a349787.R1.H2.R1.H1.lean | 35.0s |

All OK. The verifier's checks: platform lint, exact target guard, axioms within
{propext, Classical.choice, Quot.sound}, pinned upstream commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Point values from the site API: 7+7+29+30+7+29+8+7 = 124.
