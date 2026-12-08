# Lehmer project: local re-verification summary (2026-12-08)

Project: D:/MathResearch/lean/lehmer (Lean 4.36.0 + mathlib v4.36.0)
Method: lake env lean FILE; axiom audit via #print axioms (in-file or thin check module).
Allowed axioms: propext, Classical.choice, Quot.sound.

| file | time | audit result |
| --- | --- | --- |
| LehmerLocalCongruences.lean | 82s | 4 theorems, three-axiom set |
| LehmerResidueCounts.lean | 29s | 3 theorems, three-axiom set |
| OmegaSeven.lean | 63s | seven_le_omega, three-axiom set |
| OmegaEight.lean | 80s | eight_le_omega, three-axiom set |
| A037225Constraints.lean | 38s | 3 declarations, three-axiom set |
| KPhi.lean | 185s | 4 declarations, three-axiom set |
| LehmerExtension.lean | 62s | in-file #print, all clean |
| KPhiSmallOmega.lean | 82s | 3 declarations, clean |
| Lehmer5.lean | 93s | 4 declarations, clean |
| KPhiBoundaryAudit.lean | 28s | audit file, compiles |
| OEIS158110.lean | 30s | 4 lemmas, clean |
| LehmerSmallOmega.lean | 64s | 3 declarations, clean |
| LehmerObstructions.lean | 29s | 3 declarations, clean |
| LehmerResidueThree.lean | ~30s | 4 declarations, clean |
| Lehmer4.lean | 62s | lehmer_four_key/ordered clean; two_mul_ne_sub_one propext+Quot.sound |
| Lehmer2.lean | 32s | 2 declarations, clean |
| LehmerExtensionExamples.lean | 32s | no_extension_fifteen, clean |
| LehmerExtensionProbe.lean | 28s | probe file, compiles |
| KPhiSmallOmegaBundleAudit.lean | 78s | audit file, compiles |
| LehmerLiteratureAudit.lean | 30s | lemma_2_1_counterexample, clean |
| Tamarkin.lean | 29s | 2 declarations, clean |
| Wieferich.lean | 28s | add_pow_modEq_sq, propext only |
| Mcriterion.lean | 29s | compiles (warnings) |
| Structure.lean | 28s | compiles |
| OEIS158110Fourteen.lean | 37s | compiles |
| OEIS158110Recurrence.lean | 29s | compiles |
| Oma.lean | 31s | compiles |
| PlatformAlgebraProbe.lean | 29s | algebra_audit clean |
| LehmerLiteratureProbe.lean | 29s | #check probe, exit 1 expected |
| A037225OmegaEight.lean | 44s | compiles |
| KPhiSmallOmegaAudit.lean | 28s | in-file #print, clean |

Notes: probe files (Probe*.lean) are scratch #check files and are not part of the verification set. Logs for each pass are under results/local-recheck-2026-12-08-*.log in Atlas-did/lehmer-phi-lean.
