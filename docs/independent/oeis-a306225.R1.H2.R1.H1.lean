import OMAReductions.R_oeis_a306225_R1_H2_R1

/-!
# A306225: the finite range 300 < n ≤ 450

The reduction already proves its finite-range hypothesis as H1_holds; this file
records it as the step proof.
-/

theorem OMA.solution : OMA.R_oeis_a306225_R1_H2_R1.H1 :=
  OMA.R_oeis_a306225_R1_H2_R1.H1_holds
