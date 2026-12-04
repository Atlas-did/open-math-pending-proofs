import OMAReductions.R_oeis_a063897_R1
import Mathlib

/-! A063897: for n <= 4, k = 65704 makes k - F_j prime for all Fermat numbers F_j with j <= n. -/

theorem OMA.solution : OMA.R_oeis_a063897_R1.H1 := by
  unfold OMA.R_oeis_a063897_R1.H1
  intro n hn
  interval_cases n
  · refine ⟨65704, ?_⟩
    intro j hj
    interval_cases j <;> (constructor <;> norm_num [OMA.S_oeis_a063897.F])
  · refine ⟨65704, ?_⟩
    intro j hj
    interval_cases j <;> (constructor <;> norm_num [OMA.S_oeis_a063897.F])
  · refine ⟨65704, ?_⟩
    intro j hj
    interval_cases j <;> (constructor <;> norm_num [OMA.S_oeis_a063897.F])
  · refine ⟨65704, ?_⟩
    intro j hj
    interval_cases j <;> (constructor <;> norm_num [OMA.S_oeis_a063897.F])
  · refine ⟨65704, ?_⟩
    intro j hj
    interval_cases j <;> (constructor <;> norm_num [OMA.S_oeis_a063897.F])
