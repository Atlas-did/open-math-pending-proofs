import OMAReductions.R_oeis_a389835_R1

-- A389835: 4366 is a term, because wt(Fibonacci(4366)) = 1611 and 1611·e > 4366.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a389835_R1.H1 := by
  unfold OMA.R_oeis_a389835_R1.H1 OMA.S_oeis_a389835.S
  constructor
  · norm_num
  · have hwt : OMA.S_oeis_a389835.wt (Nat.fib 4366) = 1611 := by decide
    rw [hwt]
    norm_num
    nlinarith [Real.exp_one_gt_d9]
