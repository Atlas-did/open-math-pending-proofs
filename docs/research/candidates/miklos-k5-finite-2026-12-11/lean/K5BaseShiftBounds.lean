import Mathlib

/-!
Arithmetic fragment for the proposed k=5, order-17 to order-18 rainbow-matching
argument. This file checks only the integer path and matching bounds; it does
not formalize the graph lemmas or establish the base-shift theorem.
-/

namespace MiklosK5

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def lemma51PathLength (ell : ℕ) : ℕ := ceilDiv ((ell - 1) * 17) ell + 2

def pathMatchingLowerBound (length : ℕ) : ℕ := (length + 1) / 2

def avoidingVertexLowerBound (length : ℕ) : ℕ := pathMatchingLowerBound length - 1

theorem lemma51_greedy_bound (k ell : ℕ) (hk : ell + 1 ≤ k) (hell : 2 ≤ ell) :
    ceilDiv ((ell - 1) * (4 * k - 3)) (2 * ell) + 1 ≥ 2 * ell := by
  unfold ceilDiv
  let j := ell - 1
  let q := 2 * ell - 1
  have hj : j + 1 = ell := by dsimp [j]; omega
  have hq : q + 1 = 2 * ell := by dsimp [q]; omega
  have hden : 0 < 2 * ell := by omega
  have hk4 : 4 * ell + 1 ≤ 4 * k - 3 := by omega
  have hmul : j * (4 * ell + 1) ≤ j * (4 * k - 3) :=
    Nat.mul_le_mul_left j hk4
  have hbase : q * (2 * ell) ≤ j * (4 * ell + 1) + q := by
    nlinarith [hj, hq, hell]
  have hnum : q * (2 * ell) ≤ j * (4 * k - 3) + q :=
    hbase.trans (Nat.add_le_add_right hmul q)
  have hquot : q ≤ (j * (4 * k - 3) + q) / (2 * ell) :=
    (Nat.le_div_iff_mul_le hden).2 hnum
  have hfinish : (j * (4 * k - 3) + q) / (2 * ell) + 1 ≥ 2 * ell := by omega
  have hsum : j * (4 * k - 3) + q =
      (ell - 1) * (4 * k - 3) + 2 * ell - 1 := by
    dsimp [j, q]
    omega
  rw [← hsum]
  exact hfinish

theorem lemma51_source17_lengths :
    lemma51PathLength 2 = 11 ∧
    lemma51PathLength 3 = 14 ∧
    lemma51PathLength 4 = 15 := by
  norm_num [lemma51PathLength, ceilDiv]

theorem shortest_path_capacity_from_lemma41 :
    pathMatchingLowerBound 9 = 5 ∧ avoidingVertexLowerBound 9 = 4 := by
  norm_num [pathMatchingLowerBound, avoidingVertexLowerBound]

theorem other_path_capacities_from_lemma51 :
    avoidingVertexLowerBound (lemma51PathLength 2) = 5 ∧
    avoidingVertexLowerBound (lemma51PathLength 3) = 6 ∧
    avoidingVertexLowerBound (lemma51PathLength 4) = 7 := by
  norm_num [avoidingVertexLowerBound, pathMatchingLowerBound,
    lemma51PathLength, ceilDiv]

theorem greedy_conflict_thresholds_met :
    1 ≤ avoidingVertexLowerBound 9 ∧
    3 ≤ avoidingVertexLowerBound (lemma51PathLength 2) ∧
    5 ≤ avoidingVertexLowerBound (lemma51PathLength 3) ∧
    7 ≤ avoidingVertexLowerBound (lemma51PathLength 4) := by
  norm_num [avoidingVertexLowerBound, pathMatchingLowerBound,
    lemma51PathLength, ceilDiv]

#print axioms lemma51_source17_lengths
#print axioms lemma51_greedy_bound
#print axioms shortest_path_capacity_from_lemma41
#print axioms other_path_capacities_from_lemma51
#print axioms greedy_conflict_thresholds_met

end MiklosK5
