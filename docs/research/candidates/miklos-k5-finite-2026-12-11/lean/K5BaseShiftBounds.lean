import Mathlib

/-!
Arithmetic fragment for the proposed k=5, order-17 to order-18 rainbow-matching
argument. This file checks only the integer path and matching bounds; it does
not formalize the graph lemmas or establish the base-shift theorem.
-/

namespace MiklosK5

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def lemma51PathLength (ell : ℕ) : ℕ := ceilDiv ((ell - 1) * 17) ell + 2

def lemma51PathLengthGeneral (m ell : ℕ) : ℕ := ceilDiv ((ell - 1) * m) ell + 2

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

theorem base_4k_minus3_path_length (k ell : ℕ) (hk : ell + 1 ≤ k) (hell : 2 ≤ ell) :
    4 * ell - 1 ≤ lemma51PathLengthGeneral (4 * k - 3) ell := by
  unfold lemma51PathLengthGeneral ceilDiv
  let j := ell - 1
  have hj : j + 1 = ell := by dsimp [j]; omega
  have hq : 4 * ell - 3 = 4 * j + 1 := by dsimp [j]; omega
  have hpos : 0 < ell := by omega
  have hcoef : 4 * ell + 1 ≤ 4 * k - 3 := by omega
  have hmul : j * (4 * ell + 1) ≤ j * (4 * k - 3) :=
    Nat.mul_le_mul_left j hcoef
  have hbase : (4 * ell - 3) * ell ≤
      j * (4 * ell + 1) + j := by
    calc
      (4 * ell - 3) * ell = (4 * j + 1) * (j + 1) := by rw [hq, ← hj]
      _ ≤ j * (4 * (j + 1) + 1) + j := by
        have hjpos : 1 ≤ j := by dsimp [j]; omega
        nlinarith [hjpos]
      _ = j * (4 * ell + 1) + j := by rw [hj]
  have hnum : (4 * ell - 3) * ell ≤
      j * (4 * k - 3) + j :=
    hbase.trans (Nat.add_le_add_right hmul j)
  have hdiv : 4 * ell - 3 ≤
      (j * (4 * k - 3) + j) / ell :=
    (Nat.le_div_iff_mul_le hpos).2 hnum
  have hceilEq :
      ((ell - 1) * (4 * k - 3) + ell - 1) / ell =
      (j * (4 * k - 3) + j) / ell := by
    congr 1
    dsimp [j]
    omega
  rw [← hceilEq] at hdiv
  omega

theorem lemma51PathLengthGeneral_mono (m₁ m₂ ell : ℕ) (hell : 1 ≤ ell) (hm : m₁ ≤ m₂) :
    lemma51PathLengthGeneral m₁ ell ≤ lemma51PathLengthGeneral m₂ ell := by
  unfold lemma51PathLengthGeneral ceilDiv
  have hmul : (ell - 1) * m₁ ≤ (ell - 1) * m₂ :=
    Nat.mul_le_mul_left (ell - 1) hm
  have hnum : (ell - 1) * m₁ + ell - 1 ≤ (ell - 1) * m₂ + ell - 1 := by
    calc
      (ell - 1) * m₁ + ell - 1 = (ell - 1) * m₁ + (ell - 1) := by omega
      _ ≤ (ell - 1) * m₂ + (ell - 1) := Nat.add_le_add_right hmul _
      _ = (ell - 1) * m₂ + ell - 1 := by omega
  exact Nat.add_le_add_right (Nat.div_le_div_right hnum) 2

theorem base_large_source_path_length (k ell m : ℕ)
    (hk : ell + 1 ≤ k) (hell : 2 ≤ ell) (hm : 4 * k - 3 ≤ m) :
    4 * ell - 1 ≤ lemma51PathLengthGeneral m ell := by
  exact (base_4k_minus3_path_length k ell hk hell).trans
    (lemma51PathLengthGeneral_mono (4 * k - 3) m ell (by omega) hm)

theorem shortest_rank_threshold (k : ℕ) (hk : 2 ≤ k) :
    3 ≤ 2 * k - 1 := by
  omega

theorem base_4k_minus3_rank_threshold (k i : ℕ)
    (hk : 2 ≤ k) (hi : 0 < i) (hi_lt : i < k - 1) :
    4 * i + 3 ≤ lemma51PathLengthGeneral (4 * k - 3) (i + 1) := by
  have hi_ell : 2 ≤ i + 1 := by omega
  have hi_ell_lt : (i + 1) + 1 ≤ k := by omega
  have h := base_4k_minus3_path_length k (i + 1) hi_ell_lt hi_ell
  omega

theorem large_source_rank_threshold (k i m : ℕ)
    (hk : 2 ≤ k) (hi : 0 < i) (hi_lt : i < k - 1)
    (hm : 4 * k - 3 ≤ m) :
    4 * i + 3 ≤ lemma51PathLengthGeneral m (i + 1) := by
  have hi_ell : 2 ≤ i + 1 := by omega
  have hi_ell_lt : (i + 1) + 1 ≤ k := by omega
  have h := base_large_source_path_length k (i + 1) m hi_ell_lt hi_ell hm
  omega

theorem minimum_path_length_for_greedy (ell L : ℕ)
    (hL : 4 * ell - 1 ≤ L) :
    2 * ell - 1 ≤ (L - 1) / 2 := by
  have hmul : (2 * ell - 1) * 2 ≤ L - 1 := by omega
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2 hmul

theorem false_4k_minus5_numeric_step :
    (14 - 1) / 2 = 6 ∧ 6 < 7 := by omega

theorem proposed_4k_minus5_k5_last_path_bound_is_14 :
    lemma51PathLengthGeneral 15 4 = 14 ∧
    (lemma51PathLengthGeneral 15 4 - 1) / 2 = 6 := by
  norm_num [lemma51PathLengthGeneral, ceilDiv]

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
#print axioms base_4k_minus3_path_length
#print axioms lemma51PathLengthGeneral_mono
#print axioms base_large_source_path_length
#print axioms shortest_rank_threshold
#print axioms base_4k_minus3_rank_threshold
#print axioms large_source_rank_threshold
#print axioms minimum_path_length_for_greedy
#print axioms false_4k_minus5_numeric_step
#print axioms proposed_4k_minus5_k5_last_path_bound_is_14
#print axioms shortest_path_capacity_from_lemma41
#print axioms other_path_capacities_from_lemma51
#print axioms greedy_conflict_thresholds_met

end MiklosK5
