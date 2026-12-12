import Mathlib
import MiklosK5.Lemma43ColumnSum

/-!
Arithmetic layer of the Lemma 4.3/4.5 column deletion. The leaf column is
zeroed; a second entry in the special row is lowered by one. This file
starts with the row-sum effect of zeroing a column.
-/

namespace MiklosK5

/-- Sum of row i. -/
def rowSum {k n : ℕ} (D : Fin k → Fin n → ℕ) (i : Fin k) : ℕ :=
  ∑ j, D i j

/-- Zero column j, leaving all other entries unchanged. -/
def zeroColumn {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n) :
    Fin k → Fin n → ℕ :=
  fun i j' => if j' = j then 0 else D i j'

theorem rowSum_zeroColumn {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j : Fin n) (i : Fin k) :
    rowSum (zeroColumn D j) i = rowSum D i - D i j := by
  have hsum : (Finset.univ.sum (fun j' : Fin n => if j' = j then 0 else D i j')) =
      (Finset.univ.erase j).sum (fun j' => D i j') := by
    have hcongr : (Finset.univ.sum (fun j' : Fin n => if j' = j then 0 else D i j')) =
        (Finset.univ.sum (fun j' : Fin n => if j' ≠ j then D i j' else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x = j <;> simp [hx]
    have hfilter : (Finset.univ.sum (fun j' : Fin n => if j' ≠ j then D i j' else 0)) =
        (Finset.univ.filter (fun j' => j' ≠ j)).sum (fun j' => D i j') := by
      rw [← Finset.sum_filter]
    have herase : Finset.univ.filter (fun j' : Fin n => j' ≠ j) = Finset.univ.erase j := by
      ext x
      simp [Finset.mem_filter, Finset.mem_erase]
    rw [hcongr, hfilter, herase]
  have hrow : rowSum D i = (Finset.univ.erase j).sum (fun j' => D i j') + D i j := by
    rw [rowSum]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j)).symm
  change (Finset.univ.sum (fun j' : Fin n => if j' = j then 0 else D i j')) = rowSum D i - D i j
  rw [hsum, hrow, Nat.add_sub_cancel]
#print axioms rowSum_zeroColumn

end MiklosK5
