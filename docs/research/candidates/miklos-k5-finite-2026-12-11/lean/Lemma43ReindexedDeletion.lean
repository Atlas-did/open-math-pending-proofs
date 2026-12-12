import Mathlib
import MiklosK5.Lemma43Deletion

/-!
Reindex a leaf-column deletion from `Fin (n + 1)` to the actual smaller
vertex type `Fin n`, using `j.succAbove` to skip the deleted column.
-/

namespace MiklosK5

/-- Lower the selected entry, zero the leaf column, then remove that zero
column from the index type. -/
def deleteLowerColumnReindexed {k n : ℕ} (D : Fin k → Fin (n + 1) → ℕ)
    (j j1 : Fin (n + 1)) (i0 : Fin k) : Fin k → Fin n → ℕ :=
  fun i r => deleteLowerColumn D j j1 i0 i (j.succAbove r)

theorem rowSum_reindexed_eq {k n : ℕ}
    (D : Fin k → Fin (n + 1) → ℕ) (j : Fin (n + 1))
    (j1 : Fin (n + 1)) (i0 i : Fin k) :
    rowSum (deleteLowerColumnReindexed D j j1 i0) i =
      rowSum (deleteLowerColumn D j j1 i0) i := by
  let D0 := deleteLowerColumn D j j1 i0
  have hzero : D0 i j = 0 := by
    simp [D0, deleteLowerColumn, lowerEntry, zeroColumn]
  have hsum : (∑ r : Fin n, D0 i (j.succAbove r)) =
      ∑ c : Fin (n + 1), D0 i c := by
    have hdecomp : (∑ c : Fin (n + 1), D0 i c) =
        D0 i j + ∑ r : Fin n, D0 i (j.succAbove r) :=
      Fin.sum_univ_succAbove (fun c : Fin (n + 1) => D0 i c) j
    rw [hzero] at hdecomp
    simpa using hdecomp.symm
  change (∑ r : Fin n, D0 i (j.succAbove r)) = rowSum D0 i
  rw [hsum]
  rfl

theorem rowSum_deleteLowerColumnReindexed {k n : ℕ}
    (D : Fin k → Fin (n + 1) → ℕ) (j j1 : Fin (n + 1))
    (i0 i : Fin k)
    (h1 : D i0 j = 1) (h2 : ∀ r, r ≠ i0 → D r j = 2)
    (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1) (hge : 2 ≤ rowSum D i) :
    rowSum (deleteLowerColumnReindexed D j j1 i0) i = rowSum D i - 2 := by
  rw [rowSum_reindexed_eq D j j1 i0 i]
  exact rowSum_deleteLowerColumn D j j1 i0 i h1 h2 hj1 hgt hge

theorem deleteLowerColumnReindexed_pos {k n : ℕ}
    (D : Fin k → Fin (n + 1) → ℕ) (j j1 : Fin (n + 1))
    (i0 i : Fin k) (r : Fin n)
    (hpos : 0 < D i (j.succAbove r)) (hj1 : j1 ≠ j)
    (hgt : 2 < D i0 j1) :
    0 < deleteLowerColumnReindexed D j j1 i0 i r := by
  unfold deleteLowerColumnReindexed
  apply deleteLowerColumn_pos D j j1 i0 i (j.succAbove r) hpos
    (Fin.succAbove_ne j r)
  intro hi hj
  subst i
  subst j1
  exact lt_trans (by decide : 1 < 2) hgt

theorem noCommonLeaves_deleteLowerColumnReindexed {k n : ℕ}
    (D : Fin k → Fin (n + 1) → ℕ) (j j1 : Fin (n + 1))
    (i0 : Fin k) (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1)
    (hno : NoCommonLeaves D) :
    NoCommonLeaves (deleteLowerColumnReindexed D j j1 i0) := by
  have hplaceholder := noCommonLeaves_deleteLowerColumn D j j1 i0 hj1 hgt hno
  intro r ⟨i, l, hil, hi, hl⟩
  exact hplaceholder (j.succAbove r) ⟨i, l, hil, hi, hl⟩

theorem totalDegree_deleteLowerColumnReindexed {k n : ℕ}
    (D : Fin k → Fin (n + 1) → ℕ) (j j1 : Fin (n + 1))
    (i0 : Fin k)
    (h1 : D i0 j = 1) (h2 : ∀ r, r ≠ i0 → D r j = 2)
    (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1)
    (hge : ∀ i, 2 ≤ rowSum D i) :
    totalDegree (deleteLowerColumnReindexed D j j1 i0) + 2 * k = totalDegree D := by
  have hrows : ∀ i,
      rowSum (deleteLowerColumnReindexed D j j1 i0) i =
        rowSum (deleteLowerColumn D j j1 i0) i := by
    intro i
    exact rowSum_reindexed_eq D j j1 i0 i
  have htotal : totalDegree (deleteLowerColumnReindexed D j j1 i0) =
      totalDegree (deleteLowerColumn D j j1 i0) := by
    unfold totalDegree
    apply Finset.sum_congr rfl
    intro i _
    exact hrows i
  rw [htotal]
  exact totalDegree_deleteLowerColumn_add D j j1 i0 h1 h2 hj1 hgt hge

namespace LeafColumnDeletion

variable {k n : ℕ} {D : Fin k → Fin (n + 1) → ℕ}

/-- The actual smaller matrix, indexed by `Fin n` after removing column `j`. -/
def reindexed (X : LeafColumnDeletion D) : Fin k → Fin n → ℕ :=
  deleteLowerColumnReindexed D X.j X.j1 X.i0

theorem rowSum_reindexed_drop (X : LeafColumnDeletion D) (i : Fin k) :
    rowSum X.reindexed i = rowSum D i - 2 :=
  rowSum_deleteLowerColumnReindexed D X.j X.j1 X.i0 i
    X.h1 X.h2 X.hj1 X.hgt (X.hge i)

theorem rowSum_reindexed_treeDegree (X : LeafColumnDeletion D) (i : Fin k)
    (hrow : rowSum D i = 2 * (n + 1) - 2) :
    rowSum X.reindexed i = 2 * n - 2 := by
  rw [X.rowSum_reindexed_drop i, hrow]
  omega

theorem positive_reindexed (X : LeafColumnDeletion D)
    (hpositive : ∀ i j, 0 < D i j) (i : Fin k) (r : Fin n) :
    0 < X.reindexed i r := by
  exact deleteLowerColumnReindexed_pos D X.j X.j1 X.i0 i r
    (hpositive i (X.j.succAbove r)) X.hj1 X.hgt

theorem noCommonLeaves_reindexed (X : LeafColumnDeletion D) :
    NoCommonLeaves X.reindexed :=
  noCommonLeaves_deleteLowerColumnReindexed D X.j X.j1 X.i0 X.hj1 X.hgt X.hno

end LeafColumnDeletion

#print axioms rowSum_deleteLowerColumnReindexed
#print axioms rowSum_reindexed_eq
#print axioms deleteLowerColumnReindexed_pos
#print axioms noCommonLeaves_deleteLowerColumnReindexed
#print axioms totalDegree_deleteLowerColumnReindexed
#print axioms LeafColumnDeletion.rowSum_reindexed_drop
#print axioms LeafColumnDeletion.rowSum_reindexed_treeDegree
#print axioms LeafColumnDeletion.positive_reindexed
#print axioms LeafColumnDeletion.noCommonLeaves_reindexed

end MiklosK5
