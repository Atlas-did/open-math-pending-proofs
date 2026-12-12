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
/-- Lower one entry of row i0 at column j1 by one. -/
def lowerEntry {k n : ℕ} (D : Fin k → Fin n → ℕ) (i0 : Fin k) (j1 : Fin n) :
    Fin k → Fin n → ℕ :=
  fun i j => if i = i0 ∧ j = j1 then D i j - 1 else D i j

theorem rowSum_lowerEntry {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (i0 : Fin k) (j1 : Fin n) (i : Fin k)
    (hpos : 0 < D i0 j1) :
    rowSum (lowerEntry D i0 j1) i =
      rowSum D i - (if i = i0 then 1 else 0) := by
  have hsplit : (Finset.univ.sum (fun j => (lowerEntry D i0 j1) i j)) =
      (Finset.univ.erase j1).sum (fun j => D i j) +
        (if i = i0 then D i j1 - 1 else D i j1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j1)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ j1 := (Finset.mem_erase.mp hj).1
      simp [lowerEntry, hne]
    · simp [lowerEntry]
  have hrow : rowSum D i = (Finset.univ.erase j1).sum (fun j => D i j) + D i j1 := by
    rw [rowSum]
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ j1)).symm
  rw [rowSum, hsplit, hrow]
  by_cases hi : i = i0
  · subst i
    simp
    omega
  · simp [hi]

/-- Zero the leaf column j and lower the entry (i0,j1) by one. -/
def deleteLowerColumn {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 : Fin k) : Fin k → Fin n → ℕ :=
  lowerEntry (zeroColumn D j) i0 j1

theorem rowSum_deleteLowerColumn {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 : Fin k) (i : Fin k)
    (h1 : D i0 j = 1) (h2 : ∀ i, i ≠ i0 → D i j = 2)
    (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1) (hge : 2 ≤ rowSum D i) :
    rowSum (deleteLowerColumn D j j1 i0) i = rowSum D i - 2 := by
  have hpos : 0 < (zeroColumn D j) i0 j1 := by
    simp [zeroColumn, hj1]
    omega
  have hl := rowSum_lowerEntry (zeroColumn D j) i0 j1 i hpos
  have hz := rowSum_zeroColumn D j i
  rw [hz] at hl
  rw [deleteLowerColumn, hl]
  by_cases hi : i = i0
  · subst i
    simp [h1]
    omega
  · simp [hi, h2 i hi]

/-- Total degree: sum of all entries. -/
def totalDegree {k n : ℕ} (D : Fin k → Fin n → ℕ) : ℕ :=
  ∑ i, rowSum D i

theorem totalDegree_deleteLowerColumn_add {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 : Fin k)
    (h1 : D i0 j = 1) (h2 : ∀ i, i ≠ i0 → D i j = 2)
    (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1)
    (hge : ∀ i, 2 ≤ rowSum D i) :
    totalDegree (deleteLowerColumn D j j1 i0) + 2 * k = totalDegree D := by
  have hrow : ∀ i, rowSum (deleteLowerColumn D j j1 i0) i + 2 = rowSum D i := by
    intro i
    have h := rowSum_deleteLowerColumn D j j1 i0 i h1 h2 hj1 hgt (hge i)
    have hgei : 2 ≤ rowSum D i := hge i
    omega
  calc
    totalDegree (deleteLowerColumn D j j1 i0) + 2 * k
        = (∑ i, rowSum (deleteLowerColumn D j j1 i0) i) +
            (∑ _i : Fin k, (2 : ℕ)) := by
          simp [totalDegree, Finset.sum_const, Finset.card_univ, Nat.mul_comm]
    _ = ∑ i, (rowSum (deleteLowerColumn D j j1 i0) i + 2) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ i, rowSum D i := by
          apply Finset.sum_congr rfl
          intro i _
          exact hrow i
    _ = totalDegree D := rfl

theorem deleteLowerColumn_pos {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 i : Fin k) (j' : Fin n)
    (hpos : 0 < D i j') (hj' : j' ≠ j)
    (hgt1 : i = i0 → j' = j1 → 1 < D i j') :
    0 < deleteLowerColumn D j j1 i0 i j' := by
  unfold deleteLowerColumn lowerEntry zeroColumn
  by_cases hj : j' = j
  · exact absurd hj hj'
  · simp [hj]
    by_cases hcase : i = i0 ∧ j' = j1
    · rcases hcase with ⟨rfl, rfl⟩
      simp
      exact hgt1 rfl rfl
    · simp [hcase]
      exact hpos

theorem columnSum_zeroColumn_self {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j : Fin n) : columnSum (zeroColumn D j) j = 0 := by
  unfold columnSum zeroColumn
  simp

theorem columnSum_zeroColumn_other {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j' : Fin n) (hj : j' ≠ j) :
    columnSum (zeroColumn D j) j' = columnSum D j' := by
  unfold columnSum zeroColumn
  apply Finset.sum_congr rfl
  intro i _
  simp [hj]

theorem columnSum_lowerEntry {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (i0 : Fin k) (j1 j' : Fin n) (hpos : 0 < D i0 j1) :
    columnSum (lowerEntry D i0 j1) j' =
      columnSum D j' - (if j' = j1 then 1 else 0) := by
  have hsplit : columnSum (lowerEntry D i0 j1) j' =
      (Finset.univ.erase i0).sum (fun i => D i j') +
        (if j' = j1 then D i0 j' - 1 else D i0 j') := by
    unfold columnSum
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i0)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [lowerEntry, hne]
    · simp [lowerEntry]
  have hcol : columnSum D j' =
      (Finset.univ.erase i0).sum (fun i => D i j') + D i0 j' := by
    unfold columnSum
    exact (Finset.sum_erase_add _ _ (Finset.mem_univ i0)).symm
  rw [hsplit, hcol]
  by_cases hj : j' = j1
  · subst j'
    simp
    omega
  · simp [hj]

theorem columnSum_deleteLowerColumn_self {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 : Fin k) (hj1 : j1 ≠ j) (hgt : 0 < D i0 j1) :
    columnSum (deleteLowerColumn D j j1 i0) j = 0 := by
  have hpos : 0 < (zeroColumn D j) i0 j1 := by
    simp [zeroColumn, hj1]
    exact hgt
  have h := columnSum_lowerEntry (zeroColumn D j) i0 j1 j hpos
  rw [deleteLowerColumn, h, columnSum_zeroColumn_self]
  have hne : j ≠ j1 := fun h => hj1 h.symm
  simp [hne]

theorem columnSum_deleteLowerColumn_other {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 j' : Fin n) (i0 : Fin k) (hj' : j' ≠ j) (hj1 : j1 ≠ j)
    (hgt : 0 < D i0 j1) :
    columnSum (deleteLowerColumn D j j1 i0) j' =
      columnSum D j' - (if j' = j1 then 1 else 0) := by
  have hpos : 0 < (zeroColumn D j) i0 j1 := by
    simp [zeroColumn, hj1]
    exact hgt
  have h1 := columnSum_zeroColumn_other D j j' hj'
  have h2 := columnSum_lowerEntry (zeroColumn D j) i0 j1 j' hpos
  rw [deleteLowerColumn, h2, h1]

/-- Column j is a leaf in two distinct rows. -/
def IsCommonLeaf {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n) : Prop :=
  ∃ i l, i ≠ l ∧ D i j = 1 ∧ D l j = 1

/-- No column is a common leaf. -/
def NoCommonLeaves {k n : ℕ} (D : Fin k → Fin n → ℕ) : Prop :=
  ∀ j, ¬ IsCommonLeaf D j

theorem noCommonLeaves_deleteLowerColumn {k n : ℕ} (D : Fin k → Fin n → ℕ)
    (j j1 : Fin n) (i0 : Fin k) (hj1 : j1 ≠ j) (hgt : 2 < D i0 j1)
    (h : NoCommonLeaves D) :
    NoCommonLeaves (deleteLowerColumn D j j1 i0) := by
  intro j' ⟨i, l, hil, hi, hl⟩
  by_cases hj' : j' = j
  · subst j'
    simp [deleteLowerColumn, lowerEntry, zeroColumn] at hi
  · have hleaf (r : Fin k)
        (hr : deleteLowerColumn D j j1 i0 r j' = 1) : D r j' = 1 := by
      by_cases hentry : r = i0 ∧ j' = j1
      · obtain ⟨rfl, rfl⟩ := hentry
        simp [deleteLowerColumn, lowerEntry, zeroColumn, hj1] at hr
        omega
      · simpa [deleteLowerColumn, lowerEntry, zeroColumn, hj', hentry] using hr
    exact h j' ⟨i, l, hil, hleaf i hi, hleaf l hl⟩

#print axioms rowSum_zeroColumn
#print axioms totalDegree_deleteLowerColumn_add
#print axioms rowSum_deleteLowerColumn
#print axioms rowSum_lowerEntry
#print axioms deleteLowerColumn_pos
#print axioms columnSum_zeroColumn_self
#print axioms columnSum_zeroColumn_other
#print axioms columnSum_lowerEntry
#print axioms columnSum_deleteLowerColumn_self
#print axioms columnSum_deleteLowerColumn_other
#print axioms noCommonLeaves_deleteLowerColumn
#print axioms deleteLowerColumn_pos
#print axioms columnSum_zeroColumn_self
#print axioms columnSum_zeroColumn_other
#print axioms columnSum_lowerEntry
#print axioms columnSum_deleteLowerColumn_self
#print axioms columnSum_deleteLowerColumn_other
#print axioms noCommonLeaves_deleteLowerColumn

/-- A packaged leaf-column deletion: the arithmetic data needed by the
Lemma 4.5 reduction. -/
structure LeafColumnDeletion {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  j : Fin n
  j1 : Fin n
  i0 : Fin k
  hj1 : j1 ≠ j
  h1 : D i0 j = 1
  h2 : ∀ i : Fin k, i ≠ i0 → D i j = 2
  hgt : 2 < D i0 j1
  hge : ∀ i : Fin k, 2 ≤ rowSum D i
  hno : NoCommonLeaves D

namespace LeafColumnDeletion

variable {k n : ℕ} {D : Fin k → Fin n → ℕ}

/-- The matrix after deleting the leaf column and lowering (i0,j1). -/
def D' (X : LeafColumnDeletion D) : Fin k → Fin n → ℕ :=
  deleteLowerColumn D X.j X.j1 X.i0

theorem rowSum_drop (X : LeafColumnDeletion D) (i : Fin k) :
    rowSum X.D' i = rowSum D i - 2 :=
  rowSum_deleteLowerColumn D X.j X.j1 X.i0 i X.h1 X.h2 X.hj1 X.hgt (X.hge i)

theorem totalDegree_drop (X : LeafColumnDeletion D) :
    totalDegree X.D' + 2 * k = totalDegree D :=
  totalDegree_deleteLowerColumn_add D X.j X.j1 X.i0 X.h1 X.h2 X.hj1 X.hgt X.hge

theorem noCommonLeaves (X : LeafColumnDeletion D) :
    NoCommonLeaves X.D' :=
  noCommonLeaves_deleteLowerColumn D X.j X.j1 X.i0 X.hj1 X.hgt X.hno

theorem columnSum_deleted (X : LeafColumnDeletion D) :
    columnSum X.D' X.j = 0 :=
  columnSum_deleteLowerColumn_self D X.j X.j1 X.i0 X.hj1 (by have h := X.hgt; omega)

end LeafColumnDeletion

end MiklosK5
