import MiklosK5.Lemma43Deletion

/-!
Counting identities for the Lemma 4.3 reducible-column argument.

For a positive tree degree row, the number of leaves is two plus the total
branch excess above degree two. These identities are the first step toward
constructing the deletion witness from the matrix hypotheses.
-/

namespace MiklosK5

/-- The amount by which an entry exceeds two, with non-branch entries counted
as zero. -/
def entryExcess (d : ℕ) : ℕ := if 2 < d then d - 2 else 0

/-- The indicator that a degree entry is a leaf. -/
def leafIndicator (d : ℕ) : ℕ := if d = 1 then 1 else 0

/-- Total branch excess in one row. -/
def rowExcess {k n : ℕ} (D : Fin k → Fin n → ℕ) (i : Fin k) : ℕ :=
  ∑ j, entryExcess (D i j)

/-- Number of leaf entries in one row. -/
def rowLeafCount {k n : ℕ} (D : Fin k → Fin n → ℕ) (i : Fin k) : ℕ :=
  ∑ j, leafIndicator (D i j)

/-- A positive tree degree row is a path row exactly when it has two leaf
entries. -/
def IsPathDegreeRow {k n : ℕ} (D : Fin k → Fin n → ℕ) (i : Fin k) : Prop :=
  rowLeafCount D i = 2

/-- Count leaf entries only in non-path rows. -/
noncomputable def nonPathLeafIndicator {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k) (j : Fin n) : ℕ := by
  classical
  exact if ¬ IsPathDegreeRow D i ∧ D i j = 1 then 1 else 0

/-- Number of non-path rows, in indicator-sum form. -/
noncomputable def nonPathRowCount {k n : ℕ} (D : Fin k → Fin n → ℕ) : ℕ := by
  classical
  exact ∑ i, if ¬ IsPathDegreeRow D i then 1 else 0

/-- Number of leaf entries in non-path rows. -/
noncomputable def nonPathRowLeafCount {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k) : ℕ := by
  classical
  exact if IsPathDegreeRow D i then 0 else rowLeafCount D i

/-- Number of non-path-row leaves in one column. -/
noncomputable def columnNonPathLeafCount {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (j : Fin n) : ℕ := by
  classical
  exact ∑ i, nonPathLeafIndicator D i j

/-- Total branch excess in one column. -/
def columnExcess {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i, entryExcess (D i j)

/-- The indicator that a column contains a branch entry. -/
noncomputable def branchColumnIndicator {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (j : Fin n) : ℕ := by
  classical
  exact if ∃ i, 2 < D i j then 1 else 0

theorem entry_balance (d : ℕ) (hpos : 0 < d) :
    d + leafIndicator d = 2 + entryExcess d := by
  by_cases hleaf : d = 1
  · simp [leafIndicator, entryExcess, hleaf]
  · by_cases htwo : d = 2
    · simp [leafIndicator, entryExcess, htwo]
    · have hbranch : 2 < d := by omega
      simp [leafIndicator, entryExcess, hleaf, hbranch]
      omega

/-- Summing `d + 1_{d=1} = 2 + max(d-2,0)` across a row gives the
leaf/excess balance. -/
theorem rowSum_add_rowLeafCount {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k)
    (hpositive : ∀ j, 0 < D i j) :
    rowSum D i + rowLeafCount D i = 2 * n + rowExcess D i := by
  calc
    rowSum D i + rowLeafCount D i
        = ∑ j, (D i j + leafIndicator (D i j)) := by
            simp [rowSum, rowLeafCount, Finset.sum_add_distrib]
    _ = ∑ j, (2 + entryExcess (D i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact entry_balance (D i j) (hpositive j)
    _ = 2 * n + rowExcess D i := by
          simp [rowExcess, Finset.sum_add_distrib]
          omega

/-- For a tree degree row, the number of leaves is exactly two plus its
branch excess. The additive row-sum hypothesis avoids truncated subtraction
at degenerate ambient dimensions. -/
theorem rowLeafCount_eq_two_add_rowExcess {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k)
    (hpositive : ∀ j, 0 < D i j)
    (hrow : rowSum D i + 2 = 2 * n) :
    rowLeafCount D i = 2 + rowExcess D i := by
  have hbalance := rowSum_add_rowLeafCount D i hpositive
  omega

/-- A row with a degree greater than two has more than two leaves, provided
it is a positive tree degree row. -/
theorem rowLeafCount_gt_two_of_branch {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k)
    (hpositive : ∀ j, 0 < D i j)
    (hrow : rowSum D i + 2 = 2 * n)
    (j : Fin n) (hbranch : 2 < D i j) :
    2 < rowLeafCount D i := by
  have hexcess : 0 < rowExcess D i := by
    have hterm : 0 < entryExcess (D i j) := by
      simp [entryExcess, hbranch]
    have hle : entryExcess (D i j) ≤ rowExcess D i := by
      unfold rowExcess
      exact Finset.single_le_sum
        (f := fun j' => entryExcess (D i j'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  rw [rowLeafCount_eq_two_add_rowExcess D i hpositive hrow]
  omega

/-- Every non-path positive tree degree row has a branch entry. -/
theorem exists_branch_of_not_pathDegreeRow {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k)
    (hpositive : ∀ j, 0 < D i j)
    (hrow : rowSum D i + 2 = 2 * n)
    (hnotpath : ¬ IsPathDegreeRow D i) :
    ∃ j, 2 < D i j := by
  by_contra hbranch
  have hle : ∀ j, D i j ≤ 2 := by
    intro j
    exact Nat.le_of_not_gt (fun hj => hbranch ⟨j, hj⟩)
  have hexcess : rowExcess D i = 0 := by
    simp [rowExcess, entryExcess, hle]
  apply hnotpath
  unfold IsPathDegreeRow
  rw [rowLeafCount_eq_two_add_rowExcess D i hpositive hrow, hexcess]

/-- Under the tree degree row conditions, path rows are precisely those with
no entry above two. -/
theorem pathDegreeRow_iff_all_entries_le_two {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (i : Fin k)
    (hpositive : ∀ j, 0 < D i j)
    (hrow : rowSum D i + 2 = 2 * n) :
    IsPathDegreeRow D i ↔ ∀ j, D i j ≤ 2 := by
  constructor
  · intro hpath j
    by_contra hnot
    have hbranch : 2 < D i j := Nat.lt_of_not_ge hnot
    have hlarge := rowLeafCount_gt_two_of_branch D i hpositive hrow j hbranch
    change rowLeafCount D i = 2 at hpath
    rw [hpath] at hlarge
    omega
  · intro hall
    have hexcess : rowExcess D i = 0 := by
      simp [rowExcess, entryExcess, hall]
    unfold IsPathDegreeRow
    rw [rowLeafCount_eq_two_add_rowExcess D i hpositive hrow, hexcess]

private theorem sum_indicator_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (predicate : α → Prop) [DecidablePred predicate]
    (hatMostOne : ∀ a b, predicate a → predicate b → a = b) :
    (∑ a : α, if predicate a then 1 else 0) ≤ 1 := by
  classical
  by_cases h : ∃ a, predicate a
  · obtain ⟨a, ha⟩ := h
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    have hzero : (Finset.univ.erase a).sum
        (fun x => if predicate x then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hxa : x ≠ a := (Finset.mem_erase.mp hx).1
      have hnot : ¬ predicate x := by
        intro hxPred
        exact hxa (hatMostOne x a hxPred ha)
      simp [hnot]
    rw [hzero]
    simp [ha]
  · have hnone : ∀ a, ¬ predicate a := by
      simpa only [not_exists] using h
    simp [hnone]

theorem columnNonPathLeafCount_le_one {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (j : Fin n) (hno : NoCommonLeaves D) :
    columnNonPathLeafCount D j ≤ 1 := by
  classical
  unfold columnNonPathLeafCount nonPathLeafIndicator
  refine sum_indicator_le_one
    (fun i => ¬ IsPathDegreeRow D i ∧ D i j = 1) ?_
  intro i l hi hl
  by_contra hil
  exact hno j ⟨i, l, hil, hi.2, hl.2⟩

theorem branchColumnIndicator_le_columnExcess {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (j : Fin n) :
    branchColumnIndicator D j ≤ columnExcess D j := by
  classical
  by_cases hHasBranch : ∃ i, 2 < D i j
  · obtain ⟨i, hi⟩ := hHasBranch
    have hbranch' : ∃ i', 2 < D i' j := ⟨i, hi⟩
    have hterm : 0 < entryExcess (D i j) := by
      simp [entryExcess, hi]
    have hle : entryExcess (D i j) ≤ columnExcess D j := by
      unfold columnExcess
      exact Finset.single_le_sum
        (f := fun i' => entryExcess (D i' j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp [branchColumnIndicator, hbranch']
    omega
  · simp [branchColumnIndicator, hHasBranch]

theorem nonPathLeafColumn_le_branchColumn {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (j : Fin n)
    (hno : NoCommonLeaves D)
    (hnoReducible : ∀ i, ¬ IsPathDegreeRow D i → D i j = 1 →
      ∃ l, i ≠ l ∧ 2 < D l j) :
    columnNonPathLeafCount D j ≤ branchColumnIndicator D j := by
  classical
  by_cases hleaf : ∃ i, ¬ IsPathDegreeRow D i ∧ D i j = 1
  · obtain ⟨i, hip, hi1⟩ := hleaf
    obtain ⟨l, hil, hbranch⟩ := hnoReducible i hip hi1
    have hcover : ∃ l, 2 < D l j := ⟨l, hbranch⟩
    have hcolumn := columnNonPathLeafCount_le_one D j hno
    have hflag : branchColumnIndicator D j = 1 := by
      simp [branchColumnIndicator, hcover]
    rw [hflag]
    exact hcolumn
  · have hzero : columnNonPathLeafCount D j = 0 := by
      unfold columnNonPathLeafCount nonPathLeafIndicator
      apply Finset.sum_eq_zero
      intro i _
      by_cases hpath : IsPathDegreeRow D i
      · simp [hpath]
      · have hnotleaf : D i j ≠ 1 := by
          intro hi1
          exact hleaf ⟨i, hpath, hi1⟩
        simp [hpath, hnotleaf]
    rw [hzero]
    exact Nat.zero_le _

theorem sum_nonPathRowLeafCount {k n : ℕ}
    (D : Fin k → Fin n → ℕ)
    (hpositive : ∀ i j, 0 < D i j)
    (hrow : ∀ i, rowSum D i + 2 = 2 * n) :
    (∑ i, nonPathRowLeafCount D i) =
      2 * nonPathRowCount D + ∑ i, rowExcess D i := by
  classical
  have hpoint (i : Fin k) :
      nonPathRowLeafCount D i =
        (if ¬ IsPathDegreeRow D i then 2 else 0) + rowExcess D i := by
    by_cases hpath : IsPathDegreeRow D i
    · have hexcess : rowExcess D i = 0 := by
        have hcount := rowLeafCount_eq_two_add_rowExcess D i (hpositive i) (hrow i)
        change rowLeafCount D i = 2 at hpath
        rw [hpath] at hcount
        omega
      simp [nonPathRowLeafCount, hpath, hexcess]
    · have hcount := rowLeafCount_eq_two_add_rowExcess D i (hpositive i) (hrow i)
      simp [nonPathRowLeafCount, hpath, hcount]
  calc
    (∑ i, nonPathRowLeafCount D i) =
        ∑ i, ((if ¬ IsPathDegreeRow D i then 2 else 0) + rowExcess D i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hpoint i
    _ = (∑ i, (if ¬ IsPathDegreeRow D i then 2 else 0)) +
          ∑ i, rowExcess D i := Finset.sum_add_distrib
    _ = 2 * nonPathRowCount D + ∑ i, rowExcess D i := by
          congr 1
          calc
            (∑ i, (if ¬ IsPathDegreeRow D i then 2 else 0)) =
                ∑ i, (2 * (if ¬ IsPathDegreeRow D i then 1 else 0)) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  by_cases hp : IsPathDegreeRow D i <;> simp [hp]
            _ = 2 * nonPathRowCount D := by
                  unfold nonPathRowCount
                  rw [← Finset.mul_sum]

theorem sum_columnNonPathLeafCount {k n : ℕ}
    (D : Fin k → Fin n → ℕ) :
    (∑ j, columnNonPathLeafCount D j) =
      ∑ i, nonPathRowLeafCount D i := by
  classical
  unfold columnNonPathLeafCount nonPathLeafIndicator
    nonPathRowLeafCount rowLeafCount leafIndicator
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hpath : IsPathDegreeRow D i <;> simp [hpath]

theorem sum_columnExcess {k n : ℕ} (D : Fin k → Fin n → ℕ) :
    (∑ j, columnExcess D j) = ∑ i, rowExcess D i := by
  unfold columnExcess rowExcess
  exact Finset.sum_comm

/-- A non-path row forces a reducible leaf column. Each non-path leaf column
must contain a branch entry if it is not already a `(1,2,...,2)` column.
Counting leaf rows and branch excess then gives a contradiction unless such a
column exists. -/
theorem exists_reducible_leaf_column {k n : ℕ}
    (D : Fin k → Fin n → ℕ)
    (hpositive : ∀ i j, 0 < D i j)
    (hrow : ∀ i, rowSum D i + 2 = 2 * n)
    (hno : NoCommonLeaves D)
    (hnonpath : ∃ i, ¬ IsPathDegreeRow D i) :
    ∃ i j, ¬ IsPathDegreeRow D i ∧ D i j = 1 ∧
      ∀ l, i ≠ l → D l j = 2 := by
  classical
  by_contra hnone
  have hnoReducible (i : Fin k) (j : Fin n)
      (hip : ¬ IsPathDegreeRow D i) (hi1 : D i j = 1) :
      ∃ l, i ≠ l ∧ 2 < D l j := by
    by_contra hbranch
    apply hnone
    refine ⟨i, j, hip, hi1, ?_⟩
    intro l hil
    have hpos := hpositive l j
    have hnotleaf : D l j ≠ 1 := by
      intro hl1
      exact hno j ⟨i, l, hil, hi1, hl1⟩
    by_contra hne2
    have hlarge : 2 < D l j := by omega
    exact hbranch ⟨l, hil, hlarge⟩
  have hcolle : (∑ j, columnNonPathLeafCount D j) ≤
      ∑ j, columnExcess D j := by
    apply Finset.sum_le_sum
    intro j _
    have hred : ∀ i, ¬ IsPathDegreeRow D i → D i j = 1 →
        ∃ l, i ≠ l ∧ 2 < D l j := by
      intro i hip hi1
      exact hnoReducible i j hip hi1
    exact (nonPathLeafColumn_le_branchColumn D j hno hred).trans
      (branchColumnIndicator_le_columnExcess D j)
  rw [sum_columnNonPathLeafCount D, sum_nonPathRowLeafCount D hpositive hrow,
    sum_columnExcess D] at hcolle
  obtain ⟨i, hip⟩ := hnonpath
  have hcountpos : 0 < nonPathRowCount D := by
    have hterm : 0 < (if ¬ IsPathDegreeRow D i then 1 else 0) := by simp [hip]
    have hle : (if ¬ IsPathDegreeRow D i then 1 else 0) ≤ nonPathRowCount D := by
      unfold nonPathRowCount
      exact Finset.single_le_sum
        (f := fun i' => if ¬ IsPathDegreeRow D i' then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact lt_of_lt_of_le hterm hle
  omega

/-- Package the counting conclusion as the deletion data required by Lemma
4.3. The additional `n ≥ 2` hypothesis supplies the lower row-sum bound. -/
theorem exists_leaf_column_deletion_of_nonpath_row {k n : ℕ}
    (D : Fin k → Fin n → ℕ) (hn : 2 ≤ n)
    (hpositive : ∀ i j, 0 < D i j)
    (hrow : ∀ i, rowSum D i + 2 = 2 * n)
    (hno : NoCommonLeaves D)
    (hnonpath : ∃ i, ¬ IsPathDegreeRow D i) :
    Nonempty (LeafColumnDeletion D) := by
  obtain ⟨i0, j, hip, hleaf, hother⟩ :=
    exists_reducible_leaf_column D hpositive hrow hno hnonpath
  obtain ⟨j1, hbranch⟩ :=
    exists_branch_of_not_pathDegreeRow D i0 (hpositive i0) (hrow i0) hip
  have hj1 : j1 ≠ j := by
    intro heq
    subst j1
    omega
  refine ⟨⟨j, j1, i0, hj1, hleaf, ?_, hbranch, ?_, hno⟩⟩
  · intro i hi
    exact hother i hi.symm
  · intro i
    have hsum := hrow i
    omega

#print axioms rowLeafCount_eq_two_add_rowExcess
#print axioms pathDegreeRow_iff_all_entries_le_two
#print axioms exists_reducible_leaf_column
#print axioms exists_leaf_column_deletion_of_nonpath_row

end MiklosK5
