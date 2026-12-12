import Mathlib

/-!
Arithmetic interface for the leaf column in Lemma 4.3: a column with one
entry 1 and all other entries 2 has sum 2k - 1. This is the column-sum
part of the deletion reduction; graph realisation is not formalized here.
-/

namespace MiklosK5

/-- Sum of column j of a k by n degree matrix. -/
def columnSum {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i, D i j

/-- A leaf column: exactly one row has entry 1, all other rows have entry 2. -/
def IsLeafColumn {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n) : Prop :=
  ∃ i0 : Fin k, D i0 j = 1 ∧ ∀ i : Fin k, i ≠ i0 → D i j = 2

theorem leaf_column_sum {k n : ℕ} (D : Fin k → Fin n → ℕ) (j : Fin n)
    (h : IsLeafColumn D j) : columnSum D j = 2 * k - 1 := by
  rcases h with ⟨i0, h1, h2⟩
  unfold columnSum
  have hcongr : (∑ i, D i j) = ∑ i : Fin k, (if i = i0 then 1 else 2) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = i0
    · subst i
      simp [h1]
    · simp [hi, h2 i hi]
  rw [hcongr]
  have hsplit : (∑ i : Fin k, (if i = i0 then 1 else 2)) = 1 + 2 * (k - 1) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun i => if i = i0 then 1 else 2) (Finset.mem_univ i0)]
    simp only [ite_true]
    congr 1
    have hconst : (∑ x ∈ Finset.univ.erase i0, (if x = i0 then 1 else 2))
        = ∑ _x ∈ Finset.univ.erase i0, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxne : x ≠ i0 := (Finset.mem_erase.mp hx).1
      simp [hxne]
    rw [hconst]
    simp [Finset.sum_const, Finset.card_erase_of_mem, Finset.mem_univ]
    ring
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; subst k; exact Fin.elim0 i0)
  omega

#print axioms leaf_column_sum

end MiklosK5
