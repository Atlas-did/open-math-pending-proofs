import Mathlib

/-!
Counting core of the single-backbone rotation step.

For a permutation sigma of a finite set X and two subsets A,B, the number
of x in A whose image sigma x lies in B is at least |A| + |B| - |X|.
In the application, X is the vertex set of the cycle, sigma is the cyclic
successor, A and B are the F-neighbourhoods of u1 and u2.
-/

namespace MiklosK5Rotation

open Finset

theorem perm_transition_lower_bound {X : Type*} [Fintype X] [DecidableEq X]
    (sigma : Equiv.Perm X) (A B : Finset X) :
    A.card + B.card - Fintype.card X ≤
      (A.filter (fun x => sigma x ∈ B)).card := by
  classical
  set T : Finset X := A.filter (fun x => sigma x ∈ B) with hT
  have hdisj : Disjoint T (A \ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hTA : T ⊆ A := by
    intro x hx
    have hx' : x ∈ A.filter (fun x => sigma x ∈ B) := by
      simpa only [hT] using hx
    exact (Finset.mem_filter.mp hx').1
  have hunion : T ∪ (A \ T) = A := Finset.union_sdiff_of_subset hTA
  have hcardA : T.card + (A \ T).card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have himage : (A \ T).image sigma ⊆ Bᶜ := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
    simp only [Finset.mem_compl, hT, Finset.mem_filter] at hxT ⊢
    push_neg at hxT
    exact hxT hxA
  have hcardImage : (A \ T).card = ((A \ T).image sigma).card := by
    rw [Finset.card_image_of_injective]
    exact sigma.injective
  have hle : (A \ T).card ≤ Fintype.card X - B.card := by
    rw [hcardImage]
    calc
      ((A \ T).image sigma).card ≤ Bᶜ.card := Finset.card_le_card himage
      _ = Fintype.card X - B.card := by simp [Finset.card_compl]
  have hA_le : A.card ≤ Fintype.card X := Finset.card_le_univ A
  have hB_le : B.card ≤ Fintype.card X := Finset.card_le_univ B
  have hT_le : T.card ≤ A.card := by omega
  omega

/-- If |A| and |B| are at least 7n/12 and |X| <= n, then the number of
transitions is at least n/6. This is the arithmetic form used in the
rotation counting. -/
theorem transition_lower_bound_seven_twelfths {X : Type*} [Fintype X]
    [DecidableEq X] (sigma : Equiv.Perm X) (A B : Finset X) (n : ℕ)
    (hX : Fintype.card X ≤ n)
    (hA : 7 * n ≤ 12 * A.card) (hB : 7 * n ≤ 12 * B.card) :
    n ≤ 6 * (A.filter (fun x => sigma x ∈ B)).card := by
  have h := perm_transition_lower_bound sigma A B
  omega

#print axioms perm_transition_lower_bound
#print axioms transition_lower_bound_seven_twelfths

end MiklosK5Rotation
