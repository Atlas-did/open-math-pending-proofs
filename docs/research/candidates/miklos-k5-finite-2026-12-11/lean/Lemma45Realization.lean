import Mathlib
import MiklosK5.CaterpillarSubdivision
import MiklosK5.Lemma43Deletion

/-!
Bridge interface between the degree-matrix deletion and caterpillar
realisations. The two realisations are data, not constructed here: this file
records exactly what a completed Lemma 4.5 wrapper must supply.
-/

namespace MiklosK5

/-- A caterpillar realisation of a k by n degree matrix. -/
structure CaterpillarRealization {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  G : Fin k → SimpleGraph (Fin n)
  degree_eq : ∀ i j, Nat.card ((G i).neighborSet j) = D i j
  caterpillar : ∀ i, IsCaterpillar (G i)

/-- Source and target caterpillar realisations for one leaf-column deletion. -/
structure Lemma45Realization {k n : ℕ} (D : Fin k → Fin n → ℕ) where
  deletion : LeafColumnDeletion D
  source : CaterpillarRealization D
  target : CaterpillarRealization deletion.D'

theorem Lemma45Realization.source_noCommonLeaves {k n : ℕ} {D : Fin k → Fin n → ℕ}
    (X : Lemma45Realization D) : NoCommonLeaves D :=
  X.deletion.hno

theorem Lemma45Realization.target_noCommonLeaves {k n : ℕ} {D : Fin k → Fin n → ℕ}
    (X : Lemma45Realization D) : NoCommonLeaves X.deletion.D' :=
  X.deletion.noCommonLeaves

end MiklosK5
