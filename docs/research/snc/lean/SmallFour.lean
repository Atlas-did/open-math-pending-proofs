import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace SNC.SmallFour

abbrev V := Fin 4
abbrev EdgeCode := Fin 6 → Fin 3

/-- Index the unordered pair `{i,j}` in the lexicographic list
`(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)`. -/
def pairIndex (i j : V) : Fin 6 :=
  match i.val, j.val with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 0, 3 | 3, 0 => 2
  | 1, 2 | 2, 1 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

/-- A ternary code stores no edge, the forward edge, or the reverse edge. -/
def adj (E : EdgeCode) (i j : V) : Bool :=
  if i = j then false
  else if i.val < j.val then E (pairIndex i j) = 1
  else E (pairIndex i j) = 2

def out (E : EdgeCode) (v : V) : Finset V :=
  Finset.univ.filter (fun w => adj E v w)

def second (E : EdgeCode) (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ v ∧ !(adj E v w) ∧ ∃ u, adj E v u ∧ adj E u w)

def good (E : EdgeCode) : Finset V :=
  Finset.univ.filter (fun v => (out E v).card ≤ (second E v).card)

theorem four_vertex_local_good_structure :
    ∀ E : EdgeCode,
      (∀ v, ∃ w, adj E v w = true) →
      2 ≤ (good E).card ∧
        ((good E).card = 2 → ∀ v ∈ good E, (out E v).card = 1) := by
  decide

/-- With at most two missing cross-arcs, a local Seymour vertex can be chosen
from a row with all three cross-arcs present. `m v` is the number of missing
arcs in row `v`; the degree inequality is the consequence of minimum degree 4. -/
theorem four_vertex_two_missing_rows :
    ∀ E : EdgeCode, ∀ m : V → Fin 3,
      (Finset.univ.sum (fun v => (m v).val)) ≤ 2 →
      (∀ v, 1 + (m v).val ≤ (out E v).card) →
      ∃ v, (m v).val = 0 ∧ v ∈ good E := by
  decide

/-- Strengthened form: the row can be chosen with internal out-degree exactly
one, so that its total out-degree is exactly four once all three cross-arcs are
present. -/
theorem four_vertex_two_missing_rows_min :
    ∀ E : EdgeCode, ∀ m : V → Fin 3,
      (Finset.univ.sum (fun v => (m v).val)) ≤ 2 →
      (∀ v, 1 + (m v).val ≤ (out E v).card) →
      ∃ v, (m v).val = 0 ∧ (out E v).card = 1 ∧ v ∈ good E := by
  decide

#print axioms four_vertex_local_good_structure
#print axioms four_vertex_two_missing_rows
#print axioms four_vertex_two_missing_rows_min

end SNC.SmallFour

