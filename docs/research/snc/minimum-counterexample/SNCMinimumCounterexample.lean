import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Card

/-!
The q = r = 1 instance of Sadhukhan--Sen, arXiv:2606.30588v2,
Theorem 1.2 / Section 3. This is a reproduction of their construction.
There are four cyclically joined blocks of sizes 1, 5, 4, 11.
The unique minimum-outdegree vertex has outdegree 5 and exact second
outdegree 4. Thus the minimum-outdegree strengthening of SNC is false
in general. This does not refute SNC or settle the delta = 4 case.
-/

namespace SNCMinimumCounterexample

def adjBool (u v : Fin 21) : Bool :=
  if u.val = 0 then decide (1 ≤ v.val ∧ v.val ≤ 5)
  else if u.val ≤ 5 then
    decide ((1 ≤ v.val ∧ v.val ≤ 5 ∧
      1 ≤ (v.val + 5 - u.val) % 5 ∧ (v.val + 5 - u.val) % 5 ≤ 2) ∨
      (6 ≤ v.val ∧ v.val ≤ 9))
  else if u.val ≤ 9 then
    decide ((6 ≤ v.val ∧ v.val ≤ 9 ∧ (v.val + 4 - u.val) % 4 = 1) ∨
      10 ≤ v.val)
  else
    decide (v.val = 0 ∨ (10 ≤ v.val ∧
      1 ≤ (v.val + 11 - u.val) % 11 ∧ (v.val + 11 - u.val) % 11 ≤ 5))

def graph : Digraph (Fin 21) := Digraph.mk' adjBool

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel (Digraph.mk' adjBool).Adj)

def outDegree (v : Fin 21) : ℕ :=
  (Finset.univ.filter (fun w => graph.Adj v w)).card

def secondOutDegree (v : Fin 21) : ℕ :=
  (Finset.univ.filter (fun w =>
    w ≠ v ∧ ¬ graph.Adj v w ∧ ∃ u, graph.Adj v u ∧ graph.Adj u w)).card

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem oriented : ∀ u v, graph.Adj u v → ¬ graph.Adj v u := by decide

theorem outDegree_table : ∀ v : Fin 21,
    outDegree v = if v.val = 0 then 5 else if v.val ≤ 5 then 6
      else if v.val ≤ 9 then 12 else 6 := by decide

theorem secondOutDegree_table : ∀ v : Fin 21,
    secondOutDegree v = if v.val = 0 then 4 else if v.val ≤ 5 then 13
      else if v.val ≤ 9 then 2 else 10 := by decide

theorem minimum_is_five : outDegree 0 = 5 ∧ ∀ v, 5 ≤ outDegree v := by decide

theorem unique_minimum : ∀ v : Fin 21, outDegree v = 5 ↔ v = 0 := by decide

theorem no_minimum_seymour :
    ¬ ∃ v : Fin 21, outDegree v = 5 ∧ outDegree v ≤ secondOutDegree v := by
  rintro ⟨v, hv, hgood⟩
  have hz := (unique_minimum v).mp hv
  subst v
  exact (by decide : ¬ outDegree 0 ≤ secondOutDegree 0) hgood

#print axioms oriented
#print axioms minimum_is_five
#print axioms unique_minimum
#print axioms no_minimum_seymour

end SNCMinimumCounterexample
