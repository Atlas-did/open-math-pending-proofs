import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The truncated icosahedron C60 has no 8-cycle. The finite computation
checks closed trails; the bridge to Mathlib IsCycle is proved below.
This file does not formalize the geometric fullerene identification. -/
namespace TruncatedIcosahedron60
open SimpleGraph

def neighbors (v : Fin 60) : List (Fin 60) :=
  match v.val with
  | 0 => [1, 3, 5]
  | 1 => [0, 4, 25]
  | 2 => [3, 4, 35]
  | 3 => [0, 2, 40]
  | 4 => [1, 2, 55]
  | 5 => [0, 7, 9]
  | 6 => [8, 9, 10]
  | 7 => [5, 8, 26]
  | 8 => [6, 7, 30]
  | 9 => [5, 6, 41]
  | 10 => [6, 12, 13]
  | 11 => [12, 14, 15]
  | 12 => [10, 11, 31]
  | 13 => [10, 14, 42]
  | 14 => [11, 13, 45]
  | 15 => [11, 17, 18]
  | 16 => [17, 19, 20]
  | 17 => [15, 16, 32]
  | 18 => [15, 19, 46]
  | 19 => [16, 18, 50]
  | 20 => [16, 22, 23]
  | 21 => [22, 24, 27]
  | 22 => [20, 21, 33]
  | 23 => [20, 24, 51]
  | 24 => [21, 23, 56]
  | 25 => [1, 26, 29]
  | 26 => [7, 25, 28]
  | 27 => [21, 28, 29]
  | 28 => [26, 27, 34]
  | 29 => [25, 27, 57]
  | 30 => [8, 31, 34]
  | 31 => [12, 30, 32]
  | 32 => [17, 31, 33]
  | 33 => [22, 32, 34]
  | 34 => [28, 30, 33]
  | 35 => [2, 36, 39]
  | 36 => [35, 37, 43]
  | 37 => [36, 38, 47]
  | 38 => [37, 39, 52]
  | 39 => [35, 38, 58]
  | 40 => [3, 41, 43]
  | 41 => [9, 40, 42]
  | 42 => [13, 41, 44]
  | 43 => [36, 40, 44]
  | 44 => [42, 43, 48]
  | 45 => [14, 46, 48]
  | 46 => [18, 45, 49]
  | 47 => [37, 48, 49]
  | 48 => [44, 45, 47]
  | 49 => [46, 47, 53]
  | 50 => [19, 51, 53]
  | 51 => [23, 50, 54]
  | 52 => [38, 53, 54]
  | 53 => [49, 50, 52]
  | 54 => [51, 52, 59]
  | 55 => [4, 57, 58]
  | 56 => [24, 57, 59]
  | 57 => [29, 55, 56]
  | 58 => [39, 55, 59]
  | 59 => [54, 56, 58]
  | _ => []

private lemma neighbors_symm : ∀ u v : Fin 60, v ∈ neighbors u → u ∈ neighbors v := by decide
private lemma neighbors_irrefl : ∀ u : Fin 60, u ∉ neighbors u := by decide

def graph : SimpleGraph (Fin 60) where
  Adj u v := v ∈ neighbors u
  symm := ⟨neighbors_symm⟩
  loopless := ⟨neighbors_irrefl⟩

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∈ _))

theorem cubic : ∀ v : Fin 60, graph.degree v = 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have heq : graph.neighborFinset v = (neighbors v).toFinset := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    rfl
  rw [heq]
  have h : ∀ u : Fin 60, (neighbors u).toFinset.card = 3 := by decide
  exact h v

/-- Search for a trail continuation of exactly n edges, avoiding used edges. -/
def reachesTrail (cur target : Fin 60) (used : List (Sym2 (Fin 60))) : Nat → Bool
  | 0 => cur == target
  | n + 1 => (neighbors cur).any fun next =>
      !(used.contains s(cur,next)) && reachesTrail next target (s(cur,next) :: used) n

lemma trail_reaches {u v : Fin 60} (p : graph.Walk u v)
    (hp : p.IsTrail) (used : List (Sym2 (Fin 60)))
    (hfree : ∀ e ∈ p.edges, e ∉ used) :
    reachesTrail u v used p.length = true := by
  induction p generalizing used with
  | nil => simp [reachesTrail]
  | @cons u w v huw q ih =>
    obtain ⟨hq, he⟩ := (Walk.isTrail_cons huw q).mp hp
    have hhead : s(u,w) ∉ used := hfree _ (by simp [Walk.edges_cons])
    have htail : ∀ e ∈ q.edges, e ∉ s(u,w) :: used := by
      intro e hem
      simp only [List.mem_cons, not_or]
      exact ⟨fun eq => he (eq ▸ hem), hfree e (by simp [Walk.edges_cons, hem])⟩
    simp only [Walk.length_cons, reachesTrail, List.any_eq_true]
    refine ⟨w, huw, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨by simpa using hhead, ih hq _ htail⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_eight_step_trail :
    ∀ u : Fin 60, reachesTrail u u [] 8 = false := by decide

theorem no_C8 (u : Fin 60) (p : graph.Walk u u) (hp : p.IsCycle) :
    p.length ≠ 8 := by
  intro hlen
  have hyes := trail_reaches p hp.isTrail [] (by simp)
  rw [hlen, no_eight_step_trail u] at hyes
  cases hyes

#print axioms cubic
#print axioms no_C8
end TruncatedIcosahedron60
