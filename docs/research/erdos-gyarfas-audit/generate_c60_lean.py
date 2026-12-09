import argparse
from pathlib import Path
import audit_graphs as a
g,_=a.truncated_icosahedron()
rows=[]
for v in range(60):
    ns=', '.join(str(x) for x in sorted(g[v]))
    rows.append(f'  | {v} => [{ns}]')
source='''import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The truncated icosahedron C60 has no 8-cycle. The finite computation
checks closed trails; the bridge to Mathlib IsCycle is proved below.
This file does not formalize the geometric fullerene identification. -/
namespace TruncatedIcosahedron60
open SimpleGraph

def neighbors (v : Fin 60) : List (Fin 60) :=
  match v.val with
ROWS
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
'''.replace('ROWS','\n'.join(rows))
parser=argparse.ArgumentParser(description='Generate a standalone Lean C60 short-trail certificate.')
parser.add_argument('--output',type=Path,default=Path(__file__).parent/'TruncatedIcosahedron60.lean')
dest=parser.parse_args().output
dest.write_text(source,encoding='utf-8')
print(dest)
