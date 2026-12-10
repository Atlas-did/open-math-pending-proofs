import Mathlib

/-!
# Markström 24 中的一条显式 16-环

顶点 0..23 与 House of Graphs 51419 的邻接表一致。
本文件只检查：所列 16 个顶点互异，且相邻顶点对都是图中的边。
-/

namespace Markstrom24

def edges : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 18), (1, 19), (2, 21), (2, 22), (3, 20), (3, 23), (4, 6), (4, 10), (4, 12), (5, 6), (5, 9), (5, 11), (6, 12), (7, 8), (7, 13), (7, 14), (8, 10), (8, 17), (9, 11), (9, 15), (10, 17), (11, 16), (12, 16), (13, 14), (13, 15), (14, 19), (15, 18), (16, 21), (17, 20), (18, 19), (20, 23), (21, 22), (22, 23)]

def E : List (Nat × Nat) := edges.map (fun e => (min e.1 e.2, max e.1 e.2))

def cyc : List Nat := [0, 3, 23, 22, 21, 16, 12, 6, 5, 11, 9, 15, 13, 14, 19, 1]

def stepOk (a b : Nat) : Bool := E.contains (min a b, max a b)

def closed : Bool := (cyc.zip (cyc.drop 1 ++ [cyc.headD 0])).all (fun p => stepOk p.1 p.2)

theorem markstrom_c16 :
    cyc.length = 16 ∧ cyc.eraseDups.length = 16 ∧ closed = true := by
  decide

end Markstrom24

#print axioms Markstrom24.markstrom_c16
