#!/usr/bin/env python3
"""Generate a bounded one-root C16 Boolean-search Lean probe, not a full graph theorem."""
import argparse
import hashlib
from pathlib import Path
import networkx as nx

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--graph', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
if args.output.exists():
    parser.error('output must be new')
data = args.graph.read_bytes()
graph = nx.from_graph6_bytes(data.strip().split()[0])
n = len(graph)
assert set(graph) == set(range(n))
rows = '\n'.join('  | ' + str(v) + ' => [' + ', '.join(map(str, sorted(graph[v]))) + ']'
                 for v in range(n))
source = '''import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.Basic

/-! Performance probe only: a Boolean simple-path search from root 0.
This does not prove absence of C16 at every vertex, nor provide a Mathlib
Walk.IsCycle soundness bridge or a formal identification of the graph data.
Input graph6 SHA256: HASH -/
namespace EGC16Probe

def neighbors (v : Fin SIZE) : List (Fin SIZE) :=
  match v.val with
ROWS
  | _ => []

def search (cur target : Fin SIZE) (used : List (Fin SIZE)) : Nat → Bool
  | 0 => cur == target
  | k + 1 => (neighbors cur).any fun next =>
      if k = 0 then next == target
      else !(used.contains next) && search next target (next :: used) k

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem root_zero_search : search 0 0 [0] 16 = false := by decide

#print axioms root_zero_search
end EGC16Probe
'''.replace('SIZE', str(n)).replace('ROWS', rows).replace('HASH', hashlib.sha256(data).hexdigest())
args.output.write_text(source, encoding='utf-8')
print(args.output)
