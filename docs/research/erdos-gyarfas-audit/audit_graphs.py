"""Independent, exhaustive short-cycle audit. No SAT solver is trusted.

Run: python D:/MathResearch/work/eg-review-2026-12-09/audit_graphs.py
Uses NetworkX only for graph construction, embeddings and connectivity.
"""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
import networkx as nx

OUT = Path(__file__).resolve().parent
REFS = Path(__file__).resolve().parent / 'data'


def short_cycles(g, max_length=16):
    """Every undirected simple cycle once: minimum root, first < last."""
    adj = [sorted(g[v]) for v in range(len(g))]
    counts = Counter()
    witnesses = {}
    calls = 0
    for root in range(len(g)):
        path = [root]
        def dfs(v, mask):
            nonlocal calls
            calls += 1
            for w in adj[v]:
                if w == root:
                    if len(path) >= 3 and path[1] < path[-1]:
                        size = len(path)
                        counts[size] += 1
                        witnesses.setdefault(size, list(path))
                elif w > root and not (mask >> w) & 1 and len(path) < max_length:
                    path.append(w)
                    dfs(w, mask | (1 << w))
                    path.pop()
        dfs(root, 1 << root)
    return {'cycle_counts': dict(sorted(counts.items())),
            'first_witnesses': witnesses, 'dfs_calls': calls,
            'exhaustive_max_length': max_length}


def truncated_icosahedron():
    base = nx.icosahedral_graph()
    planar, embedding = nx.check_planarity(base)
    assert planar
    g = nx.Graph()
    for v in sorted(base):
        around = list(embedding.neighbors_cw_order(v))
        for i, w in enumerate(around):
            g.add_edge((v, w), (v, around[(i + 1) % len(around)]))
            g.add_edge((v, w), (w, v))
    nodes = sorted(g)
    mapping = {v: i for i, v in enumerate(nodes)}
    return nx.relabel_nodes(g, mapping), nodes


def cube_h7():
    """Cube base, u-port on the x xor 1 perfect matching (no pentagons)."""
    base = nx.Graph((v, v ^ bit) for v in range(8) for bit in (1, 2, 4))
    h7 = [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
    g = nx.Graph()
    attachment = {}
    for v in base:
        g.add_edges_from((7*v+a, 7*v+b) for a,b in h7)
        other = sorted(w for w in base[v] if w != (v ^ 1))
        attachment[v] = {v ^ 1: 0, other[0]: 1, other[1]: 2}
    for u,v in base.edges():
        g.add_edge(7*u+attachment[u][v], 7*v+attachment[v][u])
    return g


def audit(name, g):
    assert set(g) == set(range(len(g))) and nx.number_of_selfloops(g) == 0
    planar, emb = nx.check_planarity(g)
    faces = []
    if planar:
        visited = set()
        for u, v in emb.edges():
            if (u, v) not in visited:
                faces.append(emb.traverse_face(u, v, visited))
    r = {'name': name, 'vertices': len(g), 'edges': len(g.edges),
         'degree_set': sorted(set(dict(g.degree).values())),
         'connected': nx.is_connected(g), 'planar': planar,
         'vertex_connectivity': nx.node_connectivity(g),
         'face_lengths': dict(sorted(Counter(map(len, faces)).items()))}
    r.update(short_cycles(g))
    data = nx.to_graph6_bytes(g, header=False)
    if name in ('truncated_icosahedron_c60', 'cube_h7_56'):
        (OUT / 'data').mkdir(exist_ok=True)
        (OUT / 'data' / (name + '.g6')).write_bytes(data)
    r['graph6_sha256'] = hashlib.sha256(data).hexdigest()
    r['checked_powers'] = {str(k): r['cycle_counts'].get(k, 0) for k in (4, 8, 16)}
    return r


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refs-dir', type=Path, default=REFS)
    args = parser.parse_args()
    c60, labels = truncated_icosahedron()
    assert len(c60) == 60 and c60.number_of_edges() == 90
    cases = [('truncated_icosahedron_c60', c60), ('cube_h7_56', cube_h7())]
    for name, filename in [('devallibus104', 'planar_n104_k3_canonical.g6'),
                           ('c24_h7_168', 'c24_h7_168.g6')]:
        data = (args.refs_dir / filename).read_bytes().strip().split()[0]
        cases.append((name, nx.from_graph6_bytes(data)))
    reports = []
    for name, g in cases:
        r = audit(name, g)
        reports.append(r)
        print(json.dumps(r, ensure_ascii=False), flush=True)
    record = {'method': 'exhaustive simple-path DFS, unique cycle representative',
              'is_lean_proof': False, 'reports': reports,
              'c60_labels': labels,
              'scope': 'Exhaustive only through 16; no claim about longer cycle absence.'}
    (OUT / 'short-cycle-audit.json').write_text(json.dumps(record, indent=2) + '\n', encoding='utf-8')
