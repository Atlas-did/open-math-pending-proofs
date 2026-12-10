#!/usr/bin/env python3
"""Cross-check the two cycle counting conventions (D006)."""
import sys, networkx as nx
sys.stdout.reconfigure(encoding="utf-8")

def count_any_start(G, L):
    adj = {v: set(G.neighbors(v)) for v in G}
    raw = 0
    for s in G:
        stack = [(s, [s], {s})]
        while stack:
            v, path, seen = stack.pop()
            for w in adj[v]:
                if w == s and len(path) == L:
                    raw += 1
                elif w not in seen and len(path) < L:
                    stack.append((w, path + [w], seen | {w}))
    return raw // (2 * L)

def count_min_start(G, L):
    adj = {v: set(G.neighbors(v)) for v in G}
    raw = 0
    for s in G:
        stack = [(s, [s], {s})]
        while stack:
            v, path, seen = stack.pop()
            for w in adj[v]:
                if w == s and len(path) == L:
                    raw += 1
                elif w > s and w not in seen and len(path) < L:
                    stack.append((w, path + [w], seen | {w}))
    return raw // 2

assert len(sys.argv) > 1
for path in sys.argv[1:]:
    G = nx.read_graph6(path) if path.endswith(".g6") else nx.from_graph6_bytes(open(path, "rb").read().strip())
    for L in (4, 8, 16):
        a, b = count_any_start(G, L), count_min_start(G, L)
        assert a == b, (path, L, a, b)
    print(path, "ok", {L: count_any_start(G, L) for L in (4, 8, 16)})
