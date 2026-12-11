#!/usr/bin/env python3
"""Certify the all-2-column extension from k=5,n=17 to n=18.

For each saved n=17 degree matrix and caterpillar packing, find one edge per
tree with pairwise disjoint endpoints. Subdividing those five edges by a
common new vertex creates a valid n=18 packing for the matrix with a new
all-2 column. This is a finite certificate-driven result; it does not claim
the same property for arbitrary n or arbitrary edge choices.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"
WITNESS = ROOT / "all2-extension-k5-n17-to18.json.gz"
REPORT = ROOT / "verification_k5_all2_extension.json"


def read_solution_classes():
    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    assert data["k"] == 5 and data["n"] == 17
    assert data["class_count"] == data["processed_classes"] == 81201
    return data


def find_rainbow_matching(matrix, solution):
    """Return safe subdivision edges, one per tree, with disjoint endpoints.

    A backbone edge is always safe to subdivide. A leaf-leg edge is safe only
    when its backbone endpoint is an endpoint of the old backbone path;
    otherwise the new degree-2 vertex would create a third nonleaf neighbor.
    """
    candidates = []
    for degrees, edges in zip(matrix, solution):
        backbone_neighbors = [
            sum(degrees[v] >= 2 for v in adjacency)
            for u, adjacency in enumerate(_adjacency(edges, len(degrees)))
        ]
        row = []
        for uv in edges:
            u, v = map(int, uv)
            safe = (degrees[u] >= 2 and degrees[v] >= 2) or (
                degrees[u] == 1 and degrees[v] >= 2 and backbone_neighbors[v] == 1
            ) or (
                degrees[v] == 1 and degrees[u] >= 2 and backbone_neighbors[u] == 1
            )
            if not safe:
                continue
            row.append(((1 << u) | (1 << v), (u, v)))
        candidates.append(row)

    chosen = [None] * len(candidates)
    full = (1 << len(candidates)) - 1
    dead = set()

    def search(remaining, used_vertices):
        if remaining == 0:
            return True
        state = (remaining, used_vertices)
        if state in dead:
            return False

        best_row, best_available = None, None
        for row, edges in enumerate(candidates):
            if (remaining >> row) & 1:
                available = [(mask, edge) for mask, edge in edges if not (mask & used_vertices)]
                if not available:
                    dead.add(state)
                    return False
                if best_available is None or len(available) < len(best_available):
                    best_row, best_available = row, available
                    if len(best_available) == 1:
                        break

        next_remaining = remaining & ~(1 << best_row)
        for mask, edge in best_available:
            chosen[best_row] = edge
            if search(next_remaining, used_vertices | mask):
                return True
        chosen[best_row] = None
        dead.add(state)
        return False

    if not search(full, 0):
        return None
    return [list(edge) for edge in chosen]


def _adjacency(edges, n):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        u, v = int(u), int(v)
        adj[u].add(v)
        adj[v].add(u)
    return adj


def check_tree(edges, expected_degrees):
    n = len(expected_degrees)
    assert len(edges) == n - 1
    adj = [set() for _ in range(n)]
    local = set()
    for edge in edges:
        u, v = map(int, edge)
        assert 0 <= u < n and 0 <= v < n and u != v
        e = (min(u, v), max(u, v))
        assert e not in local
        local.add(e)
        adj[u].add(v)
        adj[v].add(u)

    assert [len(row) for row in adj] == expected_degrees
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u] - seen:
            seen.add(v)
            stack.append(v)
    assert len(seen) == n

    backbone = [v for v, neighbors in enumerate(adj) if len(neighbors) >= 2]
    backbone_set = set(backbone)
    induced_degrees = [len(adj[v] & backbone_set) for v in backbone]
    assert len(backbone) >= 2
    assert all(degree in (1, 2) for degree in induced_degrees), induced_degrees
    assert induced_degrees.count(1) == 2
    assert sum(induced_degrees) // 2 == len(backbone) - 1
    return local


def lift_and_check(matrix, solution, matching):
    assert len(matrix) == len(solution) == len(matching) == 5
    chosen_masks = []
    for row_edges, selected in zip(solution, matching):
        edge = tuple(map(int, selected))
        normalized = tuple(sorted(edge))
        old = {tuple(sorted(map(int, pair))) for pair in row_edges}
        assert normalized in old
        chosen_masks.append((1 << normalized[0]) | (1 << normalized[1]))
    for i in range(5):
        for j in range(i + 1, 5):
            assert chosen_masks[i] & chosen_masks[j] == 0

    global_edges = set()
    for row, row_edges, selected in zip(matrix, solution, matching):
        removed = tuple(sorted(map(int, selected)))
        lifted = [list(map(int, edge)) for edge in row_edges
                  if tuple(sorted(map(int, edge))) != removed]
        lifted.extend([[removed[0], 17], [removed[1], 17]])
        local_edges = check_tree(lifted, list(row) + [2])
        assert not (global_edges & local_edges)
        global_edges.update(local_edges)


def main():
    started = time.perf_counter()
    data = read_solution_classes()
    witnesses = []
    for idx, record in enumerate(data["records"]):
        assert record["class"] == idx and record["status"] == "solved"
        matrix, solution = record["matrix"], record["solution"]
        matching = find_rainbow_matching(matrix, solution)
        assert matching is not None, f"no matching in saved class {idx}"
        try:
            lift_and_check(matrix, solution, matching)
        except AssertionError as error:
            raise AssertionError(f"lift check failed in source class {idx}: {error}") from error
        witnesses.append({"class": idx, "edges_by_tree": matching})
        if (idx + 1) % 10000 == 0:
            print(f"checked {idx + 1}/81201", flush=True)

    with gzip.open(WITNESS, "wt", encoding="utf-8", compresslevel=9) as stream:
        json.dump({"k": 5, "source_n": 17, "extended_n": 18,
                   "class_count": len(witnesses), "witnesses": witnesses},
                  stream, separators=(",", ":"))

    report = {
        "source": SOURCE.name,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "witnesses": WITNESS.name,
        "witnesses_sha256": hashlib.sha256(WITNESS.read_bytes()).hexdigest(),
        "source_classes": len(witnesses),
        "classes_with_rainbow_edge_matching": len(witnesses),
        "all_common-2_column_lifts_checked": True,
        "checks": {
            "selected_edges_belong_to_their_tree": True,
            "selected_edges_have_pairwise_disjoint_endpoints": True,
            "lifted_degree_rows_are_exact": True,
            "lifted_trees_are_connected_with_n_minus_1_edges": True,
            "lifted_backbones_are_paths": True,
            "lifted_trees_are_pairwise_edge_disjoint": True,
        },
        "scope": "Every n=17 row/column class in the saved complete catalogue has a checked packing whose five selected edges can be subdivided by a new common vertex. Therefore every n=18 legal matrix with at least one all-2 column is realizable, assuming the n=17 class catalogue is exhaustive. This is specific to k=5 and this finite transition; it is not the invalid arbitrary-edge reduction and does not cover n=18 matrices with no all-2 column.",
        "elapsed_seconds": round(time.perf_counter() - started, 3),
    }
    REPORT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
