#!/usr/bin/env python3
"""Independent checker for saved n=17 to n=18 subdivision witnesses."""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"
WITNESS = ROOT / "all2-extension-k5-n17-to18.json.gz"
REPORT = ROOT / "verification_k5_all2_extension.json"


def read_gzip_json(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def check_caterpillar_tree(edges, degrees):
    n = len(degrees)
    assert len(edges) == n - 1
    adjacency = [set() for _ in range(n)]
    used = set()
    for raw_edge in edges:
        u, v = map(int, raw_edge)
        assert 0 <= u < n and 0 <= v < n and u != v
        edge = (min(u, v), max(u, v))
        assert edge not in used
        used.add(edge)
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert [len(row) for row in adjacency] == degrees

    reached, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adjacency[u] - reached:
            reached.add(v)
            stack.append(v)
    assert len(reached) == n

    backbone = [u for u, row in enumerate(adjacency) if len(row) >= 2]
    backbone_set = set(backbone)
    degrees_inside = [len(adjacency[u] & backbone_set) for u in backbone]
    assert len(backbone) >= 2
    assert all(value in (1, 2) for value in degrees_inside)
    assert degrees_inside.count(1) == 2
    assert sum(degrees_inside) // 2 == len(backbone) - 1
    return used


def safe_subdivision_edge(matrix_row, edges, selected):
    degrees = matrix_row
    adjacency = [set() for _ in degrees]
    for u, v in edges:
        u, v = int(u), int(v)
        adjacency[u].add(v)
        adjacency[v].add(u)
    backbone_degree = [sum(degrees[v] >= 2 for v in row) for row in adjacency]
    u, v = map(int, selected)
    normalized = tuple(sorted((u, v)))
    assert normalized in {tuple(sorted(map(int, edge))) for edge in edges}
    return (
        (degrees[u] >= 2 and degrees[v] >= 2)
        or (degrees[u] == 1 and degrees[v] >= 2 and backbone_degree[v] == 1)
        or (degrees[v] == 1 and degrees[u] >= 2 and backbone_degree[u] == 1)
    )


def main():
    source = read_gzip_json(SOURCE)
    witness_data = read_gzip_json(WITNESS)
    records, witnesses = source["records"], witness_data["witnesses"]
    assert len(records) == len(witnesses) == source["class_count"] == 81201
    assert witness_data["k"] == 5 and witness_data["source_n"] == 17 and witness_data["extended_n"] == 18

    verified = 0
    for idx, (record, witness) in enumerate(zip(records, witnesses)):
        assert record["class"] == witness["class"] == idx
        assert record["status"] == "solved"
        matrix, solution = record["matrix"], record["solution"]
        selected = witness["edges_by_tree"]
        assert len(selected) == 5

        endpoint_mask = 0
        for row, edges, edge in zip(matrix, solution, selected):
            assert safe_subdivision_edge(row, edges, edge), (idx, edge)
            u, v = map(int, edge)
            current = (1 << u) | (1 << v)
            assert endpoint_mask & current == 0, (idx, selected)
            endpoint_mask |= current

        global_edges = set()
        for row, edges, edge in zip(matrix, solution, selected):
            removed = tuple(sorted(map(int, edge)))
            lifted = [list(map(int, pair)) for pair in edges
                      if tuple(sorted(map(int, pair))) != removed]
            lifted.extend([[removed[0], 17], [removed[1], 17]])
            local_edges = check_caterpillar_tree(lifted, list(row) + [2])
            assert not global_edges.intersection(local_edges), (idx, local_edges & global_edges)
            global_edges.update(local_edges)
        verified += 1

    report = {
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "witness_sha256": hashlib.sha256(WITNESS.read_bytes()).hexdigest(),
        "n17_classes_checked": verified,
        "n18_all2_column_lifts_verified": verified,
        "checks": {
            "edge_is_in_source_tree": True,
            "edge_is_safe_for_caterpillar_subdivision": True,
            "five_selected_edges_are_vertex_disjoint": True,
            "lifted_degrees_are_exact": True,
            "lifted_trees_are_connected_and_caterpillars": True,
            "lifted_trees_are_pairwise_edge_disjoint": True,
        },
        "scope": "This verifies one explicit safe subdivision witness for each saved n=17 class. Combined with exhaustive n=17 orbit coverage, it covers every legal k=5,n=18 matrix with at least one all-2 column. It does not cover n=18 matrices with no all-2 column or claim a general all-2-column reduction.",
    }
    REPORT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
