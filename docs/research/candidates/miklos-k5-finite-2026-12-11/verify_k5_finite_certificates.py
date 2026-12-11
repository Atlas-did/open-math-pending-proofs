#!/usr/bin/env python3
"""Standalone certificate checker for the k=5 finite probes (n>=13)."""
from __future__ import annotations

import hashlib
import gzip
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def profile(matrix):
    return tuple(sorted(tuple(sorted((d for d in row if d >= 3), reverse=True)) for row in matrix))


def canonical_key(matrix):
    k = len(matrix)
    cols = list(zip(*matrix))
    return min(tuple(sorted(tuple(col[r] for r in rp) for col in cols))
               for rp in itertools.permutations(range(k)))


def verify_matrix(matrix, n):
    assert len(matrix) == 5 and all(len(row) == n for row in matrix)
    assert all(type(d) is int and d >= 1 for row in matrix for d in row)
    assert all(sum(row) == 2 * n - 2 for row in matrix)
    assert all(sum(matrix[r][c] == 1 for r in range(5)) <= 1 for c in range(n))
    assert sum(max(d - 2, 0) for row in matrix for d in row) <= n - 10


def verify_solution(matrix, solution, n):
    assert len(solution) == 5
    used = set()
    for r, edges in enumerate(solution):
        assert len(edges) == n - 1
        adj = [set() for _ in range(n)]
        for uv in edges:
            assert len(uv) == 2
            u, v = uv
            assert type(u) is int and type(v) is int and 0 <= u < n and 0 <= v < n and u != v
            edge = (min(u, v), max(u, v))
            assert edge not in used, f"edge reused: {edge}"
            used.add(edge)
            adj[u].add(v); adj[v].add(u)
        assert [len(a) for a in adj] == matrix[r]
        seen, stack = {0}, [0]
        while stack:
            u = stack.pop()
            for v in adj[u] - seen:
                seen.add(v); stack.append(v)
        assert len(seen) == n
        backbone = [v for v in range(n) if len(adj[v]) >= 2]
        bset = set(backbone)
        induced_degrees = [len(adj[v] & bset) for v in backbone]
        assert len(backbone) >= 2
        assert all(d in (1, 2) for d in induced_degrees)
        assert induced_degrees.count(1) == 2
        assert sum(induced_degrees) // 2 == len(backbone) - 1


def main(n):
    source = ROOT / f"results_k5_{n}_milp.json"
    if not source.exists():
        source = source.with_suffix(source.suffix + ".gz")
    opener = gzip.open if source.suffix == ".gz" else open
    with opener(source, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    records = data["records"]
    matrices = data.get("matrices", [record["matrix"] for record in records])
    assert data["k"] == 5 and data["n"] == n
    assert data["class_count"] == len(matrices) == len(records) == data["processed_classes"]

    classes, profiles, certificates, path_classes = set(), Counter(), 0, 0
    for idx, (matrix, record) in enumerate(zip(matrices, records)):
        assert record["class"] == idx and record["matrix"] == matrix
        verify_matrix(matrix, n)
        key = canonical_key(matrix)
        assert key not in classes, f"duplicate row/column orbit: class {idx}"
        classes.add(key)
        p = profile(matrix)
        profiles[p] += 1
        if "shape_profile" in record:
            saved_profile = tuple(tuple(shape) for shape in record["shape_profile"])
            assert saved_profile == p

        is_all_path = all(d <= 2 for row in matrix for d in row)
        if record["status"] == "covered_by_Lemma_2_4":
            assert is_all_path
            assert record["solution"] is None
            path_classes += 1
        else:
            assert record["status"] == "solved", (idx, record["status"], record.get("message"))
            verify_solution(matrix, record["solution"], n)
            certificates += 1

    assert path_classes == (1 if n in (13, 14) else 0)
    result = {
        "input": source.name,
        "input_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "n": n,
        "class_count": len(classes),
        "profile_class_counts": {str(k): v for k, v in sorted(profiles.items())},
        "independent_checks": {
            "duplicate_orbits": 0,
            "tree_degree_matrix_conditions": True,
            "explicit_certificates_checked": certificates,
            "all_path_class_covered_by_paper_lemma_2_4": path_classes,
            "exact_degree_sequences": True,
            "connected_with_n_minus_1_edges": True,
            "nonleaf_vertices_induce_a_path": True,
            "global_edge_disjointness": True,
        },
        "scope": f"Every class emitted by the exhaustive column-type enumerator for k=5,n={n} was checked; this is finite evidence only and does not settle other n.",
    }
    output = ROOT / f"verification_k5_{n}.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main(int(sys.argv[1]))
