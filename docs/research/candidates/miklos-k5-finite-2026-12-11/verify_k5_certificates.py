#!/usr/bin/env python3
"""Independent checks for the saved Miklos k=5, n=11/12 certificates."""
from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_11_12.json"
OUTPUT = ROOT / "verification_k5_11_12.json"


def canonical_key(matrix):
    k = len(matrix)
    cols = list(zip(*matrix))
    best = None
    for row_perm in itertools.permutations(range(k)):
        candidate = tuple(sorted(tuple(col[r] for r in row_perm) for col in cols))
        if best is None or candidate < best:
            best = candidate
    return best


def check_matrix(matrix, k, n):
    assert len(matrix) == k and all(len(row) == n for row in matrix)
    assert all(isinstance(d, int) and d > 0 for row in matrix for d in row)
    assert all(sum(row) == 2 * n - 2 for row in matrix)
    assert all(sum(matrix[r][c] == 1 for r in range(k)) <= 1 for c in range(n))
    excess = sum(max(d - 2, 0) for row in matrix for d in row)
    assert excess <= n - 2 * k
    return tuple(sorted(tuple(sorted((d for d in row if d >= 3), reverse=True)) for row in matrix))


def check_solution(matrix, solution, k, n, global_edges):
    assert len(solution) == k
    for r, edges in enumerate(solution):
        assert len(edges) == n - 1
        adj = [set() for _ in range(n)]
        local_edges = set()
        for edge in edges:
            assert len(edge) == 2
            u, v = edge
            assert isinstance(u, int) and isinstance(v, int) and 0 <= u < n and 0 <= v < n and u != v
            e = (min(u, v), max(u, v))
            assert e not in local_edges
            assert e not in global_edges
            local_edges.add(e)
            global_edges.add(e)
            adj[u].add(v)
            adj[v].add(u)

        assert [len(adj[v]) for v in range(n)] == matrix[r]
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in adj[u] - seen:
                seen.add(v)
                stack.append(v)
        assert len(seen) == n  # connected + n-1 simple edges implies a tree

        nonleaves = [v for v in range(n) if len(adj[v]) >= 2]
        if len(nonleaves) >= 2:
            induced_degrees = [len(adj[v] & set(nonleaves)) for v in nonleaves]
            induced_edges = sum(induced_degrees) // 2
            assert induced_edges == len(nonleaves) - 1
            assert induced_degrees.count(1) == 2
            assert all(d in (1, 2) for d in induced_degrees)


def profile_key(rows):
    return tuple(sorted(tuple(sorted(row, reverse=True)) for row in rows))


def expected_profiles(n):
    empty = ()
    if n == 11:
        return {
            profile_key([empty] * 5): 1,
            profile_key([(3,), empty, empty, empty, empty]): 1,
        }
    if n == 12:
        return {
            profile_key([empty] * 5): 1,
            profile_key([(3,), empty, empty, empty, empty]): 2,
            profile_key([(4,), empty, empty, empty, empty]): 1,
            profile_key([(3, 3), empty, empty, empty, empty]): 2,
            profile_key([(3,), (3,), empty, empty, empty]): 5,
        }
    raise AssertionError(n)


def main():
    data = json.loads(SOURCE.read_text(encoding="utf-8"))
    observed = {}
    seen_classes = {}
    certificate_trees = 0

    for n, field, expected_count in (
        (11, "n11_results", 2),
        (12, "n12_results", 11),
    ):
        rows = data[field]
        assert len(rows) == expected_count
        classes = set()
        prof_counts = Counter()
        for record in rows:
            assert record["solved"] is True
            matrix = record["matrix"]
            profile = check_matrix(matrix, 5, n)
            prof_counts[profile] += 1
            key = canonical_key(matrix)
            assert key not in classes, f"duplicate row/column class at n={n}, class={record['class']}"
            classes.add(key)
            # Edge-disjointness is required among the k trees for this matrix;
            # different degree matrices are independent instances.
            class_edge_sets = set()
            check_solution(matrix, record["edges"], 5, n, class_edge_sets)
            certificate_trees += 5
        assert dict(prof_counts) == expected_profiles(n), (n, prof_counts, expected_profiles(n))
        observed[str(n)] = {
            "matrix_classes": len(classes),
            "profile_class_counts": {"|".join(map(str, key)): value for key, value in prof_counts.items()},
            "solutions_verified": expected_count,
        }
        seen_classes[str(n)] = expected_count

    assert data["n11_count"] == 2
    assert data["n12_count"] == 11
    assert data["n12_solved"] == 11
    assert data["n12_failed_count"] == 0

    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    report = {
        "input": SOURCE.name,
        "input_sha256": digest,
        "independent_checks": {
            "n11_matrix_classes": seen_classes["11"],
            "n12_matrix_classes": seen_classes["12"],
            "canonical_duplicates": 0,
            "row_sums_and_positive_degrees": True,
            "no_common_leaf_condition": True,
            "all_saved_caterpillar_certificates": certificate_trees,
            "degree_sequences_match": True,
            "connected_with_n_minus_1_edges": True,
            "nonleaf_induced_path": True,
            "global_edge_disjointness": True,
        },
        "orders": observed,
        "scope": "This verifies all saved matrices and certificates and checks the stated degree-profile orbit counts; it does not prove the general k=5 conjecture for n>=13.",
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
