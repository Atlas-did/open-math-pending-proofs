#!/usr/bin/env python3
"""Independent checker for the exact k=5, n=13 enumeration and certificates."""
from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_13_milp.json"
ENUMERATOR = ROOT / "probe_k5.py"
SOLVER = ROOT / "solve_k5_milp.py"
OUTPUT = ROOT / "verification_k5_13.json"


def profile(matrix):
    return tuple(sorted(tuple(sorted((d for d in row if d >= 3), reverse=True)) for row in matrix))


def canonical_key(matrix):
    k = len(matrix)
    cols = list(zip(*matrix))
    return min(tuple(sorted(tuple(col[r] for r in rp) for col in cols))
               for rp in itertools.permutations(range(k)))


def check_matrix(matrix):
    assert len(matrix) == 5 and all(len(row) == 13 for row in matrix)
    assert all(type(d) is int and d >= 1 for row in matrix for d in row)
    assert all(sum(row) == 24 for row in matrix)
    assert all(sum(matrix[r][c] == 1 for r in range(5)) <= 1 for c in range(13))
    assert sum(max(d - 2, 0) for row in matrix for d in row) <= 3


def check_solution(matrix, solution):
    assert len(solution) == 5
    used = set()
    for r, edges in enumerate(solution):
        assert len(edges) == 12
        adj = [set() for _ in range(13)]
        for uv in edges:
            assert len(uv) == 2
            u, v = uv
            assert type(u) is int and type(v) is int and 0 <= u < 13 and 0 <= v < 13 and u != v
            e = (min(u, v), max(u, v))
            assert e not in used, f"reused edge {e}"
            used.add(e)
            adj[u].add(v); adj[v].add(u)
        assert [len(a) for a in adj] == matrix[r]
        reached, todo = {0}, [0]
        while todo:
            u = todo.pop()
            for v in adj[u] - reached:
                reached.add(v); todo.append(v)
        assert len(reached) == 13
        backbone = [v for v in range(13) if len(adj[v]) >= 2]
        bset = set(backbone)
        induced = [len(adj[v] & bset) for v in backbone]
        assert len(backbone) >= 2
        assert all(d in (1, 2) for d in induced) and induced.count(1) == 2
        assert sum(induced) // 2 == len(backbone) - 1


def main():
    data = json.loads(SOURCE.read_text(encoding="utf-8"))
    records = data["records"]
    assert data["class_count"] == data["processed_classes"] == 54
    assert len(records) == 54
    assert data["enumerator_sha256"] == hashlib.sha256(ENUMERATOR.read_bytes()).hexdigest()
    assert data["solver_sha256"] == hashlib.sha256(SOLVER.read_bytes()).hexdigest()

    expected_profiles = {
        ((), (), (), (), ()): 1,
        ((), (), (), (), (3,)): 2,
        ((), (), (), (), (3, 3)): 3,
        ((), (), (), (), (3, 3, 3)): 2,
        ((), (), (), (), (4,)): 2,
        ((), (), (), (), (4, 3)): 2,
        ((), (), (), (), (5,)): 1,
        ((), (), (), (3,), (3,)): 8,
        ((), (), (), (3,), (3, 3)): 13,
        ((), (), (), (3,), (4,)): 6,
        ((), (), (3,), (3,), (3,)): 14,
    }
    observed_profiles = Counter()
    canonical_classes = set()
    certificates = 0
    all_path_classes = 0

    for idx, record in enumerate(records):
        assert record["class"] == idx
        matrix = record["matrix"]
        check_matrix(matrix)
        key = canonical_key(matrix)
        assert key not in canonical_classes, f"duplicate orbit {idx}"
        canonical_classes.add(key)
        p = profile(matrix)
        observed_profiles[p] += 1
        saved_profile = tuple(tuple(shape) for shape in record["shape_profile"])
        assert saved_profile == p

        if record["status"] == "covered_by_Lemma_2_4":
            assert all(d <= 2 for row in matrix for d in row)
            assert record["solution"] is None
            all_path_classes += 1
        else:
            assert record["status"] == "solved", (idx, record["status"], record.get("message"))
            check_solution(matrix, record["solution"])
            certificates += 1

    assert observed_profiles == expected_profiles
    assert all_path_classes == 1 and certificates == 53
    report = {
        "input": SOURCE.name,
        "input_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "independent_checks": {
            "matrix_classes": len(canonical_classes),
            "duplicate_orbits": 0,
            "profile_counts_match_expected": True,
            "tree_degree_matrix_conditions": True,
            "certified_realizations": certificates,
            "all_path_class_covered_by_paper_lemma_2_4": all_path_classes,
            "degree_sequences_exact": True,
            "connected_with_n_minus_1_edges": True,
            "nonleaf_vertices_induce_path": True,
            "global_edge_disjointness": True,
        },
        "scope": "All 54 row/column-equivalence classes emitted by the exhaustive column-type enumerator were checked; 53 received explicit caterpillar certificates and the all-path class uses the paper's Lemma 2.4. This is a finite k=5, n=13 result, not a proof for n=14..18 or all k=5.",
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
