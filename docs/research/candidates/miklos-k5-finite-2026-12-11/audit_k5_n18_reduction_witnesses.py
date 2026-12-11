#!/usr/bin/env python3
"""Independent audit of merged n=18 Lemma 4.3/4.5 construction witnesses."""
from __future__ import annotations

import gzip
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"
WITNESSES = ROOT / "n18-noall2-lemma45-witnesses.json.gz"
OUTPUT = ROOT / "audit-k5-n18-reduction-witnesses.json"


def canonical_key(matrix):
    columns = list(zip(*matrix))
    special = [column for column in columns if any(value >= 3 for value in column)]
    base_leaves = tuple(
        sum(column[row] == 1 for column in columns if all(value <= 2 for value in column))
        for row in range(5)
    )
    return min(
        (
            tuple(sorted(tuple(column[permutation[row]] for row in range(5)) for column in special)),
            tuple(base_leaves[permutation[row]] for row in range(5)),
        )
        for permutation in itertools.permutations(range(5))
    )


def check_tree(edges, degree_row):
    assert len(degree_row) == 18
    assert len(edges) == 17
    adjacency = [set() for _ in range(18)]
    edge_set = set()
    for raw in edges:
        u, v = map(int, raw)
        assert 0 <= u < 18 and 0 <= v < 18 and u != v
        edge = (min(u, v), max(u, v))
        assert edge not in edge_set
        edge_set.add(edge)
        adjacency[u].add(v)
        adjacency[v].add(u)
    assert [len(row) for row in adjacency] == degree_row
    reached, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adjacency[u] - reached:
            reached.add(v)
            stack.append(v)
    assert len(reached) == 18

    backbone = {u for u, degree in enumerate(degree_row) if degree >= 2}
    induced_degrees = [len(adjacency[u] & backbone) for u in backbone]
    assert len(backbone) >= 2
    assert all(value in (1, 2) for value in induced_degrees)
    assert induced_degrees.count(1) == 2
    assert sum(induced_degrees) // 2 == len(backbone) - 1
    return edge_set


def safe_path_edges(degrees, edges):
    adjacency = [set() for _ in degrees]
    for u, v in edges:
        u, v = int(u), int(v)
        adjacency[u].add(v)
        adjacency[v].add(u)
    backbone = {v for v, degree in enumerate(degrees) if degree >= 2}
    inside_degree = {v: len(adjacency[v] & backbone) for v in backbone}
    endpoints = {v for v in backbone if inside_degree[v] == 1}
    result = set()
    for v in backbone:
        for u in adjacency[v] & backbone:
            if u > v:
                result.add((v, u))
    for v in endpoints:
        for u in adjacency[v] - backbone:
            result.add((min(u, v), max(u, v)))
    return result


def main():
    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        source = json.load(stream)
    with gzip.open(WITNESSES, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    assert source["k"] == 5 and source["n"] == 17 and source["class_count"] == 81201
    assert data["k"] == 5 and data["n"] == 18
    assert data["source_catalog_sha256"] == hashlib.sha256(SOURCE.read_bytes()).hexdigest()

    source_records = source["records"]
    witnesses = data["witnesses"]
    assert len(witnesses) == 400221
    seen_keys = set()
    excess_counts = Counter()
    endpoint_condition_count = 0
    safe_condition_count = 0

    for index, item in enumerate(witnesses):
        matrix = item["matrix"]
        solution = item["solution"]
        origin = item["source"]
        source_index, row, vertex = origin["source_class"], origin["row"], origin["vertex"]
        assert 0 <= source_index < len(source_records)
        record = source_records[source_index]
        assert record["status"] == "solved"
        assert 0 <= row < 5 and 0 <= vertex < 17

        source_matrix = record["matrix"]
        expected_source_row = list(source_matrix[row])
        expected_source_row[vertex] += 1
        assert matrix[row][:17] == expected_source_row
        for r in range(5):
            if r != row:
                assert matrix[r][:17] == source_matrix[r]
        assert matrix[row][vertex] == source_matrix[row][vertex] + 1
        assert matrix[row][vertex] >= 3
        assert all(matrix[r][17] == (1 if r == row else 2) for r in range(5))
        assert all(len(values) == 18 and min(values) >= 1 and sum(values) == 34 for values in matrix)
        assert all(sum(matrix[r][c] == 1 for r in range(5)) <= 1 for c in range(18))
        assert not any(all(matrix[r][c] == 2 for r in range(5)) for c in range(18))

        key = tupleize(item["key"])
        assert canonical_key(matrix) == key
        assert key not in seen_keys, f"duplicate target orbit at witness {index}"
        seen_keys.add(key)

        matching = origin["matching_by_row"]
        assert set(map(int, matching)) == set(range(5)) - {row}
        endpoint_mask = 0
        for r, raw_edge in ((int(k), v) for k, v in matching.items()):
            edge = tuple(sorted(map(int, raw_edge)))
            assert edge in safe_path_edges(source_matrix[r], record["solution"][r])
            assert vertex not in edge
            mask = (1 << edge[0]) | (1 << edge[1])
            assert endpoint_mask & mask == 0
            endpoint_mask |= mask
        endpoint_condition_count += 1
        safe_condition_count += 1

        global_edges = set()
        for r, degree_row in enumerate(matrix):
            local = check_tree(solution[r], degree_row)
            assert not global_edges.intersection(local)
            global_edges.update(local)

        excess = sum(max(value - 2, 0) for values in matrix for value in values)
        excess_counts[excess] += 1

    expected = {4: 5, 5: 226, 6: 6374, 7: 77826, 8: 315790}
    assert dict(excess_counts) == expected, excess_counts
    report = {
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "witnesses_sha256": hashlib.sha256(WITNESSES.read_bytes()).hexdigest(),
        "target_orbits_checked": len(seen_keys),
        "duplicate_target_orbits": 0,
        "source_n17_to_target_n18_reductions_checked": endpoint_condition_count,
        "safe_lemma_4_5_matchings_checked": safe_condition_count,
        "excess_class_counts": dict(sorted(excess_counts.items())),
        "checks": {
            "source_reduction_changes_only_the_selected_degree_and_new_column": True,
            "each_matching_edge_belongs_to_the_required_path": True,
            "matching_avoids_the_forbidden_vertex": True,
            "matching_endpoints_pairwise_disjoint": True,
            "target_orbit_keys_match_target_matrices": True,
            "five_caterpillar_trees_verified": True,
            "target_trees_pairwise_edge_disjoint": True,
        },
        "scope": "This independently checks the merged certificate for every no-all-2 k=5,n=18 target generated from the complete n=17 class catalogue via Lemma 4.3, and verifies Lemma 4.5 matching hypotheses and lifted realizations. Combined with the separate all-2-column and path cases, this covers the n=18 base subject to the cited lemmas and exhaustive n=17 classification.",
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


def tupleize(value):
    if isinstance(value, list):
        return tuple(tupleize(child) for child in value)
    return value


if __name__ == "__main__":
    main()
