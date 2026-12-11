#!/usr/bin/env python3
"""Audit path-matching capacities in the saved n=17 source realizations."""
from __future__ import annotations

import gzip
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"
WITNESSES = ROOT / "n18-noall2-lemma45-witnesses.json.gz"
OUTPUT = ROOT / "n18-greedy-capacity-audit.json"
THRESHOLDS = (1, 3, 5, 7)


def path_edge_union(degrees, edges):
    """Backbone edges plus all leaf legs at the backbone endpoints.

    A matching in this union uses at most one endpoint leaf leg at either
    endpoint, so it is contained in one of the paths allowed by Lemma 4.5.
    """
    adjacency = [set() for _ in degrees]
    for a, b in edges:
        a, b = int(a), int(b)
        adjacency[a].add(b)
        adjacency[b].add(a)

    spine = {v for v, degree in enumerate(degrees) if degree >= 2}
    assert spine
    spine_degree = {v: len(adjacency[v] & spine) for v in spine}
    backbone_edges = {
        tuple(sorted((v, u)))
        for v in spine
        for u in adjacency[v] & spine
        if v < u
    }
    assert len(backbone_edges) == len(spine) - 1
    assert all(d <= 2 for d in spine_degree.values())
    reached = {next(iter(spine))}
    stack = list(reached)
    while stack:
        v = stack.pop()
        for u in adjacency[v] & spine - reached:
            reached.add(u)
            stack.append(u)
    assert reached == spine
    endpoints = {v for v in spine if spine_degree[v] <= 1}

    result = set()
    for v in spine:
        for u in adjacency[v] & spine:
            if u < v:
                result.add((u, v))
    for v in endpoints:
        for u in adjacency[v] - spine:
            result.add(tuple(sorted((u, v))))
    return result


def forest_matching_size(n, edges, forbidden_vertex):
    """Compute a maximum matching in a forest by repeatedly taking a leaf edge."""
    adjacency = [set() for _ in range(n)]
    parent = list(range(n))

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for a, b in edges:
        if a == forbidden_vertex or b == forbidden_vertex:
            continue
        ra, rb = find(a), find(b)
        assert ra != rb, "the candidate path-edge graph must be a forest"
        parent[ra] = rb
        adjacency[a].add(b)
        adjacency[b].add(a)

    live = set(range(n)) - {forbidden_vertex}
    size = 0
    while True:
        chosen = None
        for u in live:
            neighbors = adjacency[u] & live
            if len(neighbors) == 1:
                chosen = (u, next(iter(neighbors)))
                break
        if chosen is None:
            break
        u, v = chosen
        size += 1
        live.remove(u)
        live.remove(v)
    return size


def main():
    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        catalog = json.load(stream)
    with gzip.open(WITNESSES, "rt", encoding="utf-8") as stream:
        targets = json.load(stream)["witnesses"]

    assert catalog["k"] == 5 and catalog["n"] == 17
    assert catalog["class_count"] == 81201
    assert len(targets) == 400221

    capacities_by_tuple = Counter()
    capacity_by_rank = [Counter() for _ in range(4)]
    failures = 0
    min_capacity = 99

    for target in targets:
        source_info = target["source"]
        source_index = source_info["source_class"]
        excluded_row = source_info["row"]
        forbidden_vertex = source_info["vertex"]
        source = catalog["records"][source_index]
        assert source["status"] == "solved"
        assert len(source["matrix"]) == len(source["solution"]) == 5
        assert 0 <= forbidden_vertex < 17

        capacities = []
        for row, (degrees, edges) in enumerate(zip(source["matrix"], source["solution"])):
            if row == excluded_row:
                continue
            candidate_edges = path_edge_union(degrees, edges)
            capacity = forest_matching_size(17, candidate_edges, forbidden_vertex)
            capacities.append(capacity)

        capacities.sort()
        assert len(capacities) == 4
        capacities_by_tuple[tuple(capacities)] += 1
        for rank, value in enumerate(capacities):
            capacity_by_rank[rank][value] += 1
        min_capacity = min(min_capacity, capacities[0])
        if any(value < need for value, need in zip(capacities, THRESHOLDS)):
            failures += 1

    assert failures == 0
    report = {
        "source_catalog_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "target_witnesses_sha256": hashlib.sha256(WITNESSES.read_bytes()).hexdigest(),
        "target_records_checked": len(targets),
        "source_catalog_records": catalog["class_count"],
        "matching_capacities_are_sorted": True,
        "candidate_graphs_checked_acyclic": True,
        "greedy_thresholds": list(THRESHOLDS),
        "threshold_failures": failures,
        "minimum_smallest_color_capacity": min_capacity,
        "capacity_tuple_counts": {
            ",".join(map(str, key)): count
            for key, count in sorted(capacities_by_tuple.items())
        },
        "capacity_by_rank": [
            {str(value): count for value, count in sorted(hist.items())}
            for hist in capacity_by_rank
        ],
        "scope": (
            "For every saved n=18 no-all-2 target, recompute from its n=17 source realization "
            "the maximum matching size in the union of backbone edges and endpoint leaf legs, "
            "after deleting the prescribed vertex. Leaf-edge greedy is exact on this forest. "
            "This checks the saved realizations computationally; it does not prove the universal "
            "path-length argument or the completeness of the target enumeration."
        ),
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
