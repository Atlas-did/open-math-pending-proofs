#!/usr/bin/env python3
"""Merge and independently verify parallel Lemma 4.3/4.5 n=18 shards."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import sqlite3
from collections import Counter
from pathlib import Path

from verify_k5_n18_reduction import (
    SOURCE,
    build_target,
    canonical_key,
    make_paths,
)

RANGES = [
    (0, 10151), (10151, 20302), (20302, 30453), (30453, 40604),
    (40604, 50755), (50755, 60906), (60906, 71057), (71057, 81201),
]


def read_json(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def key_excess(key):
    return sum(max(value - 2, 0) for column in key[0] for value in column)


def verify_witness(source_record, witness, expected_key):
    matrix, solution = source_record["matrix"], source_record["solution"]
    row, vertex = witness["row"], witness["vertex"]
    matching = witness["matching_by_row"]
    assert source_record["status"] == "solved"
    assert 0 <= row < 5 and matrix[row][vertex] >= 2

    adjacency_paths = [make_paths(degrees, edges) for degrees, edges in zip(matrix, solution)]
    endpoint_mask = 0
    for color in range(5):
        if color == row:
            continue
        edge = tuple(sorted(map(int, matching[str(color)])))
        assert edge in adjacency_paths[color]
        assert vertex not in edge
        mask = (1 << edge[0]) | (1 << edge[1])
        assert endpoint_mask & mask == 0
        endpoint_mask |= mask

    target_matrix, target_solution = build_target(matrix, solution, row, vertex, matching)
    assert json.loads(json.dumps(canonical_key(target_matrix))) == expected_key
    assert not any(all(target_matrix[r][c] == 2 for r in range(5)) for c in range(18))
    return target_matrix, target_solution


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--shard-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()

    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        source_data = json.load(stream)
    assert source_data["class_count"] == 81201
    source_records = source_data["records"]
    source_sha = hashlib.sha256(SOURCE.read_bytes()).hexdigest()

    all_candidates = {}
    all_successes = {}
    shard_receipts = []
    for shard, (start, end) in enumerate(RANGES):
        export_path = args.shard_dir / f"n18-reduction-shard-{shard}.json.gz"
        report_path = args.shard_dir / f"n18-reduction-shard-{shard}.json"
        export = read_json(export_path)
        report = read_json(report_path)
        assert export["source_n"] == 17 and export["n"] == 18 and export["k"] == 5
        assert export["source_catalog_sha256"] == source_sha
        assert report["source_catalog_sha256"] == source_sha
        assert report["uncovered_classes"] == 0
        assert report["classes_constructed_by_lemma_4_5"] == report["nonpath_target_classes"]

        candidates_in_shard = {}
        for entry in export["classes"]:
            key = entry["key"]
            key_text = json.dumps(key, separators=(",", ":"))
            assert key_text not in candidates_in_shard
            witness = entry["witness"]
            source_idx = witness["source_class"]
            assert start <= source_idx < end
            matrix, realization = verify_witness(source_records[source_idx], witness, key)
            excess = key_excess(key)
            candidates_in_shard[key_text] = {"key": key, "excess": excess, "matrix": matrix}
            all_successes.setdefault(key_text, {
                "key": key,
                "excess": excess,
                "matrix": matrix,
                "witness": witness,
                "solution": realization,
            })

        for entry in export["uncovered"]:
            key = entry["key"]
            key_text = json.dumps(key, separators=(",", ":"))
            assert key_text not in candidates_in_shard
            matrix = entry["matrix"]
            assert canonical_key(matrix) == tupleize_key(key)
            assert not any(all(matrix[r][c] == 2 for r in range(5)) for c in range(18))
            candidates_in_shard[key_text] = {
                "key": key, "excess": int(entry["excess"]), "matrix": matrix
            }

        for key_text, item in candidates_in_shard.items():
            old = all_candidates.get(key_text)
            if old is not None:
                assert old["excess"] == item["excess"]
            else:
                all_candidates[key_text] = item

        shard_receipts.append({
            "shard": shard,
            "source_range": [start, end],
            "source_classes": end - start,
            "candidate_orbits": len(candidates_in_shard),
            "witnessed_orbits": len(export["classes"]),
            "uncovered_orbits": len(export["uncovered"]),
            "export_sha256": hashlib.sha256(export_path.read_bytes()).hexdigest(),
            "report_sha256": hashlib.sha256(report_path.read_bytes()).hexdigest(),
        })
        print(f"merged shard {shard}: source={start}:{end} targets={len(candidates_in_shard)}", flush=True)

    assert RANGES[0][0] == 0 and RANGES[-1][1] == 81201
    assert all(RANGES[i][1] == RANGES[i + 1][0] for i in range(len(RANGES) - 1))
    uncovered_keys = set(all_candidates) - set(all_successes)
    by_excess = Counter(item["excess"] for item in all_candidates.values())
    success_by_excess = Counter(item["excess"] for item in all_successes.values())

    expected_counts = {4: 5, 5: 226, 6: 6374, 7: 77826}
    for excess, expected in expected_counts.items():
        assert by_excess[excess] == expected, (excess, by_excess[excess], expected)
        assert success_by_excess[excess] == expected, (excess, success_by_excess[excess], expected)
    assert not uncovered_keys, f"{len(uncovered_keys)} no-all-2 target orbits remain uncovered"

    output_data = {
        "n": 18,
        "k": 5,
        "source_catalog_sha256": source_sha,
        "method": "All n=17 source classes and every row/vertex reduction d>=2 were scanned. Target degree matrices are deduplicated under exact row/column orbits. Lemma 4.5 matchings and lifted caterpillars are independently verified.",
        "candidate_orbit_count": len(all_candidates),
        "witnessed_orbit_count": len(all_successes),
        "class_count_by_excess": dict(sorted(by_excess.items())),
        "witnesses": [
            {"key": item["key"], "matrix": item["matrix"], "source": item["witness"],
             "solution": item["solution"]}
            for _, item in sorted(all_successes.items())
        ],
        "shards": shard_receipts,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(args.output, "wt", encoding="utf-8", compresslevel=9) as stream:
        json.dump(output_data, stream, separators=(",", ":"))

    report = {
        "source_catalog_sha256": source_sha,
        "merged_witnesses": args.output.name,
        "merged_witnesses_sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
        "source_classes_covered": sum(end - start for start, end in RANGES),
        "source_class_count": len(source_records),
        "source_ranges_gapless": True,
        "noall2_candidate_orbit_count": len(all_candidates),
        "noall2_witnessed_orbit_count": len(all_successes),
        "uncovered_noall2_orbits": len(uncovered_keys),
        "noall2_orbits_by_excess": dict(sorted(by_excess.items())),
        "expected_E4_to_E7_counts_match": True,
        "all_successful_witnesses_reconstructed_and_checked": True,
        "all_lifted_matrices_have_no_all2_column": True,
        "shards": shard_receipts,
        "scope": "The merged result has zero uncovered no-all-2 target orbits. Combined with the separate all-2-column safe-subdivision certificate and the path case, it covers the complete k=5,n=18 base. Theorem 5.2 then supplies all n>=19; the tree-packing paper covers n>=396 independently. The finite proof is certificate-assisted computation plus cited reductions, not Lean formalization.",
    }
    args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


def tupleize_key(value):
    if isinstance(value, list):
        return tuple(tupleize_key(item) for item in value)
    return value


if __name__ == "__main__":
    main()
