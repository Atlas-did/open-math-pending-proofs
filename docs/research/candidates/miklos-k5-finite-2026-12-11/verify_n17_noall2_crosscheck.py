#!/usr/bin/env python3
"""Cross-check n=17 no-all-2 exact-excess orbit receipts against full catalogue."""
from __future__ import annotations

import gzip
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "results_k5_17_milp.json.gz"
EXPECTED = ROOT / "n17-noall2-crosscheck.json"
OUTPUT = ROOT / "verification_n17_noall2_crosscheck.json"


def orbit_key(matrix):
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


def digest(keys):
    result = hashlib.sha256()
    for key in sorted(keys):
        result.update(json.dumps(key, separators=(",", ":")).encode("ascii"))
        result.update(b"\n")
    return result.hexdigest()


def main():
    with gzip.open(SOURCE, "rt", encoding="utf-8") as stream:
        data = json.load(stream)
    with EXPECTED.open("r", encoding="utf-8") as stream:
        expected = json.load(stream)
    assert data["k"] == 5 and data["n"] == 17 and data["class_count"] == 81201

    keys_by_excess = defaultdict(set)
    for record in data["records"]:
        matrix = record["matrix"]
        excess = sum(max(value - 2, 0) for row in matrix for value in row)
        has_all2 = any(all(matrix[row][column] == 2 for row in range(5))
                       for column in range(17))
        if 4 <= excess <= 7 and not has_all2:
            keys_by_excess[excess].add(orbit_key(matrix))

    observed = []
    for item in expected["orders_by_excess"]:
        excess = item["excess"]
        keys = keys_by_excess[excess]
        current = {
            "excess": excess,
            "class_count": len(keys),
            "canonical_orbit_set_sha256": digest(keys),
        }
        assert current["class_count"] == item["class_count"]
        assert current["canonical_orbit_set_sha256"] == item["canonical_orbit_set_sha256"]
        observed.append(current)

    report = {
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "receipt_sha256": hashlib.sha256(EXPECTED.read_bytes()).hexdigest(),
        "n17_noall2_counts_match": True,
        "orders_by_excess": observed,
        "scope": "This independently filters the complete n=17 saved catalogue and compares full row/column orbit-set hashes for each exact excess E=4..7. It validates the corresponding n=18 classifier counts as a cross-check; it says nothing about realizations at n=18.",
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
