#!/usr/bin/env python3
"""Verify the exact partition of all k=5,n=18 classes and its certificates."""
from __future__ import annotations

import gzip
import hashlib
import json
import itertools
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE17 = ROOT / "results_k5_17_milp.json.gz"
ALL2_WITNESSES = ROOT / "all2-extension-k5-n17-to18.json.gz"
NOALL2_WITNESSES = ROOT / "n18-noall2-lemma45-witnesses.json.gz"
OUTPUT = ROOT / "verification_k5_n18_base.json"


def read_gzip(path):
    with gzip.open(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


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


def tupleize(value):
    return tuple(tupleize(item) for item in value) if isinstance(value, list) else value


def main():
    source = read_gzip(SOURCE17)
    all2 = read_gzip(ALL2_WITNESSES)
    noall2 = read_gzip(NOALL2_WITNESSES)
    assert source["k"] == 5 and source["n"] == 17
    assert len(source["records"]) == source["class_count"] == 81201
    assert len(all2["witnesses"]) == 81201
    assert len(noall2["witnesses"]) == 400221

    all2_keys = set()
    for idx, (record, witness) in enumerate(zip(source["records"], all2["witnesses"])):
        assert record["class"] == witness["class"] == idx
        matrix18 = [list(row) + [2] for row in record["matrix"]]
        assert all(matrix18[r][17] == 2 for r in range(5))
        key = orbit_key(matrix18)
        assert key not in all2_keys
        all2_keys.add(key)

    noall2_keys = set()
    excess_counts = Counter()
    for record in noall2["witnesses"]:
        matrix = record["matrix"]
        assert len(matrix) == 5 and all(len(row) == 18 for row in matrix)
        assert all(all(type(x) is int and x >= 1 for x in row) and sum(row) == 34 for row in matrix)
        assert all(sum(matrix[r][c] == 1 for r in range(5)) <= 1 for c in range(18))
        assert not any(all(matrix[r][c] == 2 for r in range(5)) for c in range(18))
        key = orbit_key(matrix)
        saved_key = tupleize(record["key"])
        assert key == saved_key
        assert key not in noall2_keys
        noall2_keys.add(key)
        excess_counts[sum(max(x - 2, 0) for row in matrix for x in row)] += 1

    assert not all2_keys.intersection(noall2_keys)
    expected_excess = {4: 5, 5: 226, 6: 6374, 7: 77826, 8: 315790}
    assert dict(excess_counts) == expected_excess
    assert len(all2_keys) + len(noall2_keys) == 481422

    report = {
        "source17_sha256": hashlib.sha256(SOURCE17.read_bytes()).hexdigest(),
        "all2_witnesses_sha256": hashlib.sha256(ALL2_WITNESSES.read_bytes()).hexdigest(),
        "noall2_witnesses_sha256": hashlib.sha256(NOALL2_WITNESSES.read_bytes()).hexdigest(),
        "n18_all2_column_orbits": len(all2_keys),
        "n18_noall2_orbits": len(noall2_keys),
        "n18_all_legal_orbits": len(all2_keys) + len(noall2_keys),
        "noall2_orbits_by_excess": dict(sorted(excess_counts.items())),
        "overlap_between_partition_classes": 0,
        "checks": {
            "all2_subcase_has_one_lift_per_n17_orbit": True,
            "noall2_saved_keys_match_matrices": True,
            "noall2_matrices_satisfy_tree_degree_matrix_constraints": True,
            "noall2_witness_file_has_no_duplicate_orbits": True,
            "partition_is_disjoint": True,
        },
        "mathematical_partition": "Every legal k=5,n=18 matrix either has an all-2 column or has none. The former is covered by the verified safe-subdivision witnesses from every n=17 class. The latter is covered by the verified Lemma 4.3/4.5 witness catalogue. The all-path case is included in the all-2-column class.",
        "scope": "Certificate-assisted finite verification of the complete k=5,n=18 base. Applying the paper's Theorem 5.2 then covers all n>=19. Together with n=10 and impossibility for n<10, the cited reductions establish the k=5 case for all n, subject to the enumerator's completeness argument and the paper lemmas. This is not a Lean formalization; literature priority remains unverified.",
    }
    OUTPUT.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
