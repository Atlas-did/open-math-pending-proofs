#!/usr/bin/env python3
"""Compare generated k=5 degree-matrix orbits with saved solver instances.

The generated JSON files come from enumerate_k5_maxindex.py. Saved solver
files may be plain JSON or gzip-compressed JSON. Equality is checked on the
full row/column orbit set, not only by comparing counts.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import itertools
import json
import time
from pathlib import Path


def read_json(path: Path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as stream:
        return json.load(stream)


def orbit_key(matrix):
    k = len(matrix)
    columns = list(zip(*matrix))
    # Columns containing a branch-degree entry >=3 are the special columns.
    # All other columns consist only of 1s and 2s, with at most one 1; their
    # complete row/column orbit is determined by the number of 1s per row.
    special = [column for column in columns if any(value >= 3 for value in column)]
    leaves_in_base_columns = tuple(
        sum(column[row] == 1 for column in columns if all(value <= 2 for value in column))
        for row in range(k)
    )
    candidates = []
    for permutation in itertools.permutations(range(k)):
        permuted_special = tuple(sorted(
            tuple(column[permutation[row]] for row in range(k))
            for column in special
        ))
        permuted_base_leaves = tuple(leaves_in_base_columns[row] for row in permutation)
        candidates.append((permuted_special, permuted_base_leaves))
    return min(candidates)


def canonical_set_digest(keys):
    digest = hashlib.sha256()
    for key in sorted(keys):
        digest.update(json.dumps(key, separators=(",", ":")).encode("ascii"))
        digest.update(b"\n")
    return digest.hexdigest()


def check_one(n: int, generated_path: Path, saved_path: Path):
    started = time.perf_counter()
    generated_data = read_json(generated_path)
    saved_data = read_json(saved_path)
    generated = generated_data["matrices"]
    saved = saved_data.get("matrices")
    if saved is None:
        saved = [record["matrix"] for record in saved_data["records"]]
    assert generated_data["k"] == saved_data.get("k", 5) == 5
    assert generated_data["n"] == saved_data["n"] == n
    assert len(generated) == generated_data["class_count"]
    assert len(saved) == saved_data["class_count"]

    generated_keys = [orbit_key(matrix) for matrix in generated]
    saved_keys = [orbit_key(matrix) for matrix in saved]
    generated_set, saved_set = set(generated_keys), set(saved_keys)
    result = {
        "n": n,
        "generated_classes": len(generated),
        "generated_duplicate_orbits": len(generated_keys) - len(generated_set),
        "saved_classes": len(saved),
        "saved_duplicate_orbits": len(saved_keys) - len(saved_set),
        "same_full_orbit_set": generated_set == saved_set,
        "generated_orbit_set_sha256": canonical_set_digest(generated_set),
        "saved_orbit_set_sha256": canonical_set_digest(saved_set),
        "generated_file": generated_path.name,
        "generated_file_sha256": hashlib.sha256(generated_path.read_bytes()).hexdigest(),
        "saved_file": saved_path.name,
        "saved_file_sha256": hashlib.sha256(saved_path.read_bytes()).hexdigest(),
        "elapsed_seconds": round(time.perf_counter() - started, 3),
    }
    assert result["generated_duplicate_orbits"] == 0
    assert result["saved_duplicate_orbits"] == 0
    assert result["same_full_orbit_set"]
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--generated-dir", type=Path, required=True)
    parser.add_argument("--saved-dir", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--orders", type=int, nargs="+", default=[13, 14, 15, 16, 17])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()

    reports = []
    for n in args.orders:
        generated = args.generated_dir / f"matrices_k5_{n}.json"
        saved = args.saved_dir / f"results_k5_{n}_milp.json"
        if not saved.exists():
            saved = saved.with_suffix(saved.suffix + ".gz")
        reports.append(check_one(n, generated, saved))
        print(json.dumps(reports[-1], sort_keys=True), flush=True)

    result = {
        "title": "Regenerated row/column orbit comparison for k=5, n=13..17",
        "method": "Regenerate with enumerate_k5_maxindex.py, then compare the entire orbit sets against the saved MILP instances. The comparison verifies reproducibility and artifact agreement; it is not a second independent proof of the enumerator's completeness.",
        "orders": reports,
        "all_orders_match": all(item["same_full_orbit_set"] for item in reports),
    }
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {args.output}")


if __name__ == "__main__":
    main()
