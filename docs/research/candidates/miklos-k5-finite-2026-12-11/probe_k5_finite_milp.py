#!/usr/bin/env python3
"""Checkpointed finite k=5 probe for selected n using exact matrix orbits."""
from __future__ import annotations

import hashlib
import json
import platform
import sys
import time
from collections import Counter
from pathlib import Path

import scipy

from probe_k5 import enumerate_classes_via_columns
from solve_k5_milp import solve_matrix_milp

ROOT = Path(__file__).resolve().parent
ENUMERATOR = ROOT / "probe_k5.py"
SOLVER = ROOT / "solve_k5_milp.py"


def profile(matrix):
    return tuple(sorted(tuple(sorted((d for d in row if d >= 3), reverse=True)) for row in matrix))


def save(path, n, classes, records, enumeration_seconds):
    profile_counts = Counter(profile(m) for m in classes)
    data = {
        "k": 5,
        "n": n,
        "class_count": len(classes),
        "processed_classes": len(records),
        "enumeration_seconds": round(enumeration_seconds, 6),
        "profile_class_counts": {str(k): v for k, v in sorted(profile_counts.items())},
        "environment": {"python": platform.python_version(), "scipy": scipy.__version__},
        "enumerator_sha256": hashlib.sha256(ENUMERATOR.read_bytes()).hexdigest(),
        "solver_sha256": hashlib.sha256(SOLVER.read_bytes()).hexdigest(),
        "matrices": classes,
        "records": records,
    }
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def main(n, time_limit):
    out = ROOT / f"results_k5_{n}_milp.json"
    if out.exists():
        data = json.loads(out.read_text(encoding="utf-8"))
        if data.get("enumerator_sha256") != hashlib.sha256(ENUMERATOR.read_bytes()).hexdigest():
            raise RuntimeError("enumerator changed since checkpoint; preserve old file and choose a new output")
        classes = data["matrices"]
        records = data["records"]
        enumeration_seconds = data["enumeration_seconds"]
        if len(records) != data["processed_classes"]:
            raise RuntimeError("invalid checkpoint")
        start = len(records)
        print(f"resuming n={n} at class {start + 1}/{len(classes)}", flush=True)
    else:
        t0 = time.perf_counter()
        classes = enumerate_classes_via_columns(5, n)
        enumeration_seconds = time.perf_counter() - t0
        records = []
        start = 0
        save(out, n, classes, records, enumeration_seconds)
        print(f"enumerated n={n}: {len(classes)} classes in {enumeration_seconds:.2f}s", flush=True)

    for idx in range(start, len(classes)):
        matrix = classes[idx]
        t0 = time.perf_counter()
        if all(d <= 2 for row in matrix for d in row):
            result = {"status": "covered_by_Lemma_2_4", "solution": None, "iterations": 0}
        else:
            result = solve_matrix_milp(matrix, time_limit=time_limit)
        elapsed = time.perf_counter() - t0
        records.append({
            "class": idx,
            "matrix": matrix,
            "shape_profile": profile(matrix),
            "status": result["status"],
            "solution": result.get("solution"),
            "solver_status": result.get("solver_status"),
            "message": result.get("message"),
            "cut_iterations": result.get("iterations"),
            "elapsed_seconds": round(elapsed, 6),
        })
        save(out, n, classes, records, enumeration_seconds)
        print(f"class {idx + 1}/{len(classes)} status={records[-1]['status']} "
              f"cuts={records[-1]['cut_iterations']} seconds={elapsed:.3f}", flush=True)

    print(json.dumps({
        "n": n,
        "classes": len(classes),
        "constructed": sum(r["status"] == "solved" for r in records),
        "covered_by_Lemma_2_4": sum(r["status"] == "covered_by_Lemma_2_4" for r in records),
        "unresolved": [r["class"] for r in records if r["status"] not in ("solved", "covered_by_Lemma_2_4")],
        "result_file": str(out),
    }, indent=2))


if __name__ == "__main__":
    n = int(sys.argv[1])
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    main(n, limit)
