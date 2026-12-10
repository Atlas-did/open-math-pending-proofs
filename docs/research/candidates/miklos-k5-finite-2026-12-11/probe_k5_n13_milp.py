#!/usr/bin/env python3
"""Exhaustively probe all k=5, n=13 matrix classes with a MILP constructor."""
from __future__ import annotations

import hashlib
import json
import platform
import time
from collections import Counter
from pathlib import Path

import scipy

from probe_k5 import enumerate_classes_via_columns
from solve_k5_milp import solve_matrix_milp

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results_k5_13_milp.json"
ENUMERATOR = ROOT / "probe_k5.py"
SOLVER = ROOT / "solve_k5_milp.py"


def shape_profile(matrix):
    return tuple(sorted(tuple(sorted((d for d in row if d >= 3), reverse=True)) for row in matrix))


classes = enumerate_classes_via_columns(5, 13)
profiles = Counter(shape_profile(m) for m in classes)
records = []


def checkpoint():
    OUT.write_text(json.dumps({
        "k": 5,
        "n": 13,
        "class_count": len(classes),
        "processed_classes": len(records),
        "profile_class_counts": {str(k): v for k, v in sorted(profiles.items())},
        "environment": {"python": platform.python_version(), "scipy": scipy.__version__},
        "enumerator_sha256": hashlib.sha256(ENUMERATOR.read_bytes()).hexdigest(),
        "solver_sha256": hashlib.sha256(SOLVER.read_bytes()).hexdigest(),
        "records": records,
    }, indent=2) + "\n", encoding="utf-8")


for idx, matrix in enumerate(classes):
    is_path_profile = all(d <= 2 for row in matrix for d in row)
    t0 = time.perf_counter()
    if is_path_profile:
        result = {"status": "covered_by_Lemma_2_4", "solution": None, "iterations": 0}
    else:
        result = solve_matrix_milp(matrix, time_limit=120)
    elapsed = time.perf_counter() - t0
    record = {
        "class": idx,
        "matrix": matrix,
        "shape_profile": shape_profile(matrix),
        "status": result["status"],
        "solution": result.get("solution"),
        "solver_status": result.get("solver_status"),
        "message": result.get("message"),
        "cut_iterations": result.get("iterations"),
        "elapsed_seconds": round(elapsed, 6),
    }
    records.append(record)
    checkpoint()
    print(f"class {idx + 1}/{len(classes)} status={record['status']} "
          f"cuts={record['cut_iterations']} seconds={elapsed:.3f}", flush=True)

print(json.dumps({
    "classes": len(classes),
    "constructed": sum(x["status"] == "solved" for x in records),
    "covered_by_Lemma_2_4": sum(x["status"] == "covered_by_Lemma_2_4" for x in records),
    "unresolved": [x["class"] for x in records if x["status"] not in ("solved", "covered_by_Lemma_2_4")],
    "result_file": str(OUT),
}, indent=2))
