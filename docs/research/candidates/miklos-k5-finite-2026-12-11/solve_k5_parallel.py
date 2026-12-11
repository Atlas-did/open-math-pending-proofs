#!/usr/bin/env python3
"""Solve k=5 class matrices with scipy MILP in parallel.

Usage: solve_k5_parallel.py MATRICES.json RESULTS.json
"""
import json, sys, time
from collections import Counter
from multiprocessing import Pool

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent))
from solve_k5_milp import solve_matrix_milp


def work(m):
    t = time.time()
    try:
        r = solve_matrix_milp(m, time_limit=120)
        return {"status": r.get("status"), "solution": r.get("solution"),
                "elapsed": round(time.time() - t, 3)}
    except Exception as e:
        return {"status": "error", "error": str(e)[:200],
                "elapsed": round(time.time() - t, 3)}


if __name__ == "__main__":
    data = json.load(open(sys.argv[1]))
    mats = data["matrices"]
    t0 = time.time()
    with Pool(8) as pool:
        res = pool.map(work, mats, chunksize=8)
    out = {"k": 5, "n": data["n"], "class_count": len(mats),
           "processed_classes": len(res), "matrices": mats,
           "records": [{"class": i, "matrix": mats[i], **res[i]} for i in range(len(res))]}
    json.dump(out, open(sys.argv[2], "w"))
    print(Counter(r["status"] for r in res), round(time.time() - t0, 1), "s")
