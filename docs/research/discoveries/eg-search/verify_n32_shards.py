#!/usr/bin/env python3
"""Check the recorded first 48 n=32 shards plus a replay of shards 48..63."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


PROGRESS_ROW = re.compile(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|$", re.M)
FILTER_ROW = re.compile(r"total\s+(\d+)\s+c4free\s+(\d+)\s+hits\s+(\d+)")
PLANTRI_TOTAL = re.compile(r"(\d+) cubic graphs written to stdout")


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("progress", type=Path, help="Markdown ledger for shards 0..47")
    ap.add_argument("rerun_dir", type=Path, help="filter-*.out and plantri-*.stderr for shards 48..63")
    ap.add_argument("results_json", type=Path, help="results-24-32.json")
    ap.add_argument("output", type=Path, help="write the verification receipt here")
    args = ap.parse_args()

    progress_text = args.progress.read_text(encoding="utf-8")
    rows = [tuple(map(int, m.groups())) for m in PROGRESS_ROW.finditer(progress_text)]
    if [r[0] for r in rows] != list(range(48)):
        raise SystemExit("progress ledger must contain exactly shards 0..47 in order")

    shards = [
        {"shard": i, "graphs": r[1], "c4_free": r[2], "avoiding_c4_c8_c16": r[3],
         "evidence": "prior progress ledger"}
        for i, r in enumerate(rows)
    ]

    for i in range(48, 64):
        filter_path = args.rerun_dir / f"filter-{i}.out"
        plantri_path = args.rerun_dir / f"plantri-{i}.stderr"
        fm = FILTER_ROW.search(filter_path.read_text(encoding="utf-8"))
        pm = PLANTRI_TOTAL.search(plantri_path.read_text(encoding="utf-8"))
        if not fm or not pm:
            raise SystemExit(f"missing or malformed output for shard {i}")
        graph_count, c4_count, hit_count = map(int, fm.groups())
        if graph_count != int(pm.group(1)):
            raise SystemExit(f"filter/generator count mismatch in shard {i}")
        shards.append({"shard": i, "graphs": graph_count, "c4_free": c4_count,
                       "avoiding_c4_c8_c16": hit_count, "evidence": "fresh replay"})

    result_data = json.loads(args.results_json.read_text(encoding="utf-8-sig"))
    expected = next(item for item in result_data["search"] if item["n"] == 32)
    totals = {
        "graphs": sum(s["graphs"] for s in shards),
        "c4_free": sum(s["c4_free"] for s in shards),
        "avoiding_c4_c8_c16": sum(s["avoiding_c4_c8_c16"] for s in shards),
    }
    expected_totals = {"graphs": expected["total"], "c4_free": expected["c4free"],
                       "avoiding_c4_c8_c16": expected["hits"]}
    if totals != expected_totals:
        raise SystemExit(f"aggregate mismatch: {totals} != {expected_totals}")

    receipt = {
        "graph_order": 32,
        "triangulation_order": 18,
        "generator_split": "residue/64",
        "shards_verified": len(shards),
        "totals": totals,
        "matches_results_json": True,
        "evidence_scope": "Shards 0..47 are read from the dated progress ledger; shards 48..63 were regenerated and filtered in this audit.",
        "sha256": {
            "progress_ledger": sha256(args.progress),
            "results_json": sha256(args.results_json),
        },
        "per_shard": shards,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"shards": len(shards), "totals": totals,
                      "matches_results_json": True, "receipt": str(args.output)}, indent=2))


if __name__ == "__main__":
    main()
