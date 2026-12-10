#!/usr/bin/env python3
"""Audit all 256 plantri/filter shard outputs for the n=34 search."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


FILTER_ROW = re.compile(r"^total\s+(\d+)\s+c4free\s+(\d+)\s+c8free\s+(\d+)\s+hits\s+(\d+)", re.M)
PLANTRI_TOTAL = re.compile(r"(\d+) cubic graphs written to stdout; cpu=([0-9.]+) sec")


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("output_dir", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("--plantri", type=Path, required=True)
    args = parser.parse_args()

    out = args.output_dir
    rows = []
    for shard in range(256):
        filter_path = out / f"filter-{shard}.out"
        plantri_path = out / f"plantri-{shard}.stderr"
        done_path = out / f"done-{shard}"
        if not (filter_path.is_file() and plantri_path.is_file() and done_path.is_file()):
            raise SystemExit(f"missing output/marker for shard {shard}")

        filter_match = FILTER_ROW.search(filter_path.read_text(encoding="utf-8"))
        plantri_match = PLANTRI_TOTAL.search(plantri_path.read_text(encoding="utf-8"))
        if not (filter_match and plantri_match):
            raise SystemExit(f"malformed output for shard {shard}")

        graphs, c4free, c8free, hits = map(int, filter_match.groups())
        generated = int(plantri_match.group(1))
        if graphs != generated:
            raise SystemExit(f"generator/filter count mismatch in shard {shard}: {generated} != {graphs}")
        if done_path.read_text(encoding="utf-8").strip() != str(shard):
            raise SystemExit(f"completion marker mismatch in shard {shard}")

        rows.append(
            {
                "shard": shard,
                "graphs": graphs,
                "c4_free": c4free,
                "c4_c8_free": c8free,
                "avoiding_c4_c8_c16": hits,
                "plantri_cpu_seconds": float(plantri_match.group(2)),
            }
        )

    totals = {
        "graphs": sum(row["graphs"] for row in rows),
        "c4_free": sum(row["c4_free"] for row in rows),
        "c4_c8_free": sum(row["c4_c8_free"] for row in rows),
        "avoiding_c4_c8_c16": sum(row["avoiding_c4_c8_c16"] for row in rows),
    }
    receipt = {
        "graph_order": 34,
        "triangulation_order": 19,
        "generator_split": "residue/256",
        "shards_verified": len(rows),
        "all_generator_counts_match_filter": True,
        "totals": totals,
        "started_utc": (out / "started-utc.txt").read_text(encoding="utf-8").strip(),
        "finished_utc": (out / "finished-utc.txt").read_text(encoding="utf-8").strip(),
        "evidence_scope": "All 256 per-shard filter stdout and plantri stderr files are retained in output_dir.",
        "sha256": {
            "filter_source": sha256(Path(__file__).with_name("filter.c")),
            "filter_binary": sha256(out / "filter"),
            "plantri_binary": sha256(args.plantri),
        },
        "per_shard": rows,
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"shards": len(rows), "totals": totals, "receipt": str(args.receipt)}, indent=2))


if __name__ == "__main__":
    main()
