#!/usr/bin/env python3
"""Audit residue/2 outputs for 3-connected cubic planar graph orders 4..22."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path


ORDERS = list(range(4, 23, 2))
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

    orders = []
    for n in ORDERS:
        residues = []
        for residue in range(2):
            filter_path = out / f"filter-{n}-{residue}.out"
            plantri_path = out / f"plantri-{n}-{residue}.stderr"
            fm = FILTER_ROW.search(filter_path.read_text(encoding="utf-8"))
            pm = PLANTRI_TOTAL.search(plantri_path.read_text(encoding="utf-8"))
            if not (fm and pm):
                raise SystemExit(f"missing or malformed output for n={n}, residue={residue}")
            graphs, c4free, c4c8free, hits = map(int, fm.groups())
            generated = int(pm.group(1))
            if graphs != generated:
                raise SystemExit(f"generator/filter mismatch for n={n}, residue={residue}")
            residues.append(
                {
                    "residue": residue,
                    "graphs": graphs,
                    "c4_free": c4free,
                    "c4_c8_free": c4c8free,
                    "avoiding_c4_c8_c16": hits,
                    "plantri_cpu_seconds": float(pm.group(2)),
                }
            )
        orders.append(
            {
                "n": n,
                "graphs": sum(row["graphs"] for row in residues),
                "c4_free": sum(row["c4_free"] for row in residues),
                "c4_c8_free": sum(row["c4_c8_free"] for row in residues),
                "avoiding_c4_c8_c16": sum(row["avoiding_c4_c8_c16"] for row in residues),
                "residues": residues,
            }
        )

    totals = {
        key: sum(row[key] for row in orders)
        for key in ("graphs", "c4_free", "c4_c8_free", "avoiding_c4_c8_c16")
    }
    receipt = {
        "graph_orders": ORDERS,
        "triangulation_order_formula": "n/2+2",
        "generator_split": "residue/2",
        "residues_verified": len(ORDERS) * 2,
        "all_generator_counts_match_filter": True,
        "orders": orders,
        "totals": totals,
        "started_utc": (out / "started-utc.txt").read_text(encoding="utf-8").strip(),
        "finished_utc": (out / "finished-utc.txt").read_text(encoding="utf-8").strip(),
        "evidence_scope": "All per-residue filter stdout and plantri stderr files are retained in output_dir.",
        "sha256": {
            "filter_source": sha256(Path(__file__).with_name("filter.c")),
            "filter_binary": sha256(out / "filter"),
            "plantri_binary": sha256(args.plantri),
        },
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"orders": len(orders), "totals": totals, "receipt": str(args.receipt)}, indent=2))


if __name__ == "__main__":
    main()
