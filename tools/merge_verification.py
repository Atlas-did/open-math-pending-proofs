#!/usr/bin/env python3
"""Merge the four independent proof-audit reports into one 99-file index.

The four groups are:
  unified-55      docs/verification/latest.json (2026-12-04 release)
  recent-7        private/oma-audit-2026-12-04-recent-seven/report.json
  remaining-29    private/oma-audit-2026-12-04-remaining29-run3/report.json
  batch-8         lean/platform-check/verify-batch-2026-12-08-b/report.json

This tool does not recompile anything.  It checks that every proof on disk is
covered exactly once, that the recorded SHA256 equals the current file hash,
that every audit passed, and that the axiom set stays inside the three standard
axioms.  It then writes:

  docs/verification/proofs-99.json   machine-readable merged index
  proofs.json                        catalogue metadata with group and hash
  docs/PROOF-INDEX.md                human-readable table

Run from anywhere:

  python tools/merge_verification.py --check
  python tools/merge_verification.py --write
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import re
import sys
from pathlib import Path

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

REPO = Path(__file__).resolve().parents[1]
WORKSPACE = REPO.parents[1]

REPORTS = [
    ("unified-55", REPO / "docs/verification/latest.json"),
    ("recent-7", WORKSPACE / "private/oma-audit-2026-12-04-recent-seven/report.json"),
    ("remaining-29", WORKSPACE / "private/oma-audit-2026-12-04-remaining29-run3/report.json"),
    ("batch-8", WORKSPACE / "lean/platform-check/verify-batch-2026-12-08-b/report.json"),
]

GROUP_LABELS = {
    "unified-55": "2026-12-04 unified release manifest",
    "recent-7": "2026-12-04 recent-seven private audit",
    "remaining-29": "2026-12-04 remaining-29 private audit",
    "batch-8": "2026-12-08 eight-step batch",
}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_points() -> dict[str, int]:
    """Read step -> catalogue weight from the existing PROOF-INDEX table."""
    path = REPO / "docs/PROOF-INDEX.md"
    points: dict[str, int] = {}
    pattern = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*(\d+)\s*\|")
    for line in path.read_text(encoding="utf-8").splitlines():
        m = pattern.match(line)
        if m and "." in m.group(1):
            points[m.group(1)] = int(m.group(2))
    return points


def parse_ideas() -> dict[str, str]:
    """Read step -> one-line idea from the repository README tables."""
    path = REPO / "README.md"
    ideas: dict[str, str] = {}
    pattern = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*\d+\s*\|\s*(.*?)\s*\|$")
    for line in path.read_text(encoding="utf-8").splitlines():
        m = pattern.match(line)
        if m and m.group(1) not in ideas:
            ideas[m.group(1)] = m.group(2)
    return ideas


def load_reports() -> tuple[dict[str, dict], dict[str, dict]]:
    rows: dict[str, dict] = {}
    groups: dict[str, dict] = {}
    for group, path in REPORTS:
        if not path.exists():
            raise SystemExit(f"missing report: {path}")
        data = json.loads(path.read_text(encoding="utf-8"))
        reports = data.get("rows") or data.get("reports") or []
        groups[group] = {
            "label": GROUP_LABELS[group],
            "report": str(path.relative_to(WORKSPACE)).replace("\\", "/"),
            "proof_count": len(reports),
            "status": data.get("status"),
            "upstream_commit": data.get("upstream_commit"),
            "toolchain": data.get("toolchain") or data.get("lean_version"),
        }
        for row in reports:
            name = row["file"]
            if name in rows:
                raise SystemExit(f"duplicate proof across groups: {name}")
            rows[name] = {"group": group, **row}
    return rows, groups


def build() -> dict:
    rows, groups = load_reports()
    points = parse_points()
    ideas = parse_ideas()

    disk = {p.name for p in (REPO / "proofs").glob("*.lean")}
    missing_on_disk = sorted(set(rows) - disk)
    missing_in_reports = sorted(disk - set(rows))
    missing_points = sorted(
        {name[:-5] for name in rows if name.endswith(".lean")} - set(points)
    )
    problems: list[str] = []
    if missing_on_disk:
        problems.append(f"audited but absent on disk: {missing_on_disk}")
    if missing_in_reports:
        problems.append(f"on disk but not audited: {missing_in_reports}")
    if missing_points:
        problems.append(f"no catalogue weight: {missing_points}")

    out_rows = []
    for name in sorted(rows):
        row = rows[name]
        path = REPO / "proofs" / name
        current = sha256(path) if path.exists() else None
        lint = row.get("lint") or {}
        axioms = sorted(row.get("axioms") or [])
        row_problems = []
        if current != row.get("sha256"):
            row_problems.append("sha256 mismatch")
        if not row.get("ok"):
            row_problems.append("audit not ok")
        if not row.get("target_guard"):
            row_problems.append("target guard failed")
        if not lint.get("target"):
            row_problems.append("missing exact target")
        if not lint.get("ok") or row.get("lint_exit_code") != 0:
            row_problems.append("lint failed or exit code missing")
        if row.get("compile_exit_code") != 0:
            row_problems.append("compile failed or exit code missing")
        if set(axioms) - ALLOWED_AXIOMS:
            row_problems.append(f"unexpected axioms: {sorted(set(axioms) - ALLOWED_AXIOMS)}")
        if row_problems:
            problems.append(f"{name}: {'; '.join(row_problems)}")

        step = name[:-5] if name.endswith(".lean") else name
        out_rows.append(
            {
                "file": name,
                "step": step,
                "points": points.get(step),
                "group": row["group"],
                "sha256": current,
                "bytes": row.get("bytes"),
                "ok": bool(row.get("ok")),
                "target": lint.get("target"),
                "target_guard": bool(row.get("target_guard")),
                "axioms": axioms,
                "lint_exit_code": row.get("lint_exit_code"),
                "compile_exit_code": row.get("compile_exit_code"),
                "compile_seconds": row.get("compile_seconds"),
                "idea": ideas.get(step, ""),
            }
        )

    total_points = sum(row["points"] or 0 for row in out_rows)
    return {
        "generated_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "scope": (
            "Four independent audit groups merged from existing reports. "
            "Every current file hash matches its audited hash. This is not a new "
            "single-run 99-file recompilation."
        ),
        "proof_count": len(out_rows),
        "catalogue_points": total_points,
        "points_meaning": (
            "Catalogue weights of locally proved steps; not awarded points, "
            "novelty, or platform acceptance."
        ),
        "groups": groups,
        "problems": problems,
        "rows": out_rows,
    }


def write_outputs(index: dict) -> None:
    verification = REPO / "docs/verification/proofs-99.json"
    verification.parent.mkdir(parents=True, exist_ok=True)
    verification.write_text(
        json.dumps(index, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    proofs = {
        "upstream_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "points_meaning": index["points_meaning"],
        "verified_scope": index["scope"],
        "groups": index["groups"],
        "proofs": [
            {
                "file": r["file"],
                "points": r["points"],
                "group": r["group"],
                "sha256": r["sha256"],
                "verified": r["ok"],
                "target": r["target"],
                "axioms": r["axioms"],
                "idea": r["idea"],
            }
            for r in index["rows"]
        ],
    }
    (REPO / "proofs.json").write_text(
        json.dumps(proofs, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )

    group_counts: dict[str, int] = {}
    group_points: dict[str, int] = {}
    for r in index["rows"]:
        group_counts[r["group"]] = group_counts.get(r["group"], 0) + 1
        group_points[r["group"]] = group_points.get(r["group"], 0) + (r["points"] or 0)

    lines = [
        "# Proof index",
        "",
        f"Generated {index['generated_utc']}; {index['proof_count']} proof files, "
        f"catalogue weight {index['catalogue_points']}.",
        "",
        "These weights are not awarded points or first-solve claims. Every file below",
        "has a passing audit in one of four independent groups, and its recorded SHA256",
        "matches the current source. The groups were produced in separate runs; this",
        "index does not claim one fresh 99-file recompilation.",
        "",
        "| group | files | weight | evidence |",
        "| --- | ---: | ---: | --- |",
    ]
    for group, info in index["groups"].items():
        lines.append(
            f"| `{group}` | {group_counts.get(group, 0)} | {group_points.get(group, 0)} | "
            f"`{info['report']}` |"
        )
    lines += [
        "",
        f"Total: {index['proof_count']} files / {index['catalogue_points']} weight.",
        "",
        "| step | points | group | verified | sha256 (first 16) |",
        "| --- | ---: | --- | --- | --- |",
    ]
    for r in index["rows"]:
        lines.append(
            f"| `{r['step']}` | {r['points']} | `{r['group']}` | "
            f"{'yes' if r['ok'] else 'NO'} | `{(r['sha256'] or '')[:16]}` |"
        )
    lines.append("")
    (REPO / "docs/PROOF-INDEX.md").write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="write the merged index, proofs.json and PROOF-INDEX.md"
    )
    parser.add_argument(
        "--check", action="store_true", help="validate only; do not write (default)"
    )
    args = parser.parse_args()

    index = build()
    if index["problems"]:
        print("PROBLEMS:")
        for problem in index["problems"]:
            print("  -", problem)
    else:
        print(
            f"OK: {index['proof_count']} proofs, {index['catalogue_points']} catalogue weight, "
            "hash/axiom/target checks passed"
        )
    for group, info in index["groups"].items():
        count = sum(1 for r in index["rows"] if r["group"] == group)
        print(f"  {group}: {count} files ({info['status']})")

    if args.write:
        if index["problems"]:
            print("refusing to write while problems remain", file=sys.stderr)
            return 1
        write_outputs(index)
        print("wrote docs/verification/proofs-99.json, proofs.json, docs/PROOF-INDEX.md")
    return 1 if index["problems"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
