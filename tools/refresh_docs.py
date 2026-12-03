#!/usr/bin/env python3
"""Generate release indexes only from successful audits of the current proofs."""
import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, nargs="+", required=True)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    manifest = json.loads((repo / "proofs.json").read_text(encoding="utf-8"))
    metadata = {row["file"]: row for row in manifest["proofs"]}
    files = {p.name: p for p in (repo / "proofs").glob("*.lean")}
    if set(metadata) != set(files) or len(metadata) != len(manifest["proofs"]):
        raise RuntimeError("Manifest entries must match proof filenames exactly")
    checked, sources, finished = {}, [], []
    for path in args.reports:
        path = path.resolve()
        report = json.loads(path.read_text(encoding="utf-8"))
        if report["status"] != "passed" or report["proof_count"] != len(report["rows"]):
            raise RuntimeError("Incomplete or unsuccessful audit: " + str(path))
        if report["upstream_commit"] != manifest["upstream_commit"]:
            raise RuntimeError("Audit upstream commit differs")
        sources.append(path.relative_to(repo).as_posix())
        finished.append(datetime.fromisoformat(report["finished_utc"]))
        for row in report["rows"]:
            if row["file"] in checked:
                raise RuntimeError("Overlapping audit reports")
            if not (row["ok"] and row["axiom_audit"] and row["target_guard"]
                    and row["lint"]["ok"] and row["compile_exit_code"] == 0):
                raise RuntimeError("Unverified proof: " + row["file"])
            checked[row["file"]] = row
    if set(checked) != set(files):
        raise RuntimeError("Audit coverage differs from the current proof set")
    for name, path in files.items():
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        if checked[name]["sha256"] != digest:
            raise RuntimeError("Proof changed after verification: " + name)
    total = sum(row["points"] for row in metadata.values())
    date = max(finished).astimezone(timezone(timedelta(hours=8))).date().isoformat()
    summary = {"release_date": date, "proof_count": len(files), "catalogue_points": total,
               "points_meaning": manifest["points_meaning"], "upstream_commit": manifest["upstream_commit"],
               "reports": sources, "status": "passed", "rows": [checked[name] for name in sorted(files)]}
    (repo / "docs/verification/latest.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    lines = [f"# Proof Index ({date})", "", f"{len(files)} proofs; catalogue weight {total}.",
             "Points are catalogue weights, not awarded points or evidence of platform acceptance.", "",
             "All current source hashes passed lint, Lean 4.33.1 compilation, the root-qualified target guard,",
             "and an axiom audit limited to `propext`, `Classical.choice`, `Quot.sound`.", "",
             "Evidence: [verification/latest.json](verification/latest.json).", "",
             "| step | points | verification | sha256[:12] | idea |",
             "| --- | --- | --- | --- | --- |"]
    for name in sorted(files):
        meta, row = metadata[name], checked[name]
        lines.append(f"| `{name[:-5]}` | {meta['points']} | lint + kernel + axioms ok | {row['sha256'][:12]} | {meta['idea']} |")
    lines += ["", "This is a local verification index. Recheck upstream main and pending PRs before platform submission.", ""]
    (repo / "docs/PROOF-INDEX.md").write_text("\n".join(lines), encoding="utf-8")
    verification = ["# Verification", "", f"Release date: {date}; {len(files)}/{len(files)} current proofs passed.", "",
                    "The checker runs the platform's `tools/lint.py`, compares all imported OMA source modules",
                    "against the platform snapshot, builds those modules, and compiles each proof with the",
                    "platform's root-qualified target guard and `#print axioms OMA.solution`.", "",
                    f"Upstream FormalConjectures commit: `{manifest['upstream_commit']}`; Lean 4.33.1.", "",
                    "This is a local reproduction of those checks, not a platform acceptance verdict.", "",
                    "## Evidence", "", "- [Per-proof index](docs/PROOF-INDEX.md)",
                    "- [Full source hashes, targets, axioms and timings](docs/verification/latest.json)"]
    verification += [f"- [Audit report {i + 1}]({path})" for i, path in enumerate(sources)]
    verification += ["", "## Reproduce", "", "Supply an existing platform snapshot and a prepared Lean checkout with",
                     "the matching OMAStatements and OMAReductions sources. The checker rejects mismatched imports.", "",
                     "```powershell", "python tools/verify_proofs.py --platform <platform-snapshot> --lean-project <pinned-lean-project> --output docs/verification/<new-run> --jobs 2",
                     "python tools/refresh_docs.py --reports docs/verification/<new-run>/report.json", "```", "",
                     "The output directory must be new. `--only <filename.lean>` audits one proof; pass disjoint successful",
                     "reports to `refresh_docs.py` to cover the entire current proof set. A changed or missing source hash",
                     "prevents regeneration of a verified index. No GitHub writes are performed.", "",
                     "## Exact targets", "", "| proof | lint target | result |", "| --- | --- | --- |"]
    verification += [f"| `{name[:-5]}` | `{checked[name]['lint']['target']}` | passed |" for name in sorted(files)]
    verification += ["", "## Limits", "", "- Catalogue points do not establish novelty, awarded points or platform acceptance.",
                     "- Online duplicate and PR checks are separate from kernel verification.",
                     "- The separate mo-181683 proof is not included in this batch.", ""]
    (repo / "VERIFICATION.md").write_text("\n".join(verification), encoding="utf-8")
    print(f"Generated verified index: {len(files)} proofs / {total} catalogue points")


if __name__ == "__main__":
    main()
