"""Recompile the archived finite witness using an existing pinned Lean project."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import time

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    args = parser.parse_args()
    project = args.project.resolve()
    here = Path(__file__).resolve().parent
    source = here / "SheffieldA4.lean"
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    before = digest(source)
    clock = time.perf_counter()
    result = subprocess.run(
        ["lake", "env", "lean", str(source)], cwd=project,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8", errors="replace", check=False,
    )
    elapsed = round(time.perf_counter() - clock, 3)
    (here / "lean.log").write_text(result.stdout, encoding="utf-8")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    expected = {
        "SheffieldA4.isTriangleRegular",
        "SheffieldA4.isTriangleRegular_as_stated",
    }
    outputs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    axioms = {name: [item.strip() for item in items.split(",") if item.strip()]
              for name, items in outputs}
    manifest_path = project / "lake-manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    toolchain = (project / "lean-toolchain").read_text(encoding="utf-8").strip()
    environment_ok = (toolchain == EXPECTED_TOOLCHAIN
                      and mathlib["rev"] == EXPECTED_MATHLIB_REV)
    ok = (result.returncode == 0 and digest(source) == before
          and set(axioms) == expected
          and all(set(values) <= allowed for values in axioms.values())
          and environment_ok)
    report = {
        "scope": "Finite graph witness and unfolded REUF2F predicate body only",
        "started_utc": started,
        "finished_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "command": ["lake", "env", "lean", str(source)],
        "cwd": str(project),
        "toolchain": toolchain,
        "mathlib_rev": mathlib["rev"],
        "pinned_environment_ok": environment_ok,
        "manifest_sha256": digest(manifest_path),
        "source": source.name,
        "source_sha256": before,
        "source_unchanged_during_run": digest(source) == before,
        "exit_code": result.returncode,
        "elapsed_seconds": elapsed,
        "axioms": axioms,
        "ok": ok,
        "exclusions": ["No arbitrary-order abelian exclusion audited locally",
                       "No upstream full Lean project rebuild",
                       "No platform submission or acceptance"],
    }
    (here / "report.json").write_text(
        json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(result.stdout, end="")
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
