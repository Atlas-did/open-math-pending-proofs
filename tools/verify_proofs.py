#!/usr/bin/env python3
"""Recheck this repository against a local platform snapshot and pinned Lean checkout.

Uses the platform's actual linter, builds matching imported modules, and compiles
each exact proof with the platform's root-qualified target guard and axiom audit.
No Git operations or network writes are performed.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ACTIVE_REPORT = None


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(command, cwd, timeout=1800):
    started = time.monotonic()
    try:
        result = subprocess.run(command, cwd=cwd, capture_output=True,
                                encoding="utf-8", errors="replace", timeout=timeout)
        return result.returncode, result.stdout + result.stderr, round(time.monotonic() - started, 3)
    except subprocess.TimeoutExpired as exc:
        output = (exc.stdout or b"") + (exc.stderr or b"")
        return 124, output.decode("utf-8", "replace") + "\nTIMEOUT\n", round(time.monotonic() - started, 3)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--platform", type=Path, required=True)
    parser.add_argument("--lean-project", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", nargs="*", help="Proof filenames; defaults to all proofs")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    platform, project, output = args.platform.resolve(), args.lean_project.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    proofs = sorted((repo / "proofs").glob("*.lean"))
    if args.only:
        selected = set(args.only)
        proofs = [p for p in proofs if p.name in selected]
        if {p.name for p in proofs} != selected:
            raise RuntimeError("Unknown --only filename")
    if not proofs:
        raise RuntimeError("No proofs selected")
    catalog = json.loads((platform / "data/catalog.json").read_text(encoding="utf-8"))
    if catalog["meta"]["upstreamCommit"] != PIN:
        raise RuntimeError("Unexpected platform upstream commit")
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise RuntimeError("Expected Lean 4.33.1")
    lake = shutil.which("lake")
    if not lake:
        raise RuntimeError("lake is not on PATH")
    report = {
        "started_utc": datetime.now(timezone.utc).isoformat(), "status": "running",
        "upstream_commit": PIN, "toolchain": "leanprover/lean4:v4.33.1",
        "proof_count": len(proofs), "linter_sha256": sha(platform / "tools/lint.py"),
        "catalog_sha256": sha(platform / "data/catalog.json"),
        "lake_manifest_sha256": sha(project / "lake-manifest.json"),
        "rows": [], "dependencies": [],
    }

    def save():
        global ACTIVE_REPORT
        destination = output / "report.json"
        ACTIVE_REPORT = destination
        temporary = output / "report.json.tmp"
        temporary.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        temporary.replace(destination)

    save()
    rows = []
    dependencies = {}

    def check_dependency(module):
        if module in dependencies or not module.startswith(("OMAReductions.", "OMAStatements.")):
            return
        local = project / (module.replace(".", "/") + ".lean")
        prefix = "R_" if module.startswith("OMAReductions.") else "S_"
        folder = "reductions" if prefix == "R_" else "statements"
        # The platform's module mapping replaces every punctuation character by _.
        candidates = [p for p in (platform / folder).glob("*.lean")
                      if prefix + re.sub(r"[^A-Za-z0-9]", "_", p.stem) == module.split(".")[1]]
        if len(candidates) != 1 or not local.exists() or local.read_bytes() != candidates[0].read_bytes():
            raise RuntimeError("Imported source differs from platform snapshot: " + module)
        dependencies[module] = {"module": module, "platform_path": candidates[0].relative_to(platform).as_posix(),
                                "sha256": sha(local)}
        for imported in re.findall(r"^import\s+(\S+)", local.read_text(encoding="utf-8"), re.M):
            check_dependency(imported)

    for proof in proofs:
        # Lint an isolated copy so the platform snapshot is never overwritten.
        # The linter requires proofs/, reductions/ and statements/ relative to cwd.
        with tempfile.TemporaryDirectory(prefix="math-proof-lint-") as temporary:
            staging = Path(temporary)
            for folder in ("proofs", "reductions", "statements"):
                (staging / folder).mkdir()
            (staging / "proofs" / proof.name).write_bytes(proof.read_bytes())
            ancestor = proof.stem
            while step := re.fullmatch(r"(.+)\.R(\d{1,2})\.H([1-4])", ancestor):
                reduction = step[1] + ".R" + step[2] + ".lean"
                shutil.copyfile(platform / "reductions" / reduction, staging / "reductions" / reduction)
                ancestor = step[1]
            statement = platform / "statements" / (ancestor + ".lean")
            if statement.exists():
                shutil.copyfile(statement, staging / "statements" / statement.name)
            rc, log, elapsed = run([sys.executable, "-I", str(platform / "tools/lint.py"),
                                    "proofs/" + proof.name, str(platform / "data/catalog.json")], staging, 120)
        (output / (proof.stem + ".lint.log")).write_text(log, encoding="utf-8")
        lint = json.loads(log)
        row = {"file": proof.name, "sha256": sha(proof), "bytes": proof.stat().st_size,
               "lint": lint, "lint_exit_code": rc, "lint_seconds": elapsed}
        rows.append((proof, row))
        if rc or not lint.get("ok"):
            report["rows"].append(row)
            report["status"] = "failed"
            save()
            raise RuntimeError("Lint failed: " + proof.name)
        check_dependency(lint["imports"])
    report["dependencies"] = sorted(dependencies.values(), key=lambda d: d["module"])
    modules = sorted({row["lint"]["imports"] for _, row in rows})
    print("Lint passed for", len(rows), "proofs; building", len(modules), "imports", flush=True)
    rc, build_log, elapsed = run([lake, "build", *modules], project)
    (output / "dependencies-build.log").write_text(build_log, encoding="utf-8")
    report["dependency_build"] = {"exit_code": rc, "seconds": elapsed}
    if rc:
        report["status"] = "failed"
        save()
        raise RuntimeError("Dependency build failed; see dependencies-build.log")
    rc, version, _ = run([lake, "env", "lean", "--version"], project, 60)
    report["lean_version"] = version.strip()
    if rc or "version 4.33.1" not in version:
        raise RuntimeError("Unexpected Lean executable version")
    save()

    def compile_proof(pair):
        proof, row = pair
        lint = row["lint"]
        target, theorem = lint["target"], lint["theorem"]
        if lint.get("skipAxiomsOf"):
            raise RuntimeError("This checker does not audit proofs that skip axioms")
        # Step proofs name a Prop-valued def; problem proofs carry a type_of% expression.
        target_expr = ("_root_." + target) if lint["type"] == "step" else target
        guarded = project / ("LocalReleaseAudit_" + uuid.uuid4().hex + ".lean")
        nonce = "LOCAL_RELEASE_AUDIT_" + uuid.uuid4().hex
        trailer = (f"\nexample : {target_expr} := _root_.{theorem}\n"
                   f'#print "{nonce}"\n#print axioms {theorem}\n')
        guarded.write_bytes(proof.read_bytes() + trailer.encode("utf-8"))
        try:
            rc, log, elapsed = run([lake, "env", "lean", guarded.name], project)
        finally:
            guarded.unlink(missing_ok=True)
        (output / (proof.stem + ".lean.log")).write_text(log, encoding="utf-8")
        suffix = log.rsplit(nonce, 1)[-1] if nonce in log else ""
        match = re.search(re.escape("'" + theorem + "'") + r" depends on axioms: \[(.*?)\]", suffix, re.S)
        no_axioms = "'" + theorem + "' does not depend on any axioms" in suffix
        axioms = sorted(a.strip() for a in match[1].replace("\n", " ").split(",") if a.strip()) if match else []
        row.update(compile_exit_code=rc, compile_seconds=elapsed, axioms=axioms,
                   axiom_audit=bool((match or no_axioms) and set(axioms) <= ALLOWED),
                   target_guard=rc == 0)
        row["ok"] = rc == 0 and row["axiom_audit"] and not re.search(r"\berror:|declaration uses 'sorry'", log)
        return row

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        futures = [pool.submit(compile_proof, pair) for pair in rows]
        for future in as_completed(futures):
            row = future.result()
            report["rows"].append(row)
            report["rows"].sort(key=lambda r: r["file"])
            save()
            print(f"[{len(report['rows'])}/{len(rows)}] {'OK' if row['ok'] else 'FAIL'} "
                  f"{row['file']} ({row['compile_seconds']}s)", flush=True)
    report["finished_utc"] = datetime.now(timezone.utc).isoformat()
    report["passed"] = sum(row["ok"] for row in report["rows"])
    report["status"] = "passed" if report["passed"] == len(proofs) else "failed"
    save()
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    try:
        code = main()
    except (Exception, KeyboardInterrupt) as exc:
        if ACTIVE_REPORT is not None and ACTIVE_REPORT.exists():
            failed = json.loads(ACTIVE_REPORT.read_text(encoding="utf-8"))
            if failed.get("status") == "running":
                failed.update(status="interrupted" if isinstance(exc, KeyboardInterrupt) else "fault",
                              error=str(exc), finished_utc=datetime.now(timezone.utc).isoformat())
                ACTIVE_REPORT.write_text(json.dumps(failed, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        raise
    sys.exit(code)
