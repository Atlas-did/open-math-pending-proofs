#!/usr/bin/env python3
"""Compile an existing Lean certificate; save exact bytes, axioms and measured resources.

Requires psutil. Does not modify the source or claim platform acceptance.
Memory is sampled over the command's process tree, excluding this monitor.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import time

import psutil


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, required=True)
    parser.add_argument('--source', required=True, help='Project-relative Lean source')
    parser.add_argument('--output', type=Path, required=True, help='New audit directory')
    parser.add_argument('--timeout', type=float, default=1800)
    parser.add_argument('--provenance', default='Existing certificate credited to @devallibus; evidence fixation only.')
    parser.add_argument('--formal-scope', default='Statements actually declared in the source; Euler arithmetic and rotation certificates do not by themselves assert a formal planar-embedding theorem.')
    args = parser.parse_args()
    project = args.project.resolve()
    source = (project / args.source).resolve()
    if not source.is_relative_to(project):
        parser.error('source must remain inside project')
    original = source.read_bytes()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    (output / source.name).write_bytes(original)
    lake = shutil.which('lake')
    if not lake:
        parser.error('lake is unavailable')
    version = subprocess.run([lake, 'env', 'lean', '--version'], cwd=project,
                             capture_output=True, text=True, timeout=60)
    command = [lake, 'env', 'lean', args.source]
    started_utc = datetime.now(timezone.utc).isoformat()
    started = time.monotonic()
    records = {}
    samples = errors = 0
    peak_rss = peak_private = 0
    timed_out = False
    with (output / 'lean.log').open('wb') as log:
        proc = subprocess.Popen(command, cwd=project, stdout=log, stderr=subprocess.STDOUT)
        root = psutil.Process(proc.pid)
        while proc.poll() is None:
            rss = private = 0
            try:
                processes = [root] + root.children(recursive=True)
            except (psutil.NoSuchProcess, psutil.AccessDenied):
                processes = []
                errors += 1
            for item in processes:
                try:
                    info = item.memory_info()
                    key = (item.pid, item.create_time())
                    record = records.setdefault(key, {
                        'pid': item.pid, 'name': item.name(),
                        'sampled_peak_rss_bytes': 0,
                        'observed_os_peak_working_set_bytes': 0,
                    })
                    record['sampled_peak_rss_bytes'] = max(record['sampled_peak_rss_bytes'], info.rss)
                    record['observed_os_peak_working_set_bytes'] = max(
                        record['observed_os_peak_working_set_bytes'], getattr(info, 'peak_wset', 0))
                    rss += info.rss
                    private += getattr(info, 'private', 0)
                except (psutil.NoSuchProcess, psutil.AccessDenied):
                    errors += 1
            peak_rss = max(peak_rss, rss)
            peak_private = max(peak_private, private)
            samples += 1
            if time.monotonic() - started > args.timeout:
                timed_out = True
                for item in reversed(processes):
                    try:
                        item.kill()
                    except (psutil.NoSuchProcess, psutil.AccessDenied):
                        pass
                proc.kill()
                break
            time.sleep(0.05)
        exit_code = proc.wait()
    elapsed = time.monotonic() - started
    log = (output / 'lean.log').read_text(encoding='utf-8', errors='replace')
    axioms = {}
    for name, dependencies in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
        axioms[name] = [a.strip() for a in dependencies.split(',') if a.strip()]
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    unexpected = {name: sorted(set(deps) - allowed) for name, deps in axioms.items()
                  if set(deps) - allowed}
    expected = re.findall(r'^#print axioms\s+([^\s]+)', original.decode('utf-8'), re.M)
    resolved = {}
    for name in expected:
        matches = [key for key in axioms if key == name or key.endswith('.' + name)]
        if len(matches) == 1:
            resolved[name] = matches[0]
    missing = sorted(set(expected) - set(resolved))
    current_hash = digest(source.read_bytes())
    manifest_path = project / 'lake-manifest.json'
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    report = {
        'started_utc': started_utc,
        'finished_utc': datetime.now(timezone.utc).isoformat(),
        'command': ['lake', 'env', 'lean', args.source],
        'project': str(project),
        'source': args.source,
        'source_bytes': len(original),
        'source_sha256': digest(original),
        'source_unchanged_during_run': current_hash == digest(original),
        'toolchain': (project / 'lean-toolchain').read_text().strip(),
        'lean_version': version.stdout.strip(),
        'lake_manifest_sha256': digest(manifest_path.read_bytes()),
        'mathlib': next(p for p in manifest['packages'] if p['name'] == 'mathlib'),
        'exit_code': exit_code,
        'timed_out': timed_out,
        'elapsed_seconds': round(elapsed, 3),
        'axioms': axioms,
        'requested_axiom_outputs': expected,
        'resolved_axiom_outputs': resolved,
        'missing_axiom_outputs': missing,
        'unexpected_axioms': unexpected,
        'memory': {
            'method': 'psutil sampled command process tree; monitor excluded',
            'sample_interval_seconds': 0.05,
            'samples': samples,
            'process_read_races_or_denials': errors,
            'sampled_peak_tree_rss_bytes': peak_rss,
            'sampled_peak_tree_private_bytes': peak_private,
            'processes': list(records.values()),
            'limitations': 'Sampling may miss short peaks/processes. Summed RSS may double-count shared pages. '
                           'Observed OS process peaks are individual processes, not a synchronized tree peak.',
        },
        'log': 'lean.log',
        'source_copy': source.name,
        'provenance': args.provenance,
        'formal_scope': args.formal_scope,
        'novelty_claim': False,
        'platform_acceptance_claim': False,
    }
    report['audit_passed'] = (exit_code == 0 and not timed_out and bool(expected) and
                             not missing and not unexpected and report['source_unchanged_during_run'])
    (output / 'report.json').write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n',
                                       encoding='utf-8')
    print(json.dumps({k: report[k] for k in ['audit_passed', 'exit_code', 'elapsed_seconds',
                                            'source_sha256', 'missing_axiom_outputs', 'unexpected_axioms']},
                     ensure_ascii=False), flush=True)
    print(json.dumps(report['memory'], ensure_ascii=False), flush=True)
    return 0 if report['audit_passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
