#!/usr/bin/env python3
"""Read-only GitHub PR/head/check/census snapshot through an authenticated gh CLI."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile

REPO = 'lefttosolve2/open-math-agents'
PRS = [190196, 190983, 227704, 227672, 227679, 227680, 227697, 227709]


def get(endpoint, binary=False):
    result = subprocess.run(['gh', 'api', f'repos/{REPO}/{endpoint}'],
                            capture_output=True, timeout=75)
    if result.returncode:
        raise RuntimeError(result.stderr.decode('utf-8', errors='replace')[:500])
    return result.stdout if binary else json.loads(result.stdout)


def read_pr(number):
    start = datetime.now(timezone.utc).isoformat()
    pr = get(f'pulls/{number}')
    sha = pr['head']['sha']
    checks = get(f'commits/{sha}/check-runs?per_page=100')
    status = get(f'commits/{sha}/status?per_page=100')
    return {
        'pr': number, 'observed_utc': start, 'state': pr['state'], 'merged': pr['merged'],
        'head': sha, 'updated_at': pr['updated_at'], 'url': pr['html_url'],
        'checks_total_count': checks['total_count'],
        'checks': [{k: c.get(k) for k in ['id', 'name', 'status', 'conclusion', 'head_sha',
                                         'started_at', 'completed_at', 'html_url']}
                   for c in checks['check_runs']],
        'combined_status': status['state'], 'status_total_count': status['total_count'],
        'statuses': [{k: s.get(k) for k in ['context', 'state', 'updated_at', 'target_url']}
                     for s in status['statuses']],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error('output must be a new file')
    report = {'started_utc': datetime.now(timezone.utc).isoformat(),
              'method': 'Read-only gh api; checks and statuses queried by captured exact head',
              'rows': [], 'errors': []}
    with ThreadPoolExecutor(max_workers=4) as pool:
        futures = [(n, pool.submit(read_pr, n)) for n in PRS]
        for number, future in futures:
            try:
                report['rows'].append(future.result())
            except Exception as error:
                report['errors'].append({'pr': number, 'error': str(error)})
    try:
        runs = get('actions/workflows/batch-check.yml/runs?per_page=3')['workflow_runs']
        report['batch_runs'] = [{k: run.get(k) for k in ['id', 'status', 'conclusion', 'created_at',
                                                        'updated_at', 'head_sha', 'html_url']}
                                for run in runs]
        report['census'] = None
        for run in runs:
            artifacts = get(f"actions/runs/{run['id']}/artifacts?per_page=100")['artifacts']
            candidates = [a for a in artifacts if 'census' in a['name'].lower() and not a['expired']]
            if not candidates:
                continue
            artifact = max(candidates, key=lambda a: a['created_at'])
            data = get(f"actions/artifacts/{artifact['id']}/zip", binary=True)
            archive = zipfile.ZipFile(io.BytesIO(data))
            census = {'artifact': {k: artifact.get(k) for k in ['id', 'name', 'created_at',
                                                                 'updated_at', 'size_in_bytes']},
                      'workflow_run': run['id'], 'sha256': hashlib.sha256(data).hexdigest(),
                      'files': archive.namelist(), 'exact_head_matches': []}
            for name in archive.namelist():
                if not name.endswith(('.tsv', '.json', '.jsonl', '.csv')):
                    continue
                content = archive.read(name).decode('utf-8', errors='replace')
                for row in report['rows']:
                    matches = [line for line in content.splitlines() if row['head'] in line]
                    if matches:
                        census['exact_head_matches'].append({'pr': row['pr'], 'head': row['head'],
                                                             'file': name, 'lines': matches})
            census['heads_absent'] = [row['pr'] for row in report['rows']
                if not any(m['pr'] == row['pr'] for m in census['exact_head_matches'])]
            census['interpretation'] = 'Absence from this artifact is not permanent exclusion or rejection.'
            report['census'] = census
            break
        if report['census'] is None:
            report['errors'].append({'census': 'No downloadable census in the three newest batch runs'})
    except Exception as error:
        report['errors'].append({'census': str(error)})
    report['finished_utc'] = datetime.now(timezone.utc).isoformat()
    report['credit'] = {'verified_proofs': 1, 'points': 8, 'open_roots': 0,
                        'scope': 'Carried forward from saved profile, not refreshed by this GitHub snapshot',
                        'profile_snapshot_utc': '2026-12-09T05:57:10.867Z'}
    report['writes_to_github'] = False
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'file': str(args.output), 'states': [{k: r[k] for k in
          ['pr', 'state', 'head', 'checks_total_count', 'combined_status']} for r in report['rows']],
          'census': report['census'], 'errors': report['errors']}, ensure_ascii=False), flush=True)
    return 1 if report['errors'] else 0


if __name__ == '__main__':
    raise SystemExit(main())
