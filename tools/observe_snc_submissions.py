"""Read exact PR heads, platform records and the latest batch census; never write GitHub."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from io import BytesIO
import json
import html
import os
from pathlib import Path
import re
import shutil
import subprocess
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
GH = shutil.which('gh') or str(Path(os.environ['LOCALAPPDATA']) / 'Programs/GitHubCLI-2.106.0/bin/gh.exe')
REPO = 'lefttosolve2/open-math-agents'
TARGETS = {
    227704: 'oeis-a276717.R1.H2.R1.H1',
    227672: 'oeis-a303363.R1.H2.R1.H1',
    227679: 'oeis-a306225.R1.H2.R1.H1',
    227680: 'oeis-a283875.R1.H2.R1.H1',
    227694: 'oeis-a087952.R1.H2.R1.H1',
    227697: 'oeis-a256119.R1.H2.R1.H1',
    227709: 'oeis-a338019.R1.H2.R1.H1',
    227682: 'oeis-a349787.R1.H2.R1.H1',
}
ENV = os.environ.copy()
ENV.update(HTTPS_PROXY='http://127.0.0.1:7897', HTTP_PROXY='http://127.0.0.1:7897', GH_PROMPT_DISABLED='1')


def api(path, raw=False):
    p = subprocess.run([GH, 'api', '--method', 'GET', f'/repos/{REPO}/{path}'],
                       env=ENV, capture_output=True, timeout=45)
    if p.returncode:
        raise RuntimeError(p.stderr.decode('utf-8', 'replace')[:500])
    return p.stdout if raw else json.loads(p.stdout)


def observe(item):
    pr, target = item
    row = {'pr': pr, 'id': target}
    try:
        p = api(f'pulls/{pr}')
        row.update(state=p['state'], merged=p['merged'], head=p['head']['sha'],
                   files=p['changed_files'], updated_at=p['updated_at'])
        c = api(f"commits/{p['head']['sha']}/check-runs")
        row['checks'] = [{k: x.get(k) for k in ['name', 'status', 'conclusion']} for x in c['check_runs']]
        u = f'https://lefttosolve.com/api/problems/{target}'
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({'https': ENV['HTTPS_PROXY']}))
        with opener.open(urllib.request.Request(u, headers={'User-Agent': 'SNC-submission-audit'}), timeout=25) as r:
            d = json.load(r)
        row.update(solved=d.get('solved'), solution=d.get('solution'), points=d.get('points'))
    except Exception as e:
        row['error'] = str(e)
    return row


report = {'checked_utc': datetime.now(timezone.utc).isoformat(), 'method': 'read-only REST queries'}
with ThreadPoolExecutor(max_workers=8) as pool:
    report['rows'] = list(pool.map(observe, TARGETS.items()))
try:
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({'https': ENV['HTTPS_PROXY']}))
    with opener.open(urllib.request.Request('https://lefttosolve.com/a/Atlas-did',
            headers={'User-Agent': 'SNC-profile-credit-audit'}), timeout=30) as response:
        profile_html = response.read().decode('utf-8', 'replace')
    profile_text = re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]+>', ' ', profile_html)))
    report['profile_rows'] = {}
    for pr in [227682, 227694]:
        match = re.search(r'PR\s*#\s*' + str(pr) + r'.{0,260}', profile_text, re.IGNORECASE)
        report['profile_rows'][str(pr)] = match.group(0).strip() if match else None
except Exception as e:
    report['profile_error'] = str(e)
try:
    runs = api('actions/workflows/batch-check.yml/runs?per_page=3')['workflow_runs']
    report['batch_runs'] = [{k: r.get(k) for k in ['id', 'status', 'conclusion', 'created_at', 'updated_at', 'html_url']} for r in runs]
    report['census'] = []
    # Read the two most recent actual runs, even if a run is still in progress.
    for run in runs[:2]:
        artifacts = api(f"actions/runs/{run['id']}/artifacts?per_page=100")['artifacts']
        artifact = next((x for x in artifacts if x['name'] == 'bcensus' and not x['expired']), None)
        if not artifact:
            report['census'].append({'run': run['id'], 'available': False})
            continue
        archive = api(f"actions/artifacts/{artifact['id']}/zip", raw=True)
        entries = []
        with zipfile.ZipFile(BytesIO(archive)) as z:
            for info in z.infolist():
                if info.is_dir() or info.file_size > 25_000_000:
                    continue
                text = z.read(info).decode('utf-8', 'replace')
                matches = []
                for line in text.splitlines():
                    ids = [row['pr'] for row in report['rows'] if
                           re.search(r'(?<!\d)' + str(row['pr']) + r'(?!\d)', line)
                           or (row.get('head') and row['head'] in line)]
                    if ids:
                        matches.append({'prs': ids, 'line': line[:1800]})
                entries.append({'file': info.filename, 'bytes': info.file_size,
                                'matching_lines': matches[:100]})
        report['census'].append({'run': run['id'], 'artifact': artifact['id'], 'available': True, 'entries': entries})
except Exception as e:
    report['batch_error'] = str(e)

dest = ROOT / 'docs/platform/submission-followup-2026-12-09.json'
dest.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
print(json.dumps(report, ensure_ascii=True), flush=True)
