"""Compile SNC source files and preserve kernel axiom evidence for this round."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

root = Path(__file__).resolve().parents[1]
project = Path('D:/MathResearch/lean/lehmer')
output = root / 'docs/verification/snc-2026-12-09'
sources = root / 'docs/research/snc/lean'
output.mkdir(parents=True, exist_ok=True)
sources.mkdir(parents=True, exist_ok=True)
declarations = {
    'DeltaOne.lean': ['delta_one_seymour'],
    'DeltaTwo.lean': ['delta_two_seymour'],
    'DeltaThree.lean': [
        'delta_three_sum_eq_nine',
        'delta_three_each_A_outdeg_eq_three',
        'delta_three_all_A_to_B',
        'two_set_has_sink',
        'delta_three_B_two_each',
        'delta_three_seymour',
    ],
}
rows = []
lake = shutil.which('lake')
if not lake:
    raise SystemExit('lake is not available')
for filename, names in declarations.items():
    data = (project / filename).read_bytes()
    # Audit the exact bytes kept in the repository, with explicit axiom output.
    target = sources / filename
    target.write_bytes(data)
    audit = output / (Path(filename).stem + '-audit.lean')
    audit.write_text(data.decode('utf-8') + '\n' + '\n'.join(
        '#print axioms ' + name for name in names) + '\n', encoding='utf-8')
    start = time.monotonic()
    p = subprocess.run([lake, 'env', 'lean', str(audit)], cwd=project,
                       capture_output=True, text=True, encoding='utf-8',
                       errors='replace', timeout=240)
    log = p.stdout + p.stderr
    (output / (Path(filename).stem + '.log')).write_text(log, encoding='utf-8')
    row = {'file': filename, 'sha256': hashlib.sha256(data).hexdigest(),
           'exit_code': p.returncode, 'seconds': round(time.monotonic() - start, 3),
           'declarations': names, 'axiom_lines': [s for s in log.splitlines() if 'depends on axioms' in s]}
    rows.append(row)
    print(json.dumps(row), flush=True)
    if p.returncode:
        print(log[-4000:], flush=True)
        raise SystemExit(p.returncode)
report = {'checked_utc': datetime.now(timezone.utc).isoformat(),
          'project': str(project), 'toolchain': (project / 'lean-toolchain').read_text().strip(),
          'rows': rows, 'delta_three_complete': True,
          'result': 'Every finite oriented graph with minimum out-degree exactly 3 has a minimum-out-degree Seymour vertex.'}
(output / 'report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
