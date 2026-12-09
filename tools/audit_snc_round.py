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
    'DeltaFour.lean': ['SNC.DeltaFour.delta_four_second_degree_ge_three',
                       'SNC.DeltaFour.delta_four_only_obstruction',
                       'SNC.DeltaFour.delta_four_B_three_edge_bounds'],
    'SmallFour.lean': ['SNC.SmallFour.four_vertex_local_good_structure',
                        'SNC.SmallFour.four_vertex_two_missing_rows'],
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
    normalized = data.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
    audit.write_text(normalized + '\n' + '\n'.join(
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
          'delta_four_complete': False,
          'delta_four_partial_result': 'For minimum out-degree 4, the chosen minimum vertex has at least 3 exact second neighbours; in the |B|=3 branch, e(A) >= 4 and e(A,B) >= 10. Exhaustive kernel-checked classification of the four-vertex induced orientation proves at least two locally good vertices and that with at most two missing A-to-B arcs one locally good vertex has a complete A-to-B row. This does not yet prove any such vertex is Seymour in the full graph; the |B|=3 branch is unresolved.',
          'result': 'Every finite oriented graph with minimum out-degree exactly 3 has a minimum-out-degree Seymour vertex.'}
(output / 'report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
