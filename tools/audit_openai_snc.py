"""Audit the pinned OpenAI Seymour SNC Lean source closure without changing it."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
UPSTREAM = Path('D:/MathResearch/repos/openai-snc-adc7f124')
PROJECT = UPSTREAM / 'lean'
SOURCE = UPSTREAM / 'lean/OAI/Combinatorics/SecondNeighborhood'
DEST = ROOT / 'docs/research/snc/openai-lean'
EVIDENCE = ROOT / 'docs/verification/openai-snc-adc7f124'
TOOLCHAIN = 'leanprover/lean4:v4.34.1'
MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
COMMIT = 'adc7f1241b42e322a6451854ab7e4b4c146bf78a'


def run(args, cwd, log):
    start = time.monotonic()
    with log.open('w', encoding='utf-8') as f:
        p = subprocess.run(args, cwd=cwd, stdout=f, stderr=subprocess.STDOUT,
                           text=True, encoding='utf-8', errors='replace', timeout=1800)
    return {'command': args, 'cwd': str(cwd), 'exit_code': p.returncode,
            'seconds': round(time.monotonic() - start, 3), 'log': str(log)}


EVIDENCE.mkdir(parents=True, exist_ok=True)
DEST.mkdir(parents=True, exist_ok=True)
files = sorted(SOURCE.glob('*.lean'))
records = []
for p in files:
    data = p.read_bytes()
    rel = Path('OAI/Combinatorics/SecondNeighborhood') / p.name
    out = DEST / rel
    out.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(p, out)
    records.append({'path': str(rel).replace('\\', '/'), 'bytes': len(data),
                    'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
                    'sha256': hashlib.sha256(data).hexdigest()})

main = SOURCE / 'Main.lean'
main_text = main.read_text(encoding='utf-8')
theorem = re.search(r'^theorem\s+(\S+)', main_text, re.M)
if not theorem or theorem.group(1) != 'exists_goodVertex':
    raise RuntimeError('Could not identify the upstream main theorem')
audit = PROJECT / 'VerifySNC.lean'
audit.write_text('import OAI.Combinatorics.SecondNeighborhood.Main\n\n#print axioms '
                  + 'OAI.SeymourSecondNeighborhood.' + theorem.group(1) + '\n', encoding='utf-8')

# The upstream lakefile configures every OpenAI/math project and has custom
# Lean-4.34 compatibility hooks. For an independent, read-only theorem check,
# use a temporary minimal Lake root with the exact Mathlib revision and only the
# Mathlib modules in this 43-file import closure. No upstream .lean is patched.
build = run(['lake', 'build', 'OAI.Combinatorics.SecondNeighborhood.Main'], PROJECT,
            EVIDENCE / 'build.log')
axioms = run(['lake', 'env', 'lean', 'VerifySNC.lean'], PROJECT,
             EVIDENCE / 'axioms.log')
if build['exit_code'] or axioms['exit_code']:
    raise SystemExit('SNC source build or axiom audit failed; inspect saved logs')

axiom_log = (EVIDENCE / 'axioms.log').read_text(encoding='utf-8', errors='replace')
axiom_lines = [x for x in axiom_log.splitlines() if 'depends on axioms:' in x]
expected_axioms = ['propext', 'Classical.choice', 'Quot.sound']
if len(axiom_lines) != 1 or any(x not in axiom_lines[0] for x in expected_axioms) or 'sorryAx' in axiom_log:
    raise RuntimeError('Unexpected axiom output; inspect axioms.log')

patterns = {
    'sorry': r'\bsorry\b', 'admit': r'\badmit\b', 'axiom': r'\baxiom\b',
    'native_decide': r'\bnative_decide\b', 'unsafe': r'\bunsafe\b',
    'implemented_by': r'\bimplemented_by\b', 'extern': r'\bextern\b',
    'macro': r'\bmacro\b', 'elab': r'\belab\b', 'initialize': r'\binitialize\b',
    'run_cmd': r'\brun_cmd\b',
}
scan = {name: [] for name in patterns}
for p in files:
    text = p.read_text(encoding='utf-8')
    for name, pattern in patterns.items():
        if re.search(pattern, text):
            scan[name].append(p.name)

report = {
    'checked_utc': datetime.now(timezone.utc).isoformat(),
    'upstream': {'repository': 'openai/math', 'commit': COMMIT,
                 'paper_date': '2026-09-23', 'paper_git_blob': 'a00b94c883ab06c2e2ba8a4d3681fe67922fa57e'},
    'project': {'toolchain': TOOLCHAIN, 'mathlib_commit': MATHLIB,
                'verification_scope': 'The exact 43-file SecondNeighborhood import closure; imported Mathlib modules compiled from the pinned source cache.',
                'build_strategy': 'Minimal Lake root with pinned Mathlib and exact imported modules. Upstream source files were not modified; the monorepo-wide Lake file has unrelated dependencies and Lean-4.34 compatibility hooks.'},
    'source_files': records,
    'source_file_count': len(records),
    'source_scan': scan,
    'build': build,
    'axiom_audit': {**axioms, 'declaration': theorem.group(1),
                    'output': axiom_lines[0], 'expected_standard_axioms': expected_axioms,
                    'contains_sorryAx': 'sorryAx' in axiom_log},
}
(EVIDENCE / 'report.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
(DEST / 'source-manifest.json').write_text(json.dumps({'repository': 'openai/math', 'commit': COMMIT,
    'toolchain': TOOLCHAIN, 'mathlib': MATHLIB, 'files': records}, indent=2) + '\n', encoding='utf-8')
print(json.dumps({k: report[k] for k in ['checked_utc', 'upstream', 'project', 'source_file_count',
      'source_scan', 'build', 'axiom_audit']}, indent=2), flush=True)
