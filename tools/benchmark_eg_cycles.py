#!/usr/bin/env python3
"""Measure one bounded simple-cycle enumeration; no Lean-proof claim."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path
import time

import networkx as nx
import psutil


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--graph', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--max-length', type=int, default=16)
    args = parser.parse_args()
    if args.output.exists():
        parser.error('output must be new')
    if not 3 <= args.max_length <= 16:
        parser.error('this benchmark is limited to maximum length 3..16')
    module_path = Path(__file__).resolve().parents[1] / 'docs/research/erdos-gyarfas-audit/audit_graphs.py'
    spec = importlib.util.spec_from_file_location('eg_audit', module_path)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    data = args.graph.read_bytes()
    graph = nx.from_graph6_bytes(data.strip().split()[0])
    started = datetime.now(timezone.utc).isoformat()
    tick = time.monotonic()
    result = audit.short_cycles(graph, max_length=args.max_length)
    elapsed = time.monotonic() - tick
    memory = psutil.Process().memory_info()
    report = {
        'started_utc': started, 'finished_utc': datetime.now(timezone.utc).isoformat(),
        'method': 'Python exhaustive simple-path DFS; minimum root and first<last cycle representative',
        'graph': args.graph.name, 'graph6_sha256': hashlib.sha256(data).hexdigest(),
        'vertices': len(graph), 'edges': graph.number_of_edges(),
        'degree_set': sorted(set(dict(graph.degree()).values())),
        'elapsed_seconds': round(elapsed, 3),
        'observed_os_peak_process_working_set_bytes': getattr(memory, 'peak_wset', None),
        'final_process_rss_bytes': memory.rss,
        'memory_scope': 'This Python process only, including imports; not a Lean or process-tree benchmark.',
        'is_lean_proof': False, 'novelty_claim': False,
        'conclusion_scope': 'Enumeration through the stated maximum length only; no claim about 32/64/128.',
        **result,
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report), flush=True)


if __name__ == '__main__':
    main()
