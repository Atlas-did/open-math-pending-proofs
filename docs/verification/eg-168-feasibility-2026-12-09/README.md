# C24+H7 (168 vertices): limited feasibility measurement

This directory is a performance assessment, not a completed Lean graph certificate.
The input graph6 is fixed by SHA256
`94617cd58ca3ae209a49c8188f4d3a740335118ca0da940afc66efa4084fcf45`.

| Check | Result | Elapsed | Memory observation |
|---|---|---:|---|
| Python exhaustive simple-cycle DFS through 16 | 443,495 search calls; C4/C8/C16 absent | 0.144 s | process OS peak working set 41,984,000 bytes (40.04 MiB) |
| Lean ordinary `decide`, root-zero Boolean C16 search | compile exit 0; standard axioms only | 39.992 s | sampled command-tree RSS peak 2,690,539,520 bytes (2.506 GiB) |

The Lean command had a 120-second process deadline and a finite heartbeat limit;
it finished before either limit. Timings include the Lean project's normal
startup and imports, so they cannot be multiplied by 168 to predict a complete run.

The Lean theorem proves exactly that the explicitly defined Boolean search
from vertex zero returns false. It does **not** cover all roots, prove a soundness
bridge from Mathlib `Walk.IsCycle`, or prove the graph6 decoder/graph identification
inside Lean. The Python enumeration is not an axiom-free proof of the graph theorem.

The first audit parser treated the short `#print axioms root_zero_search` name as
missing, despite Lean printing `EGC16Probe.root_zero_search`. The parser now resolves
unique fully qualified suffix matches. The report preserves that initial parser
result and notes revalidation of the existing output; no second compile is implied.

The measurement supports a **bounded prototype** if this line is resumed, not a
promise of delivery. Remaining work is universal root coverage, the simple-cycle
soundness bridge, explicit-data checks, and full resource measurements. Prefer
reusing existing gadget/quotient proofs over an unbounded brute-force attempt.
No full 168-vertex certificate was started in this round.

- [Python measurement](c24-h7-168-benchmark.json)
- [Lean measurement and exact source hash](report.json)
- [Single-root Lean probe](EG168C16Probe.lean)
- [Lean output](lean.log)

Generators and measurement scripts: `tools/generate_eg_probe.py`,
`tools/benchmark_eg_cycles.py`, and `tools/audit_lean_certificate.py`.
All outcomes are reproductions/probes; no novelty or platform acceptance is claimed.
