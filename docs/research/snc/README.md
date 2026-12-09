# SNC research (2026-12-09)

This folder preserves the local SNC study sources and human-readable explanations.

- [Lecture 06](lecture-06.md): handwritten δ=2/3 arguments and exposition of the reported 2026 OpenAI preprint.
- [δ=3 progress](delta-three-progress.md): exact formalized statements and remaining work.
- `lean/DeltaOne.lean`, `lean/DeltaTwo.lean`, `lean/DeltaThree.lean`: independently compiled files using Lean 4.36 and Mathlib; their shared global definitions mean they should be compiled separately.
- [Audit](../../verification/snc-2026-12-09/report.json): exact source hashes, exit codes and printed axioms.

The current round completes `delta_three_seymour`: minimum out-degree exactly 3 guarantees a minimum-degree Seymour vertex. In the |B|=2 case it proves Σ d⁺(a)=9, each d⁺(a)=3, all A→B arcs, then uses a sink of B to place at least three second neighbours of each a∈A. This avoids formalizing the stronger handwritten claim d⁺⁺(a)≥4. The handwritten argument and the locally verified Lean declarations are identified separately.

The OpenAI formalization was previously scanned statically, not built here. Its independent kernel audit remains outstanding; this round makes no new verification claim about that repository.
