# SNC research (2026-12-09)

This folder preserves the local SNC study sources and human-readable explanations.

- [Lecture 06](lecture-06.md): handwritten δ=2/3 arguments and exposition of the reported 2026 OpenAI preprint.
- [δ=3 progress](delta-three-progress.md): exact formalized statements and remaining work.
- `lean/DeltaOne.lean`, `lean/DeltaTwo.lean`, `lean/DeltaThree.lean`: independently compiled files using Lean 4.36 and Mathlib; their shared global definitions mean they should be compiled separately.
- [Audit](../../verification/snc-2026-12-09/report.json): exact source hashes, exit codes and printed axioms.
- [Known counterexample to the unrestricted minimum-degree strengthening](minimum-counterexample/report.json): the 21-vertex q=r=1 instance of Sadhukhan--Sen Theorem 1.2 has a unique minimum-outdegree vertex with outdegree 5 and exact second outdegree 4. Our explicit Lean reproduction compiles with standard axioms only. It does not settle delta=4 or refute SNC.

The current round completes `delta_three_seymour`: minimum out-degree exactly 3 guarantees a minimum-degree Seymour vertex. In the |B|=2 case it proves Σ d⁺(a)=9, each d⁺(a)=3, all A→B arcs, then uses a sink of B to place at least three second neighbours of each a∈A. This avoids formalizing the stronger handwritten claim d⁺⁺(a)≥4. The handwritten argument and the locally verified Lean declarations are identified separately.

The OpenAI SNC formalization has now independently built and axiom-audited at pinned Lean/Mathlib versions. [Exact sources, license and reproduction](openai-lean/README.md); [audit report](../../verification/openai-snc-adc7f124/report.json).

`lean/DeltaFour.lean` proves the minimum-degree-4 second-degree lower bound 3, reduces the only obstruction to |B|=3, and shows there e(A)≥4 and e(A,B)≥10. The full δ=4 strengthening is not yet proved.

`lean/SmallFour.lean` adds an exhaustive kernel-checked classification for the induced orientation on A (four vertices). With no sink, it has at least two vertices locally satisfying d⁺⁺_A≥d⁺_A; if there are exactly two, both have internal outdegree 1. Together with at most two missing A→B arcs and the minimum-degree row inequality, this gives a locally good a∈A with all three A→B arcs. The local second-neighbour count does not yet control all contributions from B, so it does not settle δ=4.


## Platform and originality status — 2026-12-09

The platform root `opg-seymours-second-neighbourhood-conjecture` is `kind=known` and has an AkiRA-COM-FP solution record dated 2026-11-27. This folder is independent learning/formalization and reproduction, not a claim to the first full SNC proof. The minimum-degree-4 strengthening is not finished here; check its literature status before calling it an open research problem. See [the cross-platform report](../../PROGRESS-2026-12-09.md).
