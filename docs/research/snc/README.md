# SNC research (2026-12-09)

This folder preserves the local SNC study sources and human-readable explanations.

- [Lecture 06](lecture-06.md): handwritten δ=2/3 arguments and exposition of the reported 2026 OpenAI preprint.
- [δ=3 progress](delta-three-progress.md): exact formalized statements and remaining work.
- `lean/DeltaOne.lean`, `lean/DeltaTwo.lean`, `lean/DeltaThree.lean`: independently compiled files using Lean 4.36 and Mathlib; their shared global definitions mean they should be compiled separately.
- [Audit](../../verification/snc-2026-12-09/report.json): exact source hashes, exit codes and printed axioms.
- [Known counterexample to the unrestricted minimum-degree strengthening](minimum-counterexample/report.json): the 21-vertex q=r=1 instance of Sadhukhan--Sen Theorem 1.2 has a unique minimum-outdegree vertex with outdegree 5 and exact second outdegree 4. Our explicit Lean reproduction compiles with standard axioms only. It does not settle delta=4 or refute SNC.

The current round completes `delta_three_seymour`: minimum out-degree exactly 3 guarantees a minimum-degree Seymour vertex. In the |B|=2 case it proves Σ d⁺(a)=9, each d⁺(a)=3, all A→B arcs, then uses a sink of B to place at least three second neighbours of each a∈A. This avoids formalizing the stronger handwritten claim d⁺⁺(a)≥4. The handwritten argument and the locally verified Lean declarations are identified separately.

The OpenAI SNC formalization has now independently built and axiom-audited at pinned Lean/Mathlib versions. [Exact sources, license and reproduction](openai-lean/README.md); [audit report](../../verification/openai-snc-adc7f124/report.json).

`lean/DeltaFour.lean` now contains the complete formalization `delta_four_seymour`: every finite oriented graph with minimum out-degree 4 has a vertex of out-degree exactly 4 whose exact second out-degree is at least 4. The proof reduces to |B|=3, observes that the four-vertex induced orientation on A has at most six arcs while every vertex has at least one internal out-arc, so some a∈A has exactly one internal out-arc; minimum degree then forces all three A→B arcs, giving d⁺(a)=4. Counting arcs from B gives at least seven arcs to U=N⁺(B)\(A∪B), hence |U|≥3; all of U lies in N⁺⁺(a), and one further local second neighbour gives d⁺⁺(a)≥4. Lean 4.36.0 returns exit 0, 94.96 s first run / 39 s warm rerun, with axioms `[propext, Classical.choice, Quot.sound]` and no `sorryAx`. This is a formalization of the weaker Seymour consequence of [Bai--Li--Park, arXiv:2607.18047v2, Theorem 1.4](https://arxiv.org/abs/2607.18047); the paper proves the stronger complete-matching conclusion. Details and the full proof route are in [δ=4 status](DELTA4-STATUS-2026-12-09.md), with machine-readable evidence in [the audit report](../../verification/snc-delta4-2026-12-09/report.json).

`lean/SmallFour.lean` adds an exhaustive kernel-checked classification for the induced orientation on A (four vertices). With no sink, it has at least two vertices locally satisfying d⁺⁺_A≥d⁺_A; if there are exactly two, both have internal outdegree 1. The strengthened lemma `four_vertex_two_missing_rows_min` also guarantees internal outdegree exactly one. It compiles under Lean 4.36.0 with standard axioms only, but the final `delta_four_seymour` proof uses the shorter counting route and does not depend on it.


## Platform and originality status — 2026-12-09

The platform root `opg-seymours-second-neighbourhood-conjecture` is `kind=known` and has an AkiRA-COM-FP solution record dated 2026-11-27. This folder is independent learning/formalization and reproduction, not a claim to the first full SNC proof. The minimum-degree-4 cardinality conclusion is now complete locally and known in the literature; no new platform solve is claimed. See [the completion note and exact compiler receipt](DELTA4-COMPLETION.md) and [the cross-platform report](../../PROGRESS-2026-12-09.md).
