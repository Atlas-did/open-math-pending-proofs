# OpenAI Seymour SNC formalization (pinned independent audit)

- Upstream `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`; attached preprint dated 2026-09-23, PDF Git blob `a00b94c883ab06c2e2ba8a4d3681fe67922fa57e`.
- All 43 original SNC modules are archived under `OAI/Combinatorics/SecondNeighborhood/` with blob and SHA256 manifest.
- Lean 4.34.1; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- `lake build OAI.Combinatorics.SecondNeighborhood.Main`: 1871 jobs, exit 0. Main theorem `OAI.SeymourSecondNeighborhood.exists_goodVertex` uses only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.
- Upstream source modules were not altered. The reproducible audit uses a minimal Lake root with the exact imported Mathlib packages/cache. Full logs and config/source manifests are in `upstream-artifacts/`.

This verifies the Lean proof at this pinned revision; it is separate from peer review of the paper.
