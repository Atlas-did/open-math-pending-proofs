# Reproduce this check

The source copy in this folder is immutable OpenAI code at `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. All module hashes are recorded in `source-manifest.json`. `LICENSE` is the upstream license. `upstream-lakefile.lean` and `upstream-lake-manifest.json` are kept for provenance; they are not evaluated by this isolated check.

Use a separate copy of this folder as the build root. Keep `OAI/`, `lakefile.toml`, `lean-toolchain`, and the minimal `lake-manifest.json`; run:

```powershell
elan toolchain install leanprover/lean4:v4.34.1
lake exe cache get Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Algebra.MvPolynomial.Funext Mathlib.Combinatorics.Hall.Finite
lake build OAI.Combinatorics.SecondNeighborhood.Main
lake env lean upstream-artifacts/lean/VerifySNC.lean
```

Fetch all Mathlib modules listed in `upstream-artifacts/import-closure.json` (or run `lake exe cache get` for the entire cache). The local audit used every listed import and its dependency closure. For exact reconstruction without full Git histories, prepare `.lake/packages/<name>` at each manifest revision with depth-one `git fetch origin <sha>` and detached checkout. The build root uses the original toolchain and exact Mathlib source revision, with `autoImplicit=false`; no theorem is modified.

`upstream-artifacts/snc-build.log` records the initial non-cached build, including all 43 SNC modules. The rerun and final axiom print are in `docs/verification/openai-snc-adc7f124/` of the parent repository.
