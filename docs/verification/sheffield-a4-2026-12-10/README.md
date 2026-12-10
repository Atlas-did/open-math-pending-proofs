# Sheffield–Xi finite witness: local Lean verification

This directory preserves a copy of the 12-vertex `(5,5)` witness and a small
runner for the two checked declarations. It verifies the finite graph and the
same unfolded predicate body used by the pinned REUF2F statement. It does not
prove the arbitrary-order abelian obstruction or the full refutation.

Run from this directory, pointing at an existing Lean 4.36.0 project whose
Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```powershell
python verify.py --project D:\MathResearch\lean\lehmer
```

The runner records the source and manifest hashes, elapsed time, exit code and
`#print axioms` output in [report.json](report.json); the compiler output is in
[lean.log](lean.log). The run completed successfully on 2026-12-10 in 36.248
seconds, with only `propext`, `Classical.choice` and `Quot.sound` for each
declaration. Source SHA-256: `0270e1b26155de2370a6d74bd535da3418d6df09bdf4fa2b4c167cef8f5d34fa`.

This is an independent local finite-witness check. It is not a rebuild of the
external Lean refutation, a mathematical peer review, or a platform acceptance.
