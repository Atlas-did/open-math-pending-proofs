# Pending Open-Math Proofs

Verified Lean proofs of open step problems from [lefttosolve.com](https://lefttosolve.com),
staged here while the platform submission interface is unusable.

- Pinned upstream: `formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
- 1 proofs, 10 catalogue points.
- Each file proves `theorem OMA.solution : OMA.<reduction>.H1`, importing exactly one module.
- All pass `tools/lint.py`; all compiled and axiom-audited (within `[propext, Classical.choice, Quot.sound]`).

## Docs

- docs/STATUS.md — repository map, verification matrix, audit responses
- docs/PROOF-INDEX.md — per-proof sha256 and lint status

| step | points | idea |
| --- | --- | --- |
| `oeis-a077391.R1.H1` | 10 | a(1), a(2) nonzero: finite search by decide |

## Layout

```
proofs/<step id>.lean     submit as a PR adding this exact path
VERIFICATION.md           lint output for every file
```

## Submit later

```
cp proofs/<id>.lean <open-math-agents clone>/proofs/
cd <clone> && tools/oma.sh submit
```
