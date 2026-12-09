# de Vallibus 104-vertex certificate: reproducible evidence

This is evidence fixation for an existing certificate credited to `@devallibus`,
not a new theorem, a new minimum-order record, or platform acceptance.
Source reference: [de Vallibus, Zenodo 24723953](https://zenodo.org/records/24723953).
The archived Lean source retains the supplied attribution and header unchanged;
its header's broader geometric/record claims are not independently endorsed by this audit.

Command, run from the existing research project:

```text
lake env lean DeVallibusGraph104.lean
```

Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` returned exit 0
in 46.305 seconds. The 163,472-byte source remained unchanged throughout the run.
Its SHA256 is `6bac27b122ba1356a626e9aac266bd637487b28bc724c2a2a5f2e4eaa07d7015`.

All ten requested main-theorem axiom outputs were present and use only
`propext`, `Classical.choice`, `Quot.sound`. These cover cubicity, 156 edges,
connectedness, Euler arithmetic, absence of C4/C8/C16, a C32 witness, and at least
four automorphisms. In particular, the C4/C8/C16 declarations quantify over
Mathlib `Walk.IsCycle`. The `euler_sphere` declaration is an arithmetic Euler
identity, supported by separate rotation-system certificates; this audit does
not promote it to a formal theorem of topological planar embedding or 3-connectivity.

Resource observations (GiB = 2^30 bytes):

| Measurement | Bytes | GiB |
|---|---:|---:|
| Sampled peak command-tree RSS | 2591186944 | 2.413 |
| Sampled peak command-tree private memory | 4525232128 | 4.215 |
| Lean process observed OS peak working set | 2111135744 | 1.966 |

The monitor sampled the command and its children every nominal 50 ms, excluding
the monitor itself. Sampling can miss short peaks, and summing process RSS may
double-count shared pages. The OS working-set peak is for the Lean process only;
it is not a full-tree peak. Existing Mathlib caches were available; this is not
a clean installation/build benchmark.

- [Full report and resource observations](report.json)
- [Exact audited source](DeVallibusGraph104.lean)
- [Complete combined stdout/stderr](lean.log)

Reproduce with Python plus psutil and an already prepared Lean project:

```text
python tools/audit_lean_certificate.py --project D:/MathResearch/lean/lehmer --source DeVallibusGraph104.lean --output <new-directory>
```

The tool requires a new output directory, records exact source bytes, and fails
its audit on compile failure, missing requested axiom output, unexpected axioms,
or source mutation. The output directory and source SHA bind this observation
to the actual file; platform review and mathematical originality remain separate.
