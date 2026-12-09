# Verification

Archive date: 2026-12-09; 99/99 archived proofs have a passing audit in one of four
independent groups. The groups were produced in separate runs; the merged index re-checks
every current source hash but does not claim a new single-run 99-file recompilation.

The checker runs the platform's `tools/lint.py`, compares all imported OMA source modules
against the platform snapshot, builds those modules, and compiles each proof with the
platform's root-qualified target guard and `#print axioms OMA.solution`.

Upstream FormalConjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Lean 4.33.1.

This is a local reproduction of those checks, not a platform acceptance verdict.

## Evidence

- [Per-proof index](docs/PROOF-INDEX.md)
- [Merged 99-file index: hashes, targets, axioms, groups](docs/verification/proofs-99.json)
- [Verification guide](docs/verification/README.md)
- [Unified 55-file release manifest](docs/verification/latest.json)
- [Audit report 1](docs/verification/2026-12-03-release-audit/report.json)
- [Audit report 2](docs/verification/2026-12-03-erdos382-certificate/report.json)
- [Audit report 3](docs/verification/2026-12-04-buchi-h3-audit/report.json)

The four groups are 55 (`unified-55`), 7 (`recent-7`), 29 (`remaining-29`) and
8 (`batch-8`). Their catalogue weights are 1288 + 132 + 467 + 124 = 2011.

## Reproduce

Supply an existing platform snapshot and a prepared Lean checkout with
the matching OMAStatements and OMAReductions sources. The checker rejects mismatched imports.

```powershell
python tools/verify_proofs.py --platform <platform-snapshot> --lean-project <pinned-lean-project> --output docs/verification/<new-run> --jobs 2
python tools/refresh_docs.py --reports docs/verification/<new-run>/report.json
```

The output directory must be new. `--only <filename.lean>` audits one proof; pass disjoint successful
reports to `refresh_docs.py` to cover the entire current proof set. A changed or missing source hash
prevents regeneration of a verified index. No GitHub writes are performed.

## Exact targets

| proof | lint target | result |
| --- | --- | --- |
| `Buchi.buchi_problem_M5.R1.H2.R1.H3` | `OMA.R_Buchi_buchi_problem_M5_R1_H2_R1.H3` | passed |
| `Erdos382.erdos_382.parts.ii.R1.H2.R1.H1` | `OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H1` | passed |
| `Erdos853.erdos_853.parts.i.R1.H2.R1.H1` | `OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1.H1` | passed |
| `arxiv-2511.05603.R1.H1` | `OMA.R_arxiv_2511_05603_R1.H1` | passed |
| `arxiv-2512.22413.R1.H1` | `OMA.R_arxiv_2512_22413_R1.H1` | passed |
| `arxiv-2602.08286.R1.H1` | `OMA.R_arxiv_2602_08286_R1.H1` | passed |
| `oeis-a005843.R2.H1` | `OMA.R_oeis_a005843_R2.H1` | passed |
| `oeis-a007491.R1.H1` | `OMA.R_oeis_a007491_R1.H1` | passed |
| `oeis-a059965.R1.H1` | `OMA.R_oeis_a059965_R1.H1` | passed |
| `oeis-a062251.R1.H1` | `OMA.R_oeis_a062251_R1.H1` | passed |
| `oeis-a063793.R1.H1` | `OMA.R_oeis_a063793_R1.H1` | passed |
| `oeis-a065382.R1.H1` | `OMA.R_oeis_a065382_R1.H1` | passed |
| `oeis-a069160.R1.H1` | `OMA.R_oeis_a069160_R1.H1` | passed |
| `oeis-a073316.R1.H1` | `OMA.R_oeis_a073316_R1.H1` | passed |
| `oeis-a077510.R1.H1` | `OMA.R_oeis_a077510_R1.H1` | passed |
| `oeis-a083382.R1.H2.R1.H1` | `OMA.R_oeis_a083382_R1_H2_R1.H1` | passed |
| `oeis-a083414.R1.H1` | `OMA.R_oeis_a083414_R1.H1` | passed |
| `oeis-a087811.R1.H1` | `OMA.R_oeis_a087811_R1.H1` | passed |
| `oeis-a087952.R1.H1` | `OMA.R_oeis_a087952_R1.H1` | passed |
| `oeis-a092950.R1.H1` | `OMA.R_oeis_a092950_R1.H1` | passed |
| `oeis-a095017.R1.H1` | `OMA.R_oeis_a095017_R1.H1` | passed |
| `oeis-a099501.R1.H1` | `OMA.R_oeis_a099501_R1.H1` | passed |
| `oeis-a101183.R1.H1` | `OMA.R_oeis_a101183_R1.H1` | passed |
| `oeis-a103274.R1.H1` | `OMA.R_oeis_a103274_R1.H1` | passed |
| `oeis-a108068.R1.H1` | `OMA.R_oeis_a108068_R1.H1` | passed |
| `oeis-a154257.R1.H1` | `OMA.R_oeis_a154257_R1.H1` | passed |
| `oeis-a154258.R1.H1` | `OMA.R_oeis_a154258_R1.H1` | passed |
| `oeis-a154285.R1.H1` | `OMA.R_oeis_a154285_R1.H1` | passed |
| `oeis-a154940.R1.H1` | `OMA.R_oeis_a154940_R1.H1` | passed |
| `oeis-a155860.R1.H1` | `OMA.R_oeis_a155860_R1.H1` | passed |
| `oeis-a182049.R1.H1` | `OMA.R_oeis_a182049_R1.H1` | passed |
| `oeis-a188861.R1.H1` | `OMA.R_oeis_a188861_R1.H1` | passed |
| `oeis-a204844.R1.H1` | `OMA.R_oeis_a204844_R1.H1` | passed |
| `oeis-a205321.R1.H1` | `OMA.R_oeis_a205321_R1.H1` | passed |
| `oeis-a212487.R1.H1` | `OMA.R_oeis_a212487_R1.H1` | passed |
| `oeis-a212488.R1.H1` | `OMA.R_oeis_a212488_R1.H1` | passed |
| `oeis-a213883.R1.H1` | `OMA.R_oeis_a213883_R1.H1` | passed |
| `oeis-a214495.R1.H1` | `OMA.R_oeis_a214495_R1.H1` | passed |
| `oeis-a214496.R1.H1` | `OMA.R_oeis_a214496_R1.H1` | passed |
| `oeis-a214498.R1.H1` | `OMA.R_oeis_a214498_R1.H1` | passed |
| `oeis-a216539.R1.H1` | `OMA.R_oeis_a216539_R1.H1` | passed |
| `oeis-a228144.R1.H1` | `OMA.R_oeis_a228144_R1.H1` | passed |
| `oeis-a232186.R1.H1` | `OMA.R_oeis_a232186_R1.H1` | passed |
| `oeis-a234429.R1.H1.R1.H1` | `OMA.R_oeis_a234429_R1_H1_R1.H1` | passed |
| `oeis-a234429.R1.H2.R1.H1` | `OMA.R_oeis_a234429_R1_H2_R1.H1` | passed |
| `oeis-a234429.R1.H3.R1.H1` | `OMA.R_oeis_a234429_R1_H3_R1.H1` | passed |
| `oeis-a237710.R1.H1` | `OMA.R_oeis_a237710_R1.H1` | passed |
| `oeis-a258173.R1.H1` | `OMA.R_oeis_a258173_R1.H1` | passed |
| `oeis-a261176.R1.H1` | `OMA.R_oeis_a261176_R1.H1` | passed |
| `oeis-a279040.R1.H1` | `OMA.R_oeis_a279040_R1.H1` | passed |
| `oeis-a307542.R1.H1` | `OMA.R_oeis_a307542_R1.H1` | passed |
| `oeis-a361930.R1.H1` | `OMA.R_oeis_a361930_R1.H1` | passed |
| `oeis-a362018.R1.H1` | `OMA.R_oeis_a362018_R1.H1` | passed |
| `oeis-a369831.R1.H1` | `OMA.R_oeis_a369831_R1.H1` | passed |
| `oeis-a389835.R1.H1` | `OMA.R_oeis_a389835_R1.H1` | passed |

## Limits

- Catalogue points do not establish novelty, awarded points or platform acceptance.
- Online duplicate and PR checks are separate from kernel verification.
- The separate mo-181683 proof is not included in this batch.
| oeis-a077391.R1.H1 | step | true | OMA.R_oeis_a077391_R1.H1 |
| oeis-a133411.R1.H1 | step | true | OMA.R_oeis_a133411_R1.H1 |
| mo-258197.R1.H1 | step | true | OMA.R_mo_258197_R1.H1 |
| mse-1348354.R1.H1 | step | true | OMA.R_mse_1348354_R1.H1 |
| oeis-a005563.R1.H1 | step | true | OMA.R_oeis_a005563_R1.H1 |
| mo-450771.R1.H1 | step | true | OMA.R_mo_450771_R1.H1 |
| oeis-a007491.R2.H2 | step | true | OMA.R_oeis_a007491_R2.H2 |
| oeis-a032448.R1.H1 | step | true | OMA.R_oeis-a032448_R1_H1 |
| oeis-a022552.R1.H1 | step | true | OMA.R_oeis-a022552_R1_H1 |
| oeis-a008621.R1.H1 | step | true | OMA.R_oeis_a008621_R1.H1 |
| oeis-a063897.R1.H1 | step | true | OMA.R_oeis_a063897_R1.H1 |
| oeis-a090530.R1.H1 | step | true | OMA.R_oeis-a090530_R1_H1 |
| oeis-a155904.R1.H1 | step | true | OMA.R_oeis-a155904_R1_H1 |
| oeis-a159802.R1.H1 | step | true | OMA.R_oeis_a159802_R1.H1 |
| oeis-a100801.R1.H1 | step | true | OMA.R_oeis_a100801_R1.H1 |
| oeis-a083396.R1.H1 | step | true | OMA.R_oeis_a083396_R1.H1 |
| oeis-a088910.R1.H1 | step | true | OMA.R_oeis_a088910_R1.H1 |
| oeis-a240130.R1.H1 | step | true | OMA.R_oeis-a240130_R1_H1 |
| oeis-a240232.R1.H1 | step | true | OMA.R_oeis-a240232_R1_H1 |
| oeis-a224794.R1.H1 | step | true | OMA.R_oeis_a224794_R1.H1 |
| oeis-a243374.R1.H1 | step | true | OMA.R_oeis_a243374_R1.H1 |
| oeis-a238268.R1.H1 | step | true | OMA.R_oeis_a238268_R1.H1 |
| oeis-a230223.R1.H1 | step | true | OMA.R_oeis_a230223_R1.H1 |
| oeis-a228428.R1.H1 | step | true | OMA.R_oeis_a228428_R1.H1 |
| oeis-a241535.R1.H1 | step | true | OMA.R_oeis_a241535_R1.H1 |
| oeis-a230140.R1.H1 | step | true | OMA.R_oeis_a230140_R1.H1 |
| oeis-a228429.R1.H1 | step | true | OMA.R_oeis_a228429_R1.H1 |
| oeis-a240708.R1.H1 | step | true | OMA.R_oeis_a240708_R1.H1 |
| oeis-a240712.R1.H1 | step | true | OMA.R_oeis_a240712_R1.H1 |
| oeis-a078611.R1.H1 | step | true | OMA.R_oeis_a078611_R1.H1 |
| oeis-a316141.R1.H1 | step | true | OMA.R_oeis_a316141_R1.H1 |
| OeisA93818.conjecture.R1.H1 | step | true | OMA.R_OeisA93818_conjecture_R1.H1 |
| OeisA237720.conjecture_2.R1.H1 | step | true | OMA.R_OeisA237720_conjecture_2_R1.H1 |
| OeisA120424.conjecture2.R2.H1 | step | true | OMA.R_OeisA120424_conjecture2_R2.H1 |
| OeisA255916.conjecture_1.R2.H1 | step | true | OMA.R_OeisA255916_conjecture_1_R2.H1 |
| OeisA230507.conjecture_1.R2.H1 | step | true | OMA.R_OeisA230507_conjecture_1_R2.H1 |
