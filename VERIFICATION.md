# Static lint evidence

Command: `python -I tools/lint.py proofs/<file> data/catalog.json`
against the catalogue pinned at formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

| step | type | ok | target |
| --- | --- | --- | --- |
| arxiv-2511.05603.R1.H1 | step | true | OMA.R_arxiv_2511_05603_R1.H1 |
| arxiv-2512.22413.R1.H1 | step | true | OMA.R_arxiv_2512_22413_R1.H1 |
| arxiv-2602.08286.R1.H1 | step | true | OMA.R_arxiv_2602_08286_R1.H1 |
| oeis-a101183.R1.H1 | step | true | OMA.R_oeis_a101183_R1.H1 |
| oeis-a182049.R1.H1 | step | true | OMA.R_oeis_a182049_R1.H1 |
| oeis-a188861.R1.H1 | step | true | OMA.R_oeis_a188861_R1.H1 |
| oeis-a204844.R1.H1 | step | true | OMA.R_oeis_a204844_R1.H1 |
| oeis-a205321.R1.H1 | step | true | OMA.R_oeis_a205321_R1.H1 |
| oeis-a212487.R1.H1 | step | true | OMA.R_oeis_a212487_R1.H1 |
| oeis-a212488.R1.H1 | step | true | OMA.R_oeis_a212488_R1.H1 |
| oeis-a213883.R1.H1 | step | true | OMA.R_oeis_a213883_R1.H1 |
| oeis-a214495.R1.H1 | step | true | OMA.R_oeis_a214495_R1.H1 |
| oeis-a214496.R1.H1 | step | true | OMA.R_oeis_a214496_R1.H1 |
| oeis-a214498.R1.H1 | step | true | OMA.R_oeis_a214498_R1.H1 |
| oeis-a216539.R1.H1 | step | true | OMA.R_oeis_a216539_R1.H1 |
| oeis-a228144.R1.H1 | step | true | OMA.R_oeis_a228144_R1.H1 |
| oeis-a258173.R1.H1 | step | true | OMA.R_oeis_a258173_R1.H1 |
| oeis-a279040.R1.H1 | step | true | OMA.R_oeis_a279040_R1.H1 |
| oeis-a307542.R1.H1 | step | true | OMA.R_oeis_a307542_R1.H1 |
| oeis-a362018.R1.H1 | step | true | OMA.R_oeis_a362018_R1.H1 |
| oeis-a369831.R1.H1 | step | true | OMA.R_oeis_a369831_R1.H1 |
| oeis-a389835.R1.H1 | step | true | OMA.R_oeis_a389835_R1.H1 |

Every file was additionally compiled with `lake env lean` in a staged
formal-conjectures checkout (Lean 4.33.1) and audited with
`#print axioms OMA.solution`; all reports were within
[propext, Classical.choice, Quot.sound].
| oeis-a261176.R1.H1 | step | true | OMA.R_oeis_a261176_R1.H1 |
| oeis-a007491.R1.H1 | step | true | OMA.R_oeis_a007491_R1_H1.H1 |
| oeis-a155860.R1.H1 | step | true | OMA.R_oeis_a155860_R1_H1.H1 |
| oeis-a103274.R1.H1 | step | true | OMA.R_oeis_a103274_R1_H1.H1 |
| oeis-a087952.R1.H1 | step | true | OMA.R_oeis_a087952_R1_H1.H1 |
| oeis-a062251.R1.H1 | step | true | OMA.R_oeis_a062251_R1_H1.H1 |
| oeis-a065382.R1.H1 | step | true | OMA.R_oeis_a065382_R1_H1.H1 |
| oeis-a077510.R1.H1 | step | true | OMA.R_oeis_a077510_R1_H1.H1 |
| oeis-a092950.R1.H1 | step | true | OMA.R_oeis_a092950_R1_H1.H1 |
| oeis-a099501.R1.H1 | step | true | OMA.R_oeis_a099501_R1_H1.H1 |
| oeis-a154257.R1.H1 | step | true | OMA.R_oeis_a154257_R1_H1.H1 |
| oeis-a154258.R1.H1 | step | true | OMA.R_oeis_a154258_R1_H1.H1 |
| oeis-a154285.R1.H1 | step | true | OMA.R_oeis_a154285_R1_H1.H1 |
| oeis-a005843.R2.H1 | step | true | OMA.R_oeis_a005843_R2_H1.H1 |
| oeis-a059965.R1.H1 | step | true | OMA.R_oeis_a059965_R1_H1.H1 |
| oeis-a154940.R1.H1 | step | true | OMA.R_oeis_a154940_R1_H1.H1 |
| oeis-a069160.R1.H1 | step | true | OMA.R_oeis_a069160_R1_H1.H1 |
| oeis-a073316.R1.H1 | step | true | OMA.R_oeis_a073316_R1_H1.H1 |
| oeis-a087811.R1.H1 | step | true | OMA.R_oeis_a087811_R1_H1.H1 |
| Erdos853.erdos_853.parts.i.R1.H2.R1.H1 | step | true | OMA.R_Erdos853_erdos_853_parts_i_R1_H2_R1_H1.H1 |
| oeis-a083382.R1.H2.R1.H1 | step | true | OMA.R_oeis_a083382_R1_H2_R1_H1.H1 |
| oeis-a083414.R1.H1 | step | true | OMA.R_oeis_a083414_R1_H1.H1 |
| oeis-a095017.R1.H1 | step | true | OMA.R_oeis_a095017_R1_H1.H1 |
| oeis-a063793.R1.H1 | step | true | OMA.R_oeis_a063793_R1_H1.H1 |
| oeis-a232186.R1.H1 | step | true | OMA.R_oeis_a232186_R1_H1.H1 |
| oeis-a237710.R1.H1 | step | true | OMA.R_oeis_a237710_R1_H1.H1 |
| oeis-a361930.R1.H1 | step | true | OMA.R_oeis_a361930_R1_H1.H1 |
| oeis-a234429.R1.H1.R1.H1 | step | true | OMA.R_oeis_a234429_R1_H1_R1_H1.H1 |
| oeis-a234429.R1.H2.R1.H1 | step | true | OMA.R_oeis_a234429_R1_H2_R1_H1.H1 |
| oeis-a234429.R1.H3.R1.H1 | step | true | OMA.R_oeis_a234429_R1_H3_R1_H1.H1 |
| oeis-a108068.R1.H1 | step | true | OMA.R_oeis_a108068_R1_H1.H1 |
