# Two-pentagon C8 lemma and the 60-vertex count (2026-12-10)

This directory records the Lean verification of two bounded lemmas used in the
Erdős–Gyárfás hand argument that a C8-free fullerene has at least 60 vertices.

## What is proved

`PentagonC8.lean`:

> Two 5-cycles sharing exactly one edge, whose complementary 4-edge paths are
> internally vertex-disjoint, contain a simple 8-cycle.

The statement is purely graph-theoretic. The two 4-edge paths `p` and `q` from
`u` to `v` are the pentagon boundaries with the shared edge removed;
`p.append q.reverse` is the outer boundary. Mathlib's
`Walk.IsPath.isCycle_append` supplies the cycle proof, and the length is `4+4=8`.
The contrapositive `no_C8_forbids_two_pentagons_sharing_edge` is the form used
by the fullerene argument.

`FullereneLowerBound.lean`:

> Euler plus the cubic degree sum and face sizes give exactly twelve pentagons:
> from `3V = 2E`, `V + F = E + 2`, and `5F5 + 6F6 = 2E`, conclude `F5 = 12`.
>
> Twelve pairwise disjoint 5-element sets cannot fit in fewer than 60 vertices.

The first is the arithmetic part of the Euler count; the second is the counting
step after the two-pentagon lemma shows a C8-free fullerene has no two pentagons
sharing an edge.

## What is not formalized

Planar embeddings, face boundaries, Euler's formula itself, and the
face-intersection fact ("two facial pentagons sharing an edge have no other
common vertex") remain explicit hypotheses or prose. The audit does not claim a
full formal proof of the fullerene lower bound.

## Verification

```bash
cd D:/MathResearch/lean/lehmer
lake env lean PentagonC8.lean
lake env lean FullereneLowerBound.lean
```

| file | SHA256 | exit | time | axioms |
| --- | --- | ---: | ---: | --- |
| `PentagonC8.lean` | `19908a9af2a37659ffc0efdaacee01814b3d2367dc4eed94d0135c2a9fa95213` | 0 | 34 s | `propext`, `Classical.choice`, `Quot.sound` |
| `FullereneLowerBound.lean` | `a70ef8eb9cb54e713e2262617604b7a070896de6ec3db91064fae49bf3dd4bb4` | 0 | 34 s | `propext`, `Classical.choice`, `Quot.sound` |

Source copies are in
[`../../research/erdos-gyarfas-audit/lean/`](../../research/erdos-gyarfas-audit/lean/).
Machine-readable summary: [`report.json`](report.json).

These are formalized known/folklore steps, not new mathematical results and not
a platform submission.

## Independent replay before publication

All six named declarations, including the explicit-shared-edge primed version,
were independently axiom-audited on 2026-12-09 16:19–16:21 UTC
(2026-12-10 00:19–00:21 Shanghai). The appended-audit files keep the exact
original sources as byte prefixes and add only `#print axioms` commands.
Both compiled successfully: 79.335 s and 32.847 s. All printed dependencies
are among the standard three axioms; the Euler arithmetic declaration uses
only `propext` and `Quot.sound`.

The initially supplied report had a UTC date rounded forward to midnight.
That value is retained as supplied metadata, not treated as the actual audit
time; the independent record contains measured start/finish timestamps.
See [independent/report.json](independent/report.json).

The unprimed path lemma does not require the common edge to exist; the primed
version records `G.Adj u v`. For a simple closed cycle, it is the support with
the repeated endpoint removed that is nodup, not the full closed-walk support.
The lower-bound file supplies separate arithmetic and disjoint-set lemmas;
there is not yet a theorem connecting an actual plane embedding's faces to
all of those hypotheses.
