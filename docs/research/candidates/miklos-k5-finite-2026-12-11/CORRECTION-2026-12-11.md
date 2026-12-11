# Correction: the proposed all-2-column proof is incomplete

The finite certificates for `k=5`, `n=11..17` remain valid. A proposed
proof of an additional reduction is invalid as written:

> If a degree matrix has a column consisting entirely of `2`s, delete that
> column; a realization of the smaller matrix can be lifted by subdividing an
> arbitrary edge in each caterpillar.

The phrase **arbitrary edge** is unsafe in an edge-disjoint packing. After
subdivision, all new edges are incident with the new vertex `v`; two chosen
old edges that share an endpoint produce the same new edge `v--a`.

For a concrete two-row illustration on vertices `a,b,c,d`, take the two
edge-disjoint paths

```text
T1: b-a-c-d       edges ab, ac, cd
T2: c-b-d-a       edges bc, bd, ad
```

The leaf columns are disjoint: `T1` has leaves `b,d`, while `T2` has leaves
`c,a`. If `ab` in `T1` and `bc` in `T2` are subdivided by the same new
vertex `v`, both new trees use the edge `b-v`. The old packing was
edge-disjoint, but the lifted packing is not.

This example shows that the *arbitrary-edge subdivision proof* fails; it does
not show that some other way to lift every all-2-column matrix is impossible.
A sufficient condition for this particular lifting operation is a set of one
selected edge from each row whose endpoint sets are pairwise disjoint: a
rainbow matching across the `k` caterpillars. Its existence is an additional
lemma and does not follow from the no-common-leaves condition by the argument
given. The reverse suppression also needs proof: suppressing `a-v-b` can
create a shortcut `ab` already used by another tree.

The n=17 filter statistics quoted in the research note were independently
recomputed from the complete class file. By total excess `E`, the counts
`(all classes, classes with no all-2 column)` are `E=0..3: (104,0)`,
`E=4: (620,23)`, `E=5: (4,012,794)`, `E=6: (21,169,11,741)`, and
`E=7: (55,296,55,296)`. These are accurate descriptive counts; they do not
justify omitting the other classes from an n=18 proof.

Consequences:

1. The `n=11..17` certificates and class counts do not depend on this claim.
2. The `n=18` count restricted to classes with no all-2 column was stopped;
   it must not be used as a complete base-order count. Its partial figures
   are not independently audited.
3. To close `k=5` via Theorem 5.2, either enumerate and certify **all** legal
   `n=18` classes, or first prove a valid lifting/normalization lemma with the
   required rainbow-matching or shortcut-avoidance hypotheses.

This correction withdraws one argument, not the conjecture or every possible
all-2-column reduction. It is not evidence of a counterexample.
