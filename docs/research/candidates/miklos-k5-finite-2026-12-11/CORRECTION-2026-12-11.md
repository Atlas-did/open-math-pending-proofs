# Correction: the all-2 column is not an unconditional reduction

The finite certificates for `k=5`, `n=11..17` remain valid. A proposed
additional reduction needs to be withdrawn:

> If a degree matrix has a column consisting entirely of `2`s, delete that
> column; a realization of the smaller matrix can be lifted by subdividing an
> arbitrary edge in each caterpillar.

The phrase **arbitrary edge** is false in an edge-disjoint packing. After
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

The correct sufficient condition for this particular lifting operation is a
set of one selected edge from each row whose endpoint sets are pairwise
disjoint: a rainbow matching across the `k` caterpillars. Existence of such a
matching is an additional theorem, closely related to the paper's Lemma 4.5;
it does not follow from the no-common-leaves condition alone. The reverse
suppression operation has its own problem: suppressing `a-v-b` can create a
shortcut `ab` already used by another tree.

Consequences:

1. The `n=11..17` certificates and class counts do not depend on this claim.
2. The `n=18` count restricted to classes with no all-2 column was stopped;
   it must not be used as a complete base-order count.
3. To close `k=5` via Theorem 5.2, either enumerate and certify **all** legal
   `n=18` classes, or first prove a valid lifting/normalization lemma with the
   required rainbow-matching or shortcut-avoidance hypotheses.

This correction is a scope and proof correction; it is not evidence of a
counterexample to the Miklós conjecture.
