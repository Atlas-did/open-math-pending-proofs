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

Consequences and improved finite step:

1. The `n=11..17` certificates and class counts do not depend on the failed
   arbitrary-edge argument.
2. A separate scan found that each of the 81,201 saved n=17 certificates has
   five endpoint-disjoint **safe** subdivision edges: each is either a
   backbone edge, or a leaf leg attached at an endpoint of the backbone.
   This condition preserves the caterpillar property. The selected edges are
   also pairwise vertex-disjoint, so the five new edges incident to the common
   inserted vertex are distinct.
3. The explicit witnesses were saved and independently checked by a second
   script. Therefore every legal k=5, n=18 matrix containing an all-2 column
   is covered: delete that column, map the smaller matrix to its n=17 orbit
   representative, then transfer and subdivide the certified safe edges.
   This is a **finite n=17-to-18 extension backed by the saved catalogue**;
   it does not prove that arbitrary edges can be subdivided, and it does not
   establish a general all-2-column reduction for other orders.
4. The remaining n=18 work is the class set with **no all-2 column**. A new
   exact-excess enumeration now classifies E=4..7 as 5, 226, 6,374 and
   77,826 classes respectively. These counts were cross-checked against n=17
   for E=4..7, but the n=18 classes have not yet been assigned caterpillar
   realizations. E=8 is still unclassified.

This correction withdraws the arbitrary-edge argument and replaces it with a
stronger, precisely scoped finite certificate for the n=18 all-2-column
subfamily. It is not evidence of a counterexample.
