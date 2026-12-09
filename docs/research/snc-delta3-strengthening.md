# SNC at delta=3: a minimum-outdegree Seymour vertex

Status: Lean-verified; positioning note (2026-12-09).

## Statement

Let D be a finite oriented graph (no 2-cycles) with minimum outdegree 3.

> There exists a vertex v with d^+(v) = 3 and d^{++}(v) >= 3.

Here d^{++}(v) is the number of vertices at directed distance exactly 2 from v.

Equivalently: some minimum-outdegree vertex is a Seymour vertex.

## Why it is not just a formalization

- Seymour's Second Neighborhood Conjecture (SNC) is open in general.

- Kaneko-Locke (2001): SNC holds for oriented graphs with a vertex of outdegree <= 6.

- arXiv:2606.30588 (2026): proves Conjecture 1.4 for minimum outdegree <= 7:
  there is a minimum-outdegree vertex s and a Seymour vertex v* with
  dist(s, v*) <= floor(delta/3).

- For delta = 3 that bound is 1. Kaneko-Locke likewise give a Seymour vertex
  within distance floor(delta/3) of every minimum-outdegree vertex.

- The theorem above gives distance 0: the minimum-outdegree vertex itself is Seymour.

- The tight examples in arXiv:2606.30588 occur at delta = 3r+2 (5, 8, 11, ...),
  so delta = 3 is not covered by the tightness construction.

- General statement is false at delta = 5: Sadhukhan-Sen Theorem 1.2 (q = r = 1) gives a 21-vertex oriented graph whose unique minimum-outdegree vertex has outdegree 5 and second outdegree 4. Hence the property holds at delta <= 3, fails at delta = 5, and delta = 4 is the remaining open case.

- Caveat: Kaneko-Locke's proof might implicitly give distance 0 at delta = 3;
  their paper does not state it. Literature check is still recommended.

## Proof outline (as formalized)

1. Fix s with d^+(s) = 3 and put A = N^+(s) (|A| = 3), B = the second
   out-neighborhood of s (distance exactly 2).
2. If |B| >= 3 then s itself is Seymour, done.
3. For |B| <= 2, count arcs out of A: the bridge lemma gives d^+(a) <= 3
   for every a in A, and the arc sum over A is at least 9; hence every
   a in A has outdegree exactly 3 and all three arcs go to B.
4. A finite check over the remaining orientations (36 cases, B of size 2)
   produces some a in A with d^{++}(a) >= 3.

## Lean verification

- File: `D:/MathResearch/lean/lehmer/DeltaThree.lean`
- 17 theorems, including `delta_three_seymour`
- `lake env lean DeltaThree.lean`: status 0, 0 errors, 0 `sorry`
- Axioms of the main theorem: `propext`, `Classical.choice`, `Quot.sound`

## Files

- Lean: `lean/lehmer/DeltaThree.lean`
- Related: `DeltaOne.lean`, `DeltaTwo.lean`, `DeltaFour.lean` (partial)
