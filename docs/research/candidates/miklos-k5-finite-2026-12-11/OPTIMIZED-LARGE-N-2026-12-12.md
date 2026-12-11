# Optimized large-n threshold for caterpillar realizations (2026-12-12)

Status: candidate theorem. The concentration and capping lemmas are proved
below; the final Hamilton-path extension is quoted from the paper's Palmer
argument and is not independently formalized. This note does not claim a
complete new proof of Theorem 5.5.

## Setting

Fix k >= 5. Let D be a k x n tree degree matrix without common leaves.
Phase II of the paper constructs one backbone on a vertex set B of size m,
where m > 3n/4 (Lemma 5.1, rank 4). Let G be the graph of already-used
edges on B, and F its complement on B.

## Lemma 1 (parametric concentration)

Assume H+1 vertices have degree at least n/6 in G. Since every vertex has
degree at least 2k-1 in the full matrix, the total degree is at least

    (H+1)n/6 + (n-H-1)(2k-1).

It equals k(2n-2). Hence

    n(H-5)/6 <= (H+1)(2k-1) - 2k,

so for n > 6[(H+1)(2k-1)-2k]/(H-5) there are at most H such vertices.

## Lemma 2 (capping count)

Let H be as in Lemma 1. Excluding the special vertex v, at most H-1 other
vertices have degree at least n/6. Each contributes itself and at most two
capping neighbours, so there are at most 3(H-1) forbidden points.

A vertex w with n/6 <= deg_G(w) < 2n/3 has

    deg_F(w) >= m-1-deg_G(w) > 3n/4-1-2n/3 = n/12-1.

At n = 36H this is at least 3H+1, so after removing 3(H-1) forbidden
points at least 4 candidates remain; in particular at least 3. Among three
candidates at most two are backbone endpoints, so two can be chosen with at
most one endpoint.

## Lemma 3 (Palmer extension, quoted)

Under the capping conditions of Lemma 2, the paper's Palmer-type rotation
argument produces a Hamilton path in F between the two prescribed backbone
endpoints. This step is taken from the paper; it is the remaining gap in an
independent proof.

## Proposition (v is not in a Phase II backbone)

Phase I constructs the legs of all colours outside the three shortest
backbones. In those colours v is a leaf, hence not a backbone vertex. The
three shortest backbones are constructed in Phase I. Therefore Phase II
operates on a set B with v not in B. (This reading of Phase I should be
checked against the exact construction.)

## Theorem candidate

For k >= 5, if

    n >= N(k) := min_{H >= 6} max( floor(6[(H+1)(2k-1)-2k]/(H-5))+1, 36H ),

then every legal k x n tree degree matrix without common leaves has a
caterpillar realization, subject to Lemma 3 and the proposition above.

For k=5 the optimum is H=7 and N(5)=252, replacing the paper's 396.

## Audit

The integer table and the two inequalities are checked by
`verify_threshold.py`; the receipt is `optimized-threshold-receipt.json`.
The arithmetic and finite-set capping lemmas are also formalized in
`lean/OptimizedThreshold.lean` (Lean 4.36, standard axioms only, no
sorryAx). This is still not a formal proof of the graph lemmas or the
Palmer extension.
