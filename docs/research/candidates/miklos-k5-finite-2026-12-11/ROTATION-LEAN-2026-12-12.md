# Rotation counting in Lean (2026-12-12)

Formalized the counting core of the single-backbone rotation step.

## Theorem

For a permutation sigma of a finite type X and subsets A,B,

    |A| + |B| - |X| <= #{x in A | sigma x in B}.

Proof: the complement of the counted set in A maps into the complement of
B, so at most |X|-|B| elements are missed.

## Corollary

If |A|,|B| >= 7n/12 and |X| <= n, then the number of transitions is at
least n/6. This is the counting input to the Palmer rotation.

## Verification

Lean 4.36, exit 0, no sorryAx, axioms propext, Classical.choice,
Quot.sound. Receipt: lean/RotationCounting-verification.json.

## Scope

This formalizes the pigeonhole counting, not the 2-opt swap or the
cycle-order lemma. The full single-backbone lemma remains paper-level.
