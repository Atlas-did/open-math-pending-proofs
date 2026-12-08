# Session summary — 2026-12-08

## 1. Platform submissions

- Eight verified step proofs are staged in `proofs/` (oeis-a087952/a256119/a276717/a283875/
  a303363/a306225/a338019/a349787, all `.R1.H2.R1.H1`, 124 points total).
- The platform's own `tools/verify_proofs.py` passes all eight against the live 2026-12-08 snapshot
  and pinned Lean project: lint, target guard, axiom audit (propext/Classical.choice/Quot.sound).
- PR #227101 (a276717) is open. Its branch was rebuilt on current main and force-pushed;
  `refs/pull/227101/merge` now exists.
- Blockers: GitHub has not refreshed the PR head (still f13cfd8 while the branch tip is 5e20fb10),
  the batch-check census at 11:45Z excluded the PR, and no newer batch run has started; PR creation
  still returns HTTP 500 (rate limit).

## 2. Lehmer project

- 31 Lean files recompiled; 20 `local-recheck-2026-12-08-*.log` files; index at
  `results/INDEX-2026-12-08.md`; README and RESEARCH-LOG updated.
- Full build `lake build LehmerResearch KPhiUniform` completed successfully (18,287 jobs, warnings
  only).

## 3. Teaching / study materials (Obsidian vault 数学前沿)

- Four-lesson arc from 数分+高代 level: invariant subspaces and the right shift; three dead ends and
  the limit idea; blocks and the three properties; Fibers/Splitting/Limit.
- Story version: 燃料棒/楼梯/三条指标, with four generated diagrams.
- 4×4 worksheet with numpy-checked numbers; 8-question FAQ; concept cards (不变子空间, 超不变子空间,
  加权移位, Domar 定理, 算子换位子, block 分解, 正交补与伴随).
- Mobile bundles: 数学前沿学习包-01-05讲.docx and ISP构造篇-故事版.docx.

## 4. Lean exercises (all status 0, zero errors)

- ISPExercise1: polynomials preserve invariant subspaces; orthogonality.
- ISPExercise2: range(rshift^k) = ker(rshift^(d-k)) = zeroPrefix k; rshift^d = 0.
- ISPExercise3: diagonal operator preserves single-coordinate support.
- AdjointOrthogonal: M invariant ⇒ Mᗮ invariant under T†; self-adjoint corollary.

## 5. Decisions for the user

1. Platform: keep waiting for GitHub, or pause this line and revisit tomorrow?
2. Teaching: start Lesson 2 now, or wait until the Lesson 1 exercises are done?
3. Next math target: continue ISP formalization, or pick a new problem?
