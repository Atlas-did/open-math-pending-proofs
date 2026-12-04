# Lean 工程说明

三个 Lean 工程，工具链不同，不要混用。

## 1. lean\lehmer — 主项目（Lean 4.36 + Mathlib）

- 工具链：`leanprover/lean4:v4.36.0`（见 `lean-toolchain`），Mathlib v4.36.0（`lakefile.toml` + `lake-manifest.json`）。
- 内容：`k * phi(n) = n - 1` 的小素因子数排除与潜在反例约束；完整猜想仍开放。
- 根目录共 70 个 .lean（含审计与探针，不含 results/ 导出副本）。关键文件：
  - `Lehmer2..5.lean`：2/3/4/5 个不同素因子的排除
  - `LehmerSmallOmega.lean`：ω≤5 汇总（正整数解至少 6 个不同素因子）
  - `OmegaSeven.lean` / `OmegaEight.lean`：ω≥7、ω≥8 的进一步排除
  - `LehmerResidueCounts.lean`：模 5 剩余类的素因子计数满足 a+3b≡3 (mod 4)，且 a+b 为奇数
  - `LehmerLocalCongruences.lean`：任意素因子处的逆元关系，以及商二含 5 时的统一同余排除族
  - `A037225Constraints.lean`：A037225 反例约束（含 2-adic）
  - `A037225OmegaEight.lean`：将 H2/H4 约束加强到 ω≥8，并得到 `512 ∣ n−1`
  - `OEIS158110.lean`：系数 a₀…a₁₄（a₁₄ 为 825 位整数），`OEIS158110Audit.lean` 打印 a₁₂、a₁₃ 的公理依赖
  - `Mcriterion.lean`：Mersenne 除数 / Wieferich 判据
  - `KPhi*.lean`、`LehmerExtension*.lean`、`LehmerLiteratureAudit.lean` 等支撑材料
- 编译：

```
cd D:\MathResearch\lean\lehmer
lake env lean OmegaEight.lean
```

- 已知注意点：`set_option ... in` 若紧跟 `open ...` 可能影响 `mk`/`subst`，该工程里用独立 `set_option` 行。

## 2. lean\platform-check\formal-conjectures-9097e2f... — 平台检查环境（Lean 4.33.1）

- 锁定提交：`9097e2f90e66d2f6244209cb1c07f7120d17ec53`，工具链 `v4.33.1`。
- 目录内容：
  - `OMAStatements/`：52 个 `S_*.lean`，由平台 statements 复制而来
  - `OMAReductions/`：61 个 `R_*.lean`，由平台 reductions 复制而来
  - `OMASubmission_*.lean` / `AX_OMASubmission_*.lean`：95 个提交/审计文件
- 用法：把待验证证明放进根目录，`lake env lean <file>`；审计文件在末尾加 `#print axioms OMA.solution`。

```
cd D:\MathResearch\lean\platform-check\formal-conjectures-9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean OMASubmission_a108068.lean
```

- 平台证明的 lint 在 `repos\platform-repo\open-math-agents-main` 里做（需要 `data/catalog.json`）。

## 3. lean\formal-conjectures\formal-conjectures-main — 平台定义库

- 工具链 v4.33.1，是平台 statement 的上游来源；`lake build FormalConjectures...` 可整体构建。
- 与 platform-check 的区别：这里保持上游原样；platform-check 是加了 OMAStatements/OMAReductions 的检查副本。

## 验证口径

- 平台：`lake env lean` 编译 + `tools/lint.py` + `#print axioms` 三项齐全才算 verified。
- 本轮 Lehmer：[verification/lehmer-report.json](verification/lehmer-report.json)，记录 14 条关键声明与 70 个源码副本的哈希。
- 本轮平台：[verification/latest.json](verification/latest.json)，每条记录绑定当前证明 SHA256。

`OEIS158110Recurrence.lean`：通用系数递推；`OEIS158110Fourteen.lean`：a₁₄ 的 825 位精确值。

2026-12-04 更新：[平台提交状态](PLATFORM-SUBMISSIONS.md)，[A158110 递推与 a₁₄](A158110-RECURRENCE.md)。
