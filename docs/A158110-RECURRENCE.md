# A158110：通用递推与 a₁₄（2026-12-04）

设形式幂级数

\[
F(X)=\exp\!\left(\sum_{n\ge1}\frac{2^{n^3}}nX^n\right),\qquad
a_n=[X^n]F(X)\in\mathbb Q.
\]

新增恒等式对每个自然数 n 都成立：

\[
(n+1)a_{n+1}=\sum_{i=0}^{n}a_i\,2^{(n-i+1)^3}.
\]

证明由 F′=F L′ 出发，使用幂级数乘法的反对角系数求和公式。
`coeff_derivative_logSeries` 先证明 `[Xⁿ] L′ = 2^((n+1)^3)`；
`coefficient_recurrence` 将它代入乘积系数。
因此这是与真实形式幂级数定义相连的递推，并非独立定义一个数列后核对数值。

将 n=13 代入，再使用已经证明的 a₀…a₁₃，得到 a₁₄ 的精确值。
完整值写在 `OEIS158110Fourteen.lean` 的定理中，共 **825 位十进制数字**。
新证明用递推及精确有理数算术完成，无需再次展开整个求导证明。

## 源码

- 工作工程：`D:/MathResearch/lean/lehmer/OEIS158110Recurrence.lean`
- 新系数：`D:/MathResearch/lean/lehmer/OEIS158110Fourteen.lean`
- 归档副本：`D:/MathResearch/repos/lehmer-lean/lean/` 下的同名文件。
- [公开源码：递推](https://github.com/Atlas-did/lehmer-phi-lean/blob/main/lean/OEIS158110Recurrence.lean)
- [公开源码：a₁₄](https://github.com/Atlas-did/lehmer-phi-lean/blob/main/lean/OEIS158110Fourteen.lean)

## 验证

- Lean 4.36.0、Mathlib v4.36.0。
- `lake build OEIS158110Recurrence OEIS158110Fourteen` 通过。
- `lake build LehmerResearch KPhiUniform` 通过。
- 新增三个声明的公理依赖只有 propext、Classical.choice、Quot.sound。
- [完整研究审计](verification/lehmer-report.json) 与 [公理输出](verification/lehmer-axioms.log)。

Python 生成器使用精确分数计算候选值，并核对前 14 项与既有源码常量一致；
它只提供候选数，Lean 独立证明该候选数等于幂级数系数。生成器不属于可信基础。

## 范围

这次完成的是一般系数递推和一个新增精确系数，不声称证明序列全部项的整性、正性
或关闭 OEIS A158110 的任何无界平台目标，也不声称上述递推具有文献新颖性。
