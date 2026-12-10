# D007 已发表引理的反例：arXiv:2106.11781 Lemma 2.1

## 来源

- 原始 TeX：`D:/MathResearch/notes/references/lehmer-group-2106.11781.tex`，SHA256 `05a6aa393522c393ac443ba44ddd8269ed3f1008b83bea5880a114e3ccf207d1`。
- 本地 arXiv 页面固定到 `2106.11781v1`，submission history 仅列 v1（2021-06-21）；对应 HTML 快照在 `notes/references/lehmer-group-2106.11781.html`。
- Lemma 原文位于 TeX 第 203–215 行；`ψ`、`ψ''` 定义位于第 138–146 行。
- Lean：`docs/research/discoveries/lean/LehmerLiteratureAudit.lean`。

## 原始观察

Manuel Norman, *A group-theoretical approach to Lehmer's totient problem*,
arXiv:2106.11781v1，Lemma 2.1 声称：

若 G 是阶 4n 的非循环幂零群，n 为奇数且无平方因子，则

    ψ″(G) > φ(n)/(2n)，

其中 ψ(G)=Σ ord(g)，ψ″(G)=ψ(G)/|G|²。

反例：n=5，G = C₂ × C₂ × C₅。

- ψ(G) = 147
- ψ″(G) = 147/400 = 0.3675
- φ(5)/(2·5) = 2/5 = 0.4

所以 ψ″(G) < φ(5)/(2·5)，引理不成立。

**原文中的具体错误**：证明第 213 行对二阶 Sylow 子群 `V` 写出
`ψ''(V) ≥ (2²·2)/16 = 1/2`。但 `V = C₂ × C₂` 的元素阶为 `1,2,2,2`，
因此 `ψ(V)=7`、`ψ''(V)=7/16 < 1/2`。Lean 证书新增了
`paper_V4_lower_bound_false`，直接形式化这一错误的中间界。

## Lean 证据

`LehmerLiteratureAudit.lean` 用 Mathlib 的 `addOrderOf` 证明：

- `group_card`：|G| = 20
- `group_not_cyclic`：G 非循环
- `group_nilpotent`：G 幂零
- `sum_orders`：ψ = 147
- `psiV4_sum_orders` / `psiV4_normalized`：V₄ 的 ψ=7、ψ''=7/16
- `paper_V4_lower_bound_false`：文中第 213 行的 1/2 下界不成立
- `lemma_2_1_counterexample`：ψ″ ≤ φ(5)/(2·5) 的反例形式

在固定 Lean 4.36.0 / Mathlib 工程中重新编译：exit 0，0 errors；两个审计主定理
只依赖 `propext, Classical.choice, Quot.sound`。本地项目文件与归档副本 SHA256 相同。

## 边界

这推翻的是**所述引理**，不能据此断言论文的主结论 k≥3 为假。
论文中还有其它未完整审计的等式，不作评价。

## 为什么值得记录

- 一条被埋没的“文献纠错”，带机器可检查的反例。
- 可另行决定是否整理评论或联系作者；本轮未发送任何消息。
- 这是 C 线目前最像“可独立成文”的条目。

## 状态

原文假设与反例已逐项核对，且该引理确实被反例否定；论文的主结论尚未因此被否定。
是否撰写公开评论或联系作者未决定；本轮没有发送任何消息。
