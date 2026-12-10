# D007 已发表引理的反例：arXiv:2106.11781 Lemma 2.1

## 来源

- `notes/LEHMER-RESEARCH-NEXT.md`
- `lean/lehmer/LehmerLiteratureAudit.lean`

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

## Lean 证据

`LehmerLiteratureAudit.lean` 用 Mathlib 的 `addOrderOf` 证明：

- `group_card`：|G| = 20
- `group_not_cyclic`：G 非循环
- `sum_orders`：ψ = 147
- `lemma_2_1_counterexample`：ψ″ ≤ φ(5)/(2·5) 的反例形式

编译：exit 0，0 errors；公理审计仅 `propext, Classical.choice, Quot.sound`。

## 边界

这推翻的是**所述引理**，不能据此断言论文的主结论 k≥3 为假。
论文中还有其它未完整审计的等式，不作评价。

## 为什么值得记录

- 一条被埋没的“文献纠错”，带机器可检查的反例。
- 可以整理成一页评论/短注，或给作者发邮件；但需要先精确核对引理原文。
- 这是 C 线目前最像“可独立成文”的条目。

## 状态

待查（引理原文已读；是否投稿/联系作者未定）。
