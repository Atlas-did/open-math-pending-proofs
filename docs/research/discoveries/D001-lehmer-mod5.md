# D001 Lehmer：ω≥8 与模 5 排除族

## 来源

- `notes/LEHMER-SUMMARY.md`
- `notes/LEHMER-LOCAL-CONGRUENCES.md`
- Lean：`lehmer/LehmerEight.lean`、`LehmerResidueCounts.lean`

## 原始观察

1. 若 kφ(n)=n−1 且 n 合数，则 ω(n)≥8（Lehmer 1932 是 ω≥7）
2. 对任意素因子 p，kR_p ≡ 1 (mod p)，其中 R_p 是其余 (q−1) 的乘积
3. 商二分支且 5∣n 时，存在 q≠5 的素因子，q≡3 或 4 (mod 5)；因此“含 5 且其余全 ≡2 (mod 5)”整族被排除
4. 计数形式：a+3b≡3 (mod 4)，且 a+b 为奇数（a、b 为其余素因子中 ≡3、≡4 的个数）

## 文献核对与范围

- Lehmer 1932：ω≥7。
- Cohen–Hagis 1980：对合数解 `φ(n) ∣ n−1` 证明 `ω(n)≥14`，使用计算方法。此条件等价于存在正整数商 k 使 `kφ(n)=n−1`，因此已经覆盖本笔记形式化的 `ω≥8` 下界。此处依据 Burcsi–Czirbusz–Farkas 2011 的前人成果综述及其第 2 节所列 Cohen–Hagis 文献；原始条目为 *On the number of prime factors of n for which φ(n) | n−1* (1980)。
- Renze 2004 被该综述列为当时 `ω≥15` 的最好计算结果；Burcsi–Czirbusz–Farkas 2011 自身主要加强 `3∣n` 分支的计算界。旧稿把“2011 计算界 ω≥15”归给 BCF，归属不准确，现更正。
- 模 5 排除族和计数同余的逐篇优先权检查没有完成；不能把“初查未找到”写成新颖性结论。

## 判断

- **ω≥8：不作为新数学下界。** Cohen–Hagis 的更强下界已覆盖它；我们完成的是一条 Lean 形式化证明路线。
- **模 5 条件：保留为可复用引理。** 它从 `kRₚ ≡ 1 (mod p)` 推出含 5 的商二解所需的因子余数限制及计数同余。Lean 证明通过，但新颖性未核定，不声称独立发现。

## 可检验的下一步

1. 如要把模 5 条件升级为研究主张，先查 Cohen–Hagis 原文及后续文献中的等价剩余类表述。
2. 查重完成前，作为现有 Lehmer 研究的内部筛选工具和 Lean 练习保留，不称新结果。

## 状态

拆分状态：ω≥8 新颖性已否；模 5 形式化成立、优先权未核定。
