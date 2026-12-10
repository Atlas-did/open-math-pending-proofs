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

## 文献初查

- Lehmer 1932：ω≥7
- Burcsi–Czirbusz–Farkas 2011：计算界 ω≥15
- 2026 年有预印本声称十六素因子界（Bhattacharjee）
- **未检索到**“模 5 排除族”与上述计数同余的明确表述

## 判断

- ω≥8 大概率已被覆盖，不作为新结果
- 模 5 排除族与计数同余可能是小的独立观察，但需要更系统的文献核查

## 可检验的下一步

1. 在 arXiv/zbMATH 检索 “Lehmer” + “mod 5” + “totient” 与计数同余
2. 若无人做过：整理成一页短注，附 Lean 引理
3. 若已有：标记“已否”，保留 Lean 作为练习

## 状态

待查。
