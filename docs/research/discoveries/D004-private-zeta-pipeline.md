# D004 私密 Goldbach：已验证的 ζ 零点区间管线

## 来源

- `private/goldbach/c604707a57db7f10932a41b7/`
- `HIGH-ROOT-RESULT.md`、`KERNEL-OPTIMIZATION.md`、`RESEARCH.md`
- `HighRootStandalone.lean`、`WholeSumRootCertified.lean`

## 原始观察

1. Lean 4.36 已验证：存在实数 t，满足
   `600269.6759 < t < 600269.6809` 且 `ζ(1/2+it)=0`。
   无 RH 假设，公理只有 `propext / Classical.choice / Quot.sound`。
2. 另有 12 个两两不相交的候选区间通过 Lean 核验（抽样，不是全表）。
3. 单区间冷启动成本约 43–240 秒；整段主和直接归约会超内核内存。
4. 这是**已知零点**的区间认证，不声称发现新零点。

## 为什么可能有意思

- 不是“又证了一个零点”，而是**一条可复用的、无 RH 的零点区间证书流水线**：
  有理区间 + 定点整数 + Riemann–Siegel 余项 + Hardy Z 介值。
- 真正卡住规模化的不是正确性，而是**批处理吞吐**：单区间几十秒，
  百万区间不可行。
- 若能把这套求值器压缩 10–100 倍，就能做零-free 区间的批量核验。

## 可检验的下一步

1. 读 `KERNEL-OPTIMIZATION.md` 的优化表，确认哪一步是主要成本（导入/主和/修正域）。
2. 选一个小区间段（如 10 个连续区间）测批处理摊销成本。
3. 若摊销后 < 5 秒/区间，再评估对零-free 区域核验的价值。

## 状态

待查（方法可复用；零点本身不新）。
