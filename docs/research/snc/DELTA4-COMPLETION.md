# δ=4 的 Lean 形式化完成（2026-12-09）

准确定位：已知定理的形式化。Bai–Li–Park 的
[arXiv:2607.18047v2](https://arxiv.org/html/2607.18047v2) Theorem 1.4 已经证明
δ⁺≤4 时存在最小出度的 strong Seymour 顶点。Theorem 1.5 对 δ⁺≤5 保证某个
strong Seymour 顶点，但不保证它有最小出度。这两个结论不矛盾。

本轮完成较弱的基数结论，未形式化完全匹配：

```lean
theorem delta_four_seymour (hOr : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (s : V) (hs : outdeg G s = 4) (hmin : ∀ v, 4 ≤ outdeg G v) :
    ∃ v, outdeg G v = 4 ∧ outdeg G v ≤ secondOutdeg G v
```

适用于任意有限顶点类型，第二邻域是精确距离二，排除自身和直接出邻点。

证明分为两支。若 s 的第二出度至少四，直接取 s。否则已有计数引理给出
|A|=4、|B|=3，A=N⁺(s)、B=N⁺⁺(s)，并且 e(A,B)≥10。

1. A 内每点至少有一条出弧。A 内总弧数至多六，因此存在内部出度恰为一的 a。
   最小出度四迫使 a 指向 B 全部三点，并有总出度四。
2. 令 U=N⁺(B)\(A∪B)。B 的总出度至少十二，内部至多三条弧，
   B→A 至多两条弧，所以 B→U 至少七条弧。于是 7≤3|U|，|U|≥3。
3. U 中全部顶点都是 a 的精确第二邻点。a 的唯一内部出邻点还给出一个 A 内
   第二邻点，与 U 不交。因此 d⁺⁺(a)≥1+|U|≥4=d⁺(a)。

完整证明直接使用集合和弧数计数，无需四点编码分类、重新标号为 Fin 4，
也不依赖 48,006 个配置的 Python 实验。

验证：Lean 4.36.0 编译 exit 0，94.96199 秒；残余分支与最终定理的公理只有
propext、Classical.choice、Quot.sound，无 sorryAx。现有 unused-section-variable
和 deprecated push_neg 警告保留。

源码 SHA256：`2c3df42003594e53f800650ecaf7006dc488a2020f1de8c4fc0dd22d462cc56e`。

- [逐字节源码](../../verification/snc-delta-four-2026-12-09/DeltaFour.lean)
- [编译与公理报告](../../verification/snc-delta-four-2026-12-09/report.json)
- [原始编译日志](../../verification/snc-delta-four-2026-12-09/lean.log)

δ=4 的本地形式化缺口已关闭；平台未新增验收或积分，也不声称新数学结果。
原论文的更强匹配结论不在本次交付范围。

## 独立复核补记（2026-12-09 晚）

- 热重跑 `lake env lean DeltaFour.lean`：exit 0，39 秒；公理仍是
  propext / Classical.choice / Quot.sound。日志：
  [verify-rerun.log](../../verification/snc-delta-four-2026-12-09/verify-rerun.log)。
- `SmallFour.lean` 的加强引理 `four_vertex_two_missing_rows_min` 单独重编译：
  exit 0，90 秒，标准三公理；源码 SHA256
  `a4b96cf467116effd34fb8191802ebeec6dae3c32b018a174a39fd715452f4d8`。
  `delta_four_seymour` 的最终证明不依赖此分类。日志：
  [smallfour-verify.log](../../verification/snc-delta-four-2026-12-09/smallfour-verify.log)。
- 机器可读报告已补充 `warm_rerun_seconds`、`supporting_smallfour` 和
  `source_copy_sha256` 字段：[report.json](../../verification/snc-delta-four-2026-12-09/report.json)。
- 逐字节源码副本与主工程
  `lean/lehmer/DeltaFour.lean` 的 SHA256 一致：
  `2c3df42003594e53f800650ecaf7006dc488a2020f1de8c4fc0dd22d462cc56e`。
