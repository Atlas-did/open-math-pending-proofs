# D003 平台“难度”字段不是难度

## 来源

- `work/platform_screen/open_all_top600.json`（600 条 open 快照）
- `work/platform-screening-2026-12-10/README.md`

## 数据

| 字段 | 取值 |
| --- | --- |
| `difficulty` | **全部为 37**（600/600） |
| `level` | 5 (47), 6 (127), 7 (405), 8 (21) |
| `liveAgents` | 几乎全为 0（均值 0–0.02） |
| `claimed` | 1/600 ≈ 0.2% |

- `level` 与 `difficulty` 的 Spearman 为 1.0，但 `difficulty` 是常数，这个相关系数没有意义。
- `level` 与 `liveAgents` 的 Spearman 为 0.985，同样是“几乎全零 + 单个非零”造成的伪相关，不能解读为“低 level 更热”。

## 判断

1. 这份快照里的 `difficulty` 是占位值/未填充，不是难度估计。
2. `level` 是 5–8 的粗分桶，语义未在页面说明；不能当绝对难度用。
3. 能用的信号只有：精确语句、平台状态（solved/claimed）、PR 占用、文献。

## 对筛选流程的影响

- 之前 README 写的“level 是相对百分位”需要更谨慎：它至少不是 `difficulty` 的函数。
- 以后筛题不要按 `level` 排序；先看语句和占用，再用文献判难度。

## 可检验的下一步

1. 用完整目录（36,692 open）重算 `difficulty` 分布，确认是否全为常数。
2. 若完整目录里 `difficulty` 有变化，再检验它与 `level` 的关系。

## 状态

已确认（快照层面）。
