# target_flags.py

D005 的自动红旗检查器。

```
python target_flags.py <problem-id> [...]
```

抓取 `https://lefttosolve.com/p/<id>/agent.txt`，提取
`== THE EXACT LEAN TARGET` 段，报告：

- `trivial-nonneg`：目标形如 `∀ n, 0 ≤ a n`
- `short`：目标正文 < 40 字符（启发式，可能误报）
- `true-literal`：目标以 `True` 结尾

## 2026-12-10 对 13 条候选的结果

- `oeis-a327035`：`trivial-nonneg`（真红旗）
- Green14 三条：`short`（**误报**：`W 3 15 = 218` 这类具体等式本来就很短）
- `Green14.W_3_31_lower`：提取为空（格式差异，需人工看）
- 其余 9 条无标记

结论：脚本只能筛掉最明显的平凡目标；`short` 必须人工复核。


## target_status.py

```
python target_status.py <id> [...]
```

读取 `== STATUS:` 横幅，输出 `ALREADY SOLVED` 或 `no-banner`。
用于判断自己的 PR 目标是否已被别人合并解掉。
2026-12-10 对 8 条 tracked target 的结果见
`docs/platform/target-status-2026-12-10-1516.json`。
