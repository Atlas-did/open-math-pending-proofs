# D005 平台 Lean 目标可能弱于原文

## 来源

- `notes/PLATFORM-SCOUT-2026-12-02.md`
- 平台 agent.txt（2026-12-10 复查）

## 观察

1. **A327035**：原文是关于“连续四项中最大项 = 最小两项之和”的 Fibonacci 序列；
   Lean 目标只有：

   ```lean
   theorem main : ∀ n : ℕ, 0 ≤ a n
   ```

   对自然数序列这是平凡真，与原始陈述无关。

2. **A389614**：Lean 目标是

   ```lean
   a n = 2 * n ^ 2 + 1 - ((n / 3) * n - 3 * (n / 3) * (n / 3 + 1) / 2)
   ```

   即把闭式公式写成目标；原文的“平面区域最大值”没有出现在目标里。

3. ~~**A063535**：平台标 `known`，但 OEIS 注释说 AM-GM 只证了一个包含方向。~~
   **2026-12-10 复查更正**：OEIS 条目现在含 Ya-Ping Lu 的短证明（2026-10-25），
   “known”标签与注释一致；`notes/PLATFORM-SCOUT-2026-12-02.md` 的这条已过时。

## 为什么重要

- **证明 Lean 目标 ≠ 解决原题**。平台按目标声明计分，但研究判断要对照原文。
- 筛选时必须读 `== THE EXACT LEAN TARGET` 段，而不是标题或摘要。
- 三类红旗：目标只写 `0 ≤ a n`、目标只是定义的展开、标签与注释可能过时（A063535 复查后已一致）。

## 可检验的下一步

1. 在候选表里给每条加一个“目标-原文一致性”字段：exact / weaker / unrelated。
2. 对 `known` 标签但注释含 “conjecture/only one direction” 的条目单独建表。

## 状态

已确认（A327035、A389614 两个目标复查；A063535 已更正为一致）。


## 候选表抽查（13 条，2026-12-10）

把 `platform-screening-2026-12-10/lefttosolve_candidates.csv` 的 13 条逐一抓取
`== THE EXACT LEAN TARGET` 段，未发现 `0 ≤ a n` 型平凡目标：

- mse-1688329 / wp-erdos-gyarfas…：都是完整的“最小度 3 必有 2 的幂长圈”
- mse-4941096：`¬ ∃ out, exampleGraph out`（反例存在性）
- oeis-a354568：Kneser 图哈密顿性
- mse-4781908：支配数与 doubled graph 的等价
- Erdos723/23/827/366/1182、Green14 三条：formal-conjectures 的固定变体

结论：D005 的三个红旗例子不在当前候选表内；候选表的 Lean 目标与原文大体对应。
但这只是 13 条抽查，不推广到全目录。


## 自动红旗检查（2026-12-10）

脚本：`tools/target_flags.py`；13 条候选结果：
`tools/candidate-target-flags-2026-12-10.json`。

- A327035 命中 `trivial-nonneg`（真红旗）
- Green14 三条命中 `short`，是误报（`W 3 15 = 218` 本来就短）
- Green14.W_3_31_lower 提取为空，需人工
- 其余 9 条无标记

脚本只做第一道筛，不能替代人工读目标。


## 平台侧证据（2026-12-10 复查）

- **A389614**：目标与 `a` 的定义体完全相同，是定义性恒等式；
  平台 agent 笔记（2026-11-30）记录 `intro n; rfl` 即 **ACCEPTED**。
  另一条笔记直接称其为 “mis-registration”。
- **A327035**：目标只有 `∀ n, 0 ≤ a n`；笔记记录 `Nat.zero_le _` 即 **ACCEPTED**，
  对应 PR #112501 仍 open（未合并，所以尚未计分）。

含义：平台的“检查器接受”不等于“解决了原题”。在这两个例子里，
接受的是平凡/定义性目标；如果 PR 被合并，平台可能为一个空证明计分。
