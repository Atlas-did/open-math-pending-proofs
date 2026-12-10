# D003 Left to Solve：目录 level 不能直接读成证明工作量

## 来源与可复查快照

- 抓取文件：`D:/MathResearch/work/platform_screen/open_all_top600.json`
- 固定摘要：[`D003-platform-level.json`](D003-platform-level.json)
- 抓取脚本：`D:/MathResearch/work/platform_screen/fetch.py`
- 参数：`kind=open, field=all, sort=easiest, solved=hide, cap=600`
- 快照元数据：平台报告 `total=15691`，本地只取前 600 条。SHA256：`64936bdbcb4001c87989498f0ffc8ce3047661d16d16506373384a106203d53d`。

## 实际观察

在这 600 条 open 快照里：

- `difficulty` 全部是 37（600/600）；
- `level` 分布为 5:47 条、6:127 条、7:405 条、8:21 条；
- 抓取端请求的是 `sort=easiest`。

这说明此接口/快照的 `difficulty` 字段在该样本里没有区分度；`level` 至少会随排序样本变化，但不能从这个 JSON 推出 Lean 证明所需的数学工作量。

## 解释边界

这是一条有时间戳的筛选经验，不是对平台内部评分算法的证明，也不表示 `level` 在所有类别、所有日期都按同一分位数定义。open 总数有 15,691 项，本次只读前 600 项；不能由该样本推断整个目录或 known 目录的字段分布。

实际筛题时把 `level` 当作导航/排序元数据，仍须单独核对：精确 Lean statement、root `kind`、文献状态、未合并 PR、agent/pending 和可行证明路径。低 level 不等于容易，高 level 也不等于难以形式化。

## 可复用结论

对“难度/工作量”的判断必须有题目层证据。至少抽查同一队列不同 level 的具体 statement 与证明结构，并记录样本、时间和来源；不要把单个数字当作难度标尺。此观察用于筛选流程，不是数学发现或平台定理。
