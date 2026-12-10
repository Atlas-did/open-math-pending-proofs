# D002 EG：4/8/16-free 平面三次图的 24→104 跳变

## 来源

- `work/eg-review-2026-12-09/`
- `deVallibus104.g6`、`c24_h7_168.g6`
- `short-cycle-audit.json`
- de Vallibus, *The Planar de Vallibus Graph*（Zenodo, 2026-12-01）
- Rehwaldt, aiXiv:261126.000002（2026-11-26）
- Garcia, arXiv:2609.04686（2026-09）

## 独立复算（networkx，2026-12-10）

| 图 | n | m | 度 | κ | 平面 | 4/8/16 | 环长谱 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| deVallibus104 | 104 | 156 | 全 3 | 3 | 是 | 0/0/0 | 3,5,6,7,9–15 |
| c24_h7_168 | 168 | 252 | 全 3 | 3 | 是 | 0/0/0 | 仅 3,5,6,7 |
| Markström 24 | 24 | 36 | 全 3 | 3 | 是 | 0/0/**228** | 3,5,6,7,9–16 |

计数经去重（每个环按 2L 次重复除掉）后与 `short-cycle-audit.json` 一致。

## 观察

1. **104 图确实避开 4/8/16**，且 3-连通、平面、全三次；这是目前已知最小记录。
2. **168 图的谱更“干净”**：只有 3/5/6/7，没有 9–15；代价是顶点更多。
3. **Markström 24 是近失**：4/8-free，但含 228 条 16-环。Garcia 已证 ≤23 个顶点的最小度 3 图必有 C4 或 C8，所以 24 是 4/8-free 的尖锐下界。
4. **跳变**：4/8-free 的最小值是 24，加上 16-free 后记录直接到 104；中间 25–103 没有已知例子。
5. de Vallibus 的“全局最优”只在“平面三次基图 ≤18 阶的所有 inflation”范围内，**不是绝对下界**。

## 为什么可能有意思

- 24→104 的跳变本身是一个结构现象：C16 的排除似乎强制了很大的图。
- 若能在 25–103 找到例子，直接改写记录；若不能，需要新的下界工具。
- 168 图的“少环长谱”可能对结构证明更友好。

## 可检验的下一步

1. 用 plantri 或 SAT 搜索 24–103 阶的平面三次 4/8/16-free 图（先做 24–40 的可行性测试）。
2. 独立复核 de Vallibus 声称的 44 个 Cube 见证分类。
3. 查 Klas Markström 的 cubic graphs avoiding cycles 数据页，看是否已有 4/8/16 组合的完整搜索。

## 状态

进行中（观察已确认，搜索未开始）。


## 可复现证书（2026-12-10）

- 脚本：`work/eg-search-2026-12-10/verify_graphs.py`
- 证书：`docs/research/discoveries/eg-graph-certificate-2026-12-10.json`
- 方法：networkx DFS 枚举 ≤16 的简单环，按 2L 去重

显式 16-环（Markström 24）：

```
0-3-23-22-21-16-12-6-5-11-9-15-13-14-19-1-0
```

## 搜索可行性（本轮）

- 本机无 plantri / nauty geng；有 pysat 1.9
- 24–40 阶的平面三次图枚举需要生成器；SAT 直接编码 C16 约束的变量数过大
- 下一步：安装 plantri（或下载 Windows 二进制），再用 ≥4/8/16 过滤


## Lean 证书（2026-12-10）

- 文件：`docs/research/discoveries/lean/MarkstromC16.lean`
- 定理：`Markstrom24.markstrom_c16`，断言 16 个顶点互异、闭合，且每条相邻边都在边表中
- 编译：`lake env lean MarkstromC16.lean` → exit 0，0 errors
- 公理审计：`#print axioms` → **不依赖任何公理**（纯 `decide` 计算）
