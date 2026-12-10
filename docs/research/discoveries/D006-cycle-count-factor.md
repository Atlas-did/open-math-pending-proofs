# D006 环计数的去重因子：2 还是 2L

## 来源

- `eg-search/filter.c` 与两次 C16 计数脚本（2026-12-10）
- Markström 24 图的 C16 计数

## 观察

两种 DFS 枚举的重复倍数不同：

| 枚举方式 | 每个环被数次数 | 去重因子 |
| --- | --- | --- |
| 任意起点 s，不限制顶点顺序 | 2L（L 个起点 × 2 方向） | 2L |
| 只从最小顶点 s 出发，且只访问 > s 的顶点 | 2（两个方向） | **2** |

错误案例：用最小顶点法数 Markström 的 C16，却除以 2L=32：
456/32 = 14，而正确值是 456/2 = **228**。

## 影响

- 104/168 的证书计数用的是“任意起点 + 2L”，正确。
- 幸存者 C16 表第一次用了“最小顶点 + 2L”，全部偏小 L 倍；已改为除以 2 并重算。

## 可检验的下一步

在复现脚本里对同一个图同时跑两种方法，断言结果相等：
`count_any_start(G,L)//(2L) == count_min_start(G,L)//2`。

## 状态

已确认并修正。


## 交叉断言脚本（2026-12-10）

`eg-search/check_counts.py`：对同一个图同时跑两种枚举，断言
`count_any_start(G,L)//(2L) == count_min_start(G,L)//2`。

实测：

| 图 | C4 | C8 | C16 |
| --- | --- | --- | --- |
| Markström 24 | 0 | 0 | **228** |
| deVallibus 104 | 0 | 0 | 0 |
| Rehwaldt 168 | 0 | 0 | 0 |

三张图全部通过。


## 冒烟测试脚本（2026-12-10）

`eg-search/selftest.sh`：用仓库内的 5 个小图（cube/Petersen/Markström/104/168）跑

- filter 对照：cube 被 C4 拒、Petersen 被 C8 拒、Markström 被 C16 拒
- `check_counts.py` 双法交叉断言

实测输出：

```
total 1 c4free 0 c8free 0 hits 0   (cube)
total 1 c4free 1 c8free 0 hits 0   (Petersen)
total 1 c4free 1 c8free 1 hits 0   (Markström)
```
