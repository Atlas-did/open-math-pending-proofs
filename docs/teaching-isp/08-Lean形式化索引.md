---
类型: 索引
课程: 数学前沿
---

# Lean 形式化索引（ISP 教学）

项目目录：`D:/MathResearch/lean/lehmer`（Lean 4.36 + Mathlib v4.36.0）
验证方式：`lake env lean 文件`，看退出码与输出。

## 文件与内容

| 文件 | 主要内容 | 状态 |
|---|---|---|
| `ISPExercise1.lean` | 多项式保持 M 不变；⟨p(T)ξ, ζ⟩ = 0 | status 0 |
| `ISPExercise2.lean` | range/ker = zeroPrefix k；rshift^d = 0；zeroPrefix k 在 rshift 下不变 | status 0 |
| `ISPExercise3.lean` | 对角算子保持单坐标支撑子空间 | status 0 |
| `AdjointOrthogonal.lean` | M 不变 ⇒ Mᗮ 在 T† 下不变；自伴推论 | status 0 |
| `NilpotentKernel.lean` | 非零幂零算子在有非零向量的空间上核非平凡 | status 0 |
| `EigenInvariant.lean` | 特征向量张成一维不变子空间 | status 0 |
| `ToyMatrix.lean` | toyM^3 = 0；toyM²e1 = 2εe4；toyM e2 = εe4 ≠ 0 | status 0 |

## 复跑命令

    cd D:/MathResearch/lean/lehmer
    lake env lean ISPExercise1.lean
    lake env lean ISPExercise2.lean
    lake env lean ISPExercise3.lean
    lake env lean AdjointOrthogonal.lean
    lake env lean NilpotentKernel.lean
    lake env lean EigenInvariant.lean
    lake env lean ToyMatrix.lean

## 相关讲义

- [[教学·ISP 第1课：不变子空间与右移]]
- [[教学·ISP 第2课·动手算：4×4 玩具模型]]
- [[教学·ISP 第3课（草稿）：block 与三条指标]]
- [[教学·ISP 第4课（草稿）：三步反证]]

## 备注

这些是教学练习的形式化，不是论文证明的形式化。
论文的完整 Lean 证明在 Anthropic 的 formal-math 仓库，与本目录无关。
