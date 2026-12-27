# 十一圆证明的紧凑源码

[数学证明](proof.md)给出几何论证。这里介绍怎样阅读和核对 Lean 源码。主入口为 [Optimal.lean](../../DiskCovering/N11/Optimal.lean) 中的 `optimum`。要直接查看量化任意平面圆心和单位盘中任意点的命题，读 [Statement.lean](../../DiskCovering/N11/Statement.lean) 中的 `global11`。

## 阅读顺序

1. [Preserved.lean](../../DiskCovering/N11/Classification/Preserved.lean) 依次证明 `initial49`、`seven`、`single`、`any_better`。这里负责将任意严格改进归约到一张图。
2. [Grid.lean](../../DiskCovering/N11/Classification/Grid.lean) 中的 `rod`、`support`、`fallback` 是投影证明的几何引理。[ProjectionLeaf.lean](../../DiskCovering/N11/Classification/ProjectionLeaf.lean) 统一组织整数表和这些引理。
3. [Continuous.lean](../../DiskCovering/N11/Lower/Continuous.lean) 把角度定位与局部下界连接起来。[Stress.lean](../../DiskCovering/N11/Lower/Stress.lean) 给出受力平衡如何排除严格改进的计算。
4. [Optimal.lean](../../DiskCovering/N11/Optimal.lean) 组合隔离根、覆盖上界和连续下界。证明中出现的生成模块均收录在 [DiskCovering](../../DiskCovering) 中。

## 怎样读一张投影表

以生成的 [ELBatch0.lean](../../DiskCovering/N11/Classification/Tables/ELBatch0.lean) 中的 `leaf23594_0` 为例。表头写作 `projection_leaf leaf23594_0 using rod limit 19 50 at 0`。它选用 `rod` 引理和平方半径阈值 `limit`，估计费用时用半径 19/50，角度以第 0 个边界点为基准。

- `rods%` 中每个三元组为（圆心编号，横向权重，纵向权重）。前 2b 条按每个边界点两条分组，其后按每个面交点三条分组。开头的 `(0,7,-45)` 表示从第 0 个边界点到圆心 0 的约束，权重为 (7,−45)。
- `sectors%` 中每个三元组为（反向角差上界，正向角差上界，投影下界）。角度单位是 π/5000000。每行对应一个边界点。
- `projection_leaf` 是 Lean 命令宏。它为每条距离和角差生成假设，用整数平方根建议费用上界。每条非零权重的费用由 `decide +kernel` 核验。边界点合力由相邻两条权重相加得到，投影下界由端点或负范数校验。最后 `linarith only [top, bot]` 验证相加后不等式矛盾。宏不提供任何公理。
- 生成的 [KEWBatch0.lean](../../DiskCovering/N11/Classification/Tables/KEWBatch0.lean) 把实际网格见证的距离和角差交给这些定理。点、圆心或角差对不上时，应用定理的类型检查就会失败。查看 [ZoneTree.lean](../../DiskCovering/N11/Lower/ZoneTree.lean) 可见同一机制如何验证最后一张图的定位。

704 个排除叶使用这个模板，其中 302 个用于 49 → 7 → 1，402 个用于连续定位。定位还有 25 个叶子直接证明进入目标角度范围。旧的粗下界证明也使用同一模板，其 235 个排除叶不计入精确证明。

## 怎样读枚举分支

[State.lean](../../DiskCovering/N11/Classification/State.lean) 定义选面、边义务、冲突和面数上限。[ET9Base.lean](../../DiskCovering/N11/Classification/Tables/ET9Base.lean) 和 [ET10Base.lean](../../DiskCovering/N11/Classification/Tables/ET10Base.lean) 按有向边组织选择定理。例如 `ET9Base.lean` 中的 `pick9_2_3` 要求对每个允许的第三顶点分别给出矛盾。接着在 [ET9D0Batch0.lean](../../DiskCovering/N11/Classification/Tables/ET9D0Batch0.lean) 的 `node9_0` 中逐个分支查看这些理由。

| 分支 | 含义 |
|---|---|
| `clash` | 两个不同三角面占用相同的有向边 |
| `c.n…` 和 `chordOf` | 已选面强制出现矛盾的角差条件 |
| `overBudget9` 或 `overBudget10` | 由已选面的成员证明推断面列表，检查不同面的数量超过上限 |
| `kill…` | 通过换标、镜像或复制面交点，用代表图排除 |
| `pick…` 或 `node…` | 继续选择第三顶点，或进入另一个子树 |

具体边号和面号触发的有限检查由 Lean 在调用处自动补全。每个分支仍然有可见的证明项。分支各占一行，因此枚举部分的行数增加了，嵌套的 `Or.elim` 和重复面列表则集中在公共引理中。
