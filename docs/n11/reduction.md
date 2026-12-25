# 十一圆的单构型归约

[Preserved.lean](../../DiskCovering/N11/Classification/Preserved.lean) 已在 Lean 中将十一圆的严格改进问题归约到第 **25059** 行。对任意平方半径阈值 $t\le (19/50)^2$，有

$$
 (\exists c,s,\ s<t\ \land\ \operatorname{Covers}(c,s))
 \quad\Longleftrightarrow\quad
 (\exists z,u,\ u<t\ \land\ \operatorname{Witness}(G_{25059},z,u)).
$$

这个等价允许改变布局，只要求保留一个低于同一阈值的见证。它不要求所有剖分都在目录中。目标图可用九个外盘和两个内盘描述，两个内盘分别负责外圈的四条和五条边。详见[精确最优性证明](proof.md)。

## Lean 主定理

以下名称均在 `DiskCover.Plantri.FixedRim.Eleven` 下。前四个定理只需阈值条件 `le : t ≤ limit`。

| 名称 | 结论 |
|---|---|
| `initial49` | 任意严格改进在 49 行中有见证 |
| `seven` | 42 个直接投影证书将目标缩为七行 |
| `single` | `ImprovementPreserved {targetRow} t` |
| `iff_target` | `Improvement 11 t ↔ FeasibleBelow t targetRow` |
| `preserved` | 将 `single` 实例化到已验证的有理上界的平方 |

## 从任意覆盖到 49 行

[State](../../DiskCovering/N11/Classification/State.lean) 的 `normalized` 从改善覆盖出发，经同半径对偶化、固定外圈和换标得到九外或十外状态，保留面数上界、外边义务、反向面义务和低于阈值的见证。[Unique](../../DiskCovering/N11/Classification/Unique.lean) 对合法剖分的构造归纳，证明每条有向边至多属于一个面，并证明规范换标保持这一性质。

[枚举树](../../DiskCovering/N11/Classification/Tables/ET9D0G0.lean) 每次选择仍未满足的有向边。Lean 的[选择引理](../../DiskCovering/N11/Classification/Tables/EP9.lean) 核验该边的所有可能第三顶点，并对每种选择分别证明结论。分支可因有向边冲突、角差矛盾或超出面数上界而结束。其余终端由 [Motion](../../DiskCovering/N11/Classification/Motion.lean) 验证可以把旧面交点复制给某一行的全部面，同时保持外圈关系。由此构造低于同一阈值的目录见证。搜索顺序、哪个分支可剪、终端应该对应哪一行，都由 Python 提议，Lean 逐项验证。

| 外圈 | 递归节点 | 终端替代 | 超预算分支 | 角差冲突规则 | 代表行 |
|---|---:|---:|---:|---:|---:|
| 9 | 5247 | 1046 | 1010 | 18 | 34 |
| 10 | 884 | 181 | 101 | 77 | 15 |

以上访问量来自证明生成器，角差冲突规则数按不同禁止组合统计。十外的 77 条包括 65 对、10 个三元组和 2 个五元组。每条规则均由真实责任弧的角差不等式推出。`exhaust9` 与 `exhaust10` 证明若所有对应代表都没有低于 t 的见证，则相应的状态不存在。无需用 plantri 的外部完备性假设。

## 从 49 行到单行

[CosineBounds](../../DiskCovering/Optimization/CosineBounds.lean) 把一整周分成 10⁷ 单位。对于整数 n 满足 |n| ≤ 15000000，`Grid.approx` 证明

$$
 |C(n)-10^{29}\cos(nπ/5000000)|\le 5\cdot10^{17}.
$$

先将角度除以 2²⁶，以 π 的有理包围和余弦二次近似得到初始界。每次倍角用整数除法向下取整，误差最多变为原来的四倍再加一。正弦通过余角转换。[Grid](../../DiskCovering/N11/Classification/Grid.lean) 据此证明圆周弧长上界、跨边上界、投影端点和距离代价。端点投影非负时用短弧支持引理，其他情况使用负范数下界。

[投影模板](../../DiskCovering/N11/Classification/ProjectionLeaf.lean) 在归约阶段共用于 302 个投影叶证明，含 42 个直接排除和 260 个分段叶。每个叶中，Lean 对距离不等式进行投影并在线性消元时消去全部自由点。分段使用 `Grid.cut`，若加上一个角差上界会导致矛盾，就能在另一侧保留反向不等式。每个新上界的最短路都有由 `Grid.link` 构造的加法证明。六行的全部分段和最后余区间逐一排除。原始权重文件、浮点优化、Python 区间计算及目录统计均不作为 Lean 公理。

## 上界与 Lean 接口

[RationalBound](../../DiskCovering/N11/Upper/RationalBound.lean) 取 [Yixuan Ma 的 n11.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n11.json) 中 11 对小数坐标作为有理数。坐标逐项转为分数，见[来源和许可](../../REFERENCES.md)。由本项目 [Rational.check_iff](../../DiskCovering/Certificates/Rational.lean) 在 Lean 内核验证半径 0.37998385311983868974 的覆盖。因此任何最优解都严格落在 0.38 之下。

[Setup](../../DiskCovering/N11/Classification/Setup.lean) 取 α = arccos(889/1250)，证明 8α < 2π。原点需要内盘，故外圈 B 只能为 9 或 10。跨度界 k = 5 排除跨度超过 B−7 的外圈边。定理 `fixed` 保留相同平方半径的见证，`optimum_witness` 适用于达到最小值的布局，`preserves` 给出严格改进的存在性保留。其目标 `both` 是两个未启用角度过滤的固定外圈生成器的并集。

[Projection](../../DiskCovering/Optimization/Projection.lean) 的 `update` 和 `tighten` 验证角差约束的更新与二分，`eliminate` 对任意有限点集和约束集证明投影消元判据。[Target](../../DiskCovering/N11/Classification/Target.lean) 经一个初始三角形、八次加顶点和两次连接，验证第 25059 行与一个合法剖分同构。`sound` 证明该行的任意见证都覆盖单位盘。
