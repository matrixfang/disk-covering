# 从覆盖到最优性证明

给定候选半径 $r_*$，证明最优性需要两件事。先构造半径为 $r_*$ 的覆盖，再排除半径严格小于 $r_*$ 的所有覆盖。两边可以使用不同的坐标和辅助构造。

## 1. 把连续覆盖写成可核验的见证

[Geometry/Extrema.lean](../DiskCovering/Geometry/Extrema.lean) 定义 `Layout n`、闭单位盘 `D` 和 `Covers c s`。Lean 中的 $s=r^2$ 是平方半径，`d p c` 也是距离的平方。对每个 $p\in D$，至少有一个圆心 $c_i$ 满足 $\|p-c_i\|^2\le s$。

[Mesh 与 Witness](../DiskCovering/Combinatorics/Plantri.lean) 用有向外边和三角面记录组合结构。几何见证还要说明谁负责哪段边界弧，并为每个三角面给出同时落在三个覆盖盘中的点。这样的点可以有距离余量。把所有面都强制为三圆活跃点会把竞争布局限制得过窄。

- [same_radius](../DiskCovering/Reduction/Dualization.lean) 将平方半径 $s<1$ 的覆盖转成同一平方半径的合法剖分见证，允许改变布局。
- [witness_covers](../DiskCovering/Certificates/WitnessCover.lean) 由合法剖分及其见证推出整个闭盘的覆盖，包括弧端点和内部。

对于给定的有理圆心，还可以直接用 [covers_iff_tests](../DiskCovering/Geometry/Reduction.lean) 把覆盖条件变成有限的弦与顶点测试。[有理数检查器](../DiskCovering/Certificates/Rational.lean)用于验证十一圆的初始上界和[二十二圆的九位小数构型](../DiskCovering/N22/Upper/Grid.lean)。后者按第一个圆心的编号拆分三元组检查，避免一次展开所有有理数运算。二十二圆的精确上界另用半扇区覆盖证明。

## 2. 保留任何可能的严格改进

记 $t=r_*^2$。[ImprovementPreserved](../DiskCovering/Reduction/Improvement.lean) 表达的条件是，若存在平方半径低于 $t$ 的覆盖，候选集合中就至少有一张图也能在该阈值下实现见证。这样可以合并等价分支，也可以用一张图替代另一张图。所有代表都被排除后，原问题便不存在严格改进。

十一圆利用外圈容量、面数、有向边和角差约束，把候选缩小到 [49 → 7 → 1](n11/reduction.md)。归约保留的是严格改进的存在性，所以不能由最后只剩一张图推断最优布局唯一。

## 3. 验证连续不等式

[投影消元](../DiskCovering/Optimization/Projection.lean)把每条距离约束转为线性不等式。选择权重使自由点的贡献相互抵消，留下可用边界角度估计的项。[余弦界](../DiskCovering/Optimization/CosineBounds.lean)给出整数近似及其误差证明。若一次估计不足，可以按角差分段，分别验证两侧，覆盖分界点。

十一圆在定位后还需要[受力平衡与二次型下界](../DiskCovering/N11/Lower/Stress.lean)。该步骤针对本案例的接触关系及权重。移植到另一个圆盘数量时必须重新验证适用条件。

## 4. 合并精确上界和下界

[十一圆方程组](../DiskCovering/N11/Exact/Input.lean)固定整体旋转，使用 [root_unique](../DiskCovering/N11/Exact/Root.lean) 证明指定盒内恰有一根。由此得到[可行见证](../DiskCovering/N11/Upper/Cover.lean)，并与[排除严格改进的定理](../DiskCovering/N11/Lower/Continuous.lean)合并，得到 [optimum](../DiskCovering/N11/Optimal.lean)。[坐标形式的结论](../DiskCovering/N11/Statement.lean)可以直接核对全部量词。

## 5. 在其他规模复用下界

[二十一圆](n21/proof.md)将局部几何排除合并到待补边的整行候选上，最后在一张 27 面图上使用[有限指标集的受力不等式](../DiskCovering/Optimization/FiniteStress.lean)与[二次型消元](../DiskCovering/Optimization/QuadraticElimination.lean)。两条通用工具都不导入具体案例。

已证半径也能限制更大的布局。在完全位于目标内的测试子盘上，把长度按子盘半径缩放，便可应用小规模下界。[moving21](../DiskCovering/N21/Transfer.lean)给出何时至少需要 22 个圆盘。合并多个子盘的计数时必须控制重复使用的圆盘数。

## 6. 二十二圆如何保留等号

[二十二圆](n22/README.md)用一个中心和三组七个圆心给出上界。覆盖一个半扇区后可旋转、反射到整个闭盘。下界从任意平方半径不大于候选值的覆盖出发。为追踪原圆心，[fromTopology](../DiskCovering/N22/Direct22.lean) 依次调用 `prepare`、`dualization` 和 `extract`。外盘数界、角度预算、投影和与有向环论证将所有可能的等号情形归到同一个 28 面网络。固定首个弧端点后，[正权杆网络](../DiskCovering/N22/Lower/Rigid22.lean)的位移全零，给出旋转和换标意义下的唯一性。

[直接几何证明](n22/proof.md)复用[最小值存在性](../DiskCovering/Geometry/Minimum.lean)和二十一圆目录中的径向、角度与边界引理。证明无需剖分目录、旧搜索树或二十一圆的最优值。[独立审计](../audits/Direct22.lean)核对导入关系和实际使用的声明。

## 源码组织

共享目录按用途分组，允许互相导入，不导入任何具体案例目录。部分共享引理带有特定外圈数量或角度假设，使用前请核对命题。案例放在 `DiskCovering/N<n>/` 下，生成的分支和整数表集中在各自的 `Tables/` 目录。文件导入路径采用 `DiskCovering.*`，定理沿用已有的 `DiskCover`、`Cover11` 等命名空间。

[十一圆证书导读](n11/certificates.md) · [验证指南](verification.md) · [项目路线图](../ROADMAP.md)
