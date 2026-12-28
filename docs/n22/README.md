# 二十二圆的精确最优覆盖与唯一性

设 $c=\cos(\pi/7)$。用 22 个等半径闭圆盘覆盖闭单位圆盘，最小半径及 P87 最大得分为

$$
r_{22}=\frac{1}{\sqrt{32c^4-8c^2+1}},\qquad R_{22}=\frac{1}{r_{22}}.
$$

[Statement.lean](../../DiskCovering/N22/Statement.lean) 的 `DiskCovering.N22.exact` 直接给出欧氏平面闭球形式的精确值。下界对任意布局成立，允许圆心重合或位于目标盘外。**达到连续最优半径的每个布局都是下表构型的整体旋转和换标。** 这也包括镜像构型。九位小数输入的最小半径另行验证，唯一性结论只针对连续最优值。

| 含义 | 公开定理 |
| --- | --- |
| 实坐标、标准欧氏度量 | `Cover22.global22`、`Cover22.global22_metric` |
| 22 个显式圆心覆盖整个盘 | `Cover22.covering_construction22` |
| 任意非负可行半径的下界 | `Cover22.lower_bound22` |
| 目标圆心平移到 $(1,1)$ | `Cover22.global22_arena` |
| 22 个单位盘能覆盖的最大圆盘 | `Cover22.global22_max_disc` |
| 任意最优覆盖与显式构型之间的旋转和置换 | `DiskCovering.N22.unique` |
| 任意两个最优覆盖之间的旋转和置换 | `DiskCovering.N22.congruent` |

两个连续最优值的严格区间均由 Lean 验证，宽度为 $10^{-60}$。

```text
0.253251459835092358077649055387843359594568644621451609304243
  < r₂₂ <
0.253251459835092358077649055387843359594568644621451609304244

3.948644563198813004697495956820417941011918160730850594872867
  < R₂₂ <
3.948644563198813004697495956820417941011918160730850594872868
```

## 构型与上界

取 $h=\pi/7$，记 $v(t)=(\cos t,\sin t)$。对 $k=0,\ldots,6$，令 $t_k=2kh$。[ring22](../../DiskCovering/N22/Upper/Rings22.lean) 按下表编号。坐标以目标盘中心为原点。

| 下标 | 圆心 |
| --- | --- |
| $k$ | $4r_{22} c^2 v(t_k)$ |
| $7+k$ | $2r_{22} c v(t_k+h)$ |
| $14+k$ | $4r_{22} c v(t_k+h)$ |
| 21 | $(0,0)$ |

[Wedge22](../../DiskCovering/N22/Upper/Wedge22.lean) 用距离不等式处理一个半扇区。[Exact22](../../DiskCovering/N22/Upper/Exact22.lean) 将任意盘内点归到相应扇区，证明 `exactUpper`。计算区间时利用 $a=2\cos(2\pi/7)$ 满足的[三次方程](../../DiskCovering/Geometry/Rim/Seven.lean) $a^3+a^2-2a-1=0$ 和 $R_{22}^2=5+6a+2a^2$。

## 为什么不能更小，等号何时成立

[完整证明导读](proof.md)列出三支的角度、投影和能量不等式。对任意 22 个圆心，假定它们以平方半径 $s\le r_{22}^2$ 覆盖单位盘。[Direct22](../../DiskCovering/N22/Direct22.lean) 通过 `prepare`、`dualization`、`extract` 提取原布局的剖分见证。边界允许零长度弧，圆心连线无需给出平面嵌入。[外盘数界](../../DiskCovering/N22/Classification/Reduce22.lean)把边界顶点数 $B$ 限制在 13 至 15 之间。

| 外盘数 | 直接证明 |
|---|---|
| [15](../../DiskCovering/N22/Classification/Fifteen22.lean) | 将原点盘以外的六个内盘按方向排序。要补上六个方向间隔，外盘所需的弧长损失超过总预算。 |
| [13](../../DiskCovering/N22/Classification/Thirteen22.lean) | 投影和与内角估计迫使一外两内的面恰有八张。再选一个至多属于五张面的内点，推出同一个量既大于 43.069 又至多为 43.0553。 |
| [14](../../DiskCovering/N22/Classification/Fourteen22.lean) | 提取七个内点组成的环，证明七个外支撑沿边界每次恰好前进两步，恢复全部 28 张面。 |

这三步无需生成或遍历候选剖分目录。Lean 仍检查有限指标、角度分段和有理不等式。

在 $B=14$ 时，28 个面见证、22 个圆心和 14 个弧端点组成 64 点网络。112 条杆长均不超过候选值。固定第一个弧端点后，[能量估计](../../DiskCovering/N22/Lower/Margin22.lean)保留了余量 $7000\sum_i u_i^2$，迫使所有端点的角位移为零。[刚性证明](../../DiskCovering/N22/Lower/Rigid22.lean)沿正权杆传播零位移，固定全部 64 个点。因此 $s=r_{22}^2$。

[Unique22](../../DiskCovering/N22/Unique22.lean) 将两组圆心分别换标到同一个参考构型，转角之差给出两组圆心之间的旋转。取其中一组为 `ring22`，便得到 [Statement](../../DiskCovering/N22/Statement.lean) 的 `unique`。这一步从覆盖条件推出七重对称性，竞争布局没有对称性假设。

## 与早期证明的关系

[最初发布的二十二圆证明](https://github.com/matrixfang/disk-covering/tree/1b4bfa01bc69a0e38eebbbcf3b806fbcdf6fef5e/DiskCovering/N22)通过枚举证书排除严格改进。当前版本保留精确构型、半径区间、P87 数据和原公开接口，删除了该案例的搜索树与投影批次。两版均按 `DiskCovering/N22/` 下的 Lean 文件统计，包括案例接口和九位小数构型，不含共享库。

| 版本 | Lean 文件数 | UTF-8 字节数 | 结论 |
|---|---:|---:|---|
| [1b4bfa0](https://github.com/matrixfang/disk-covering/commit/1b4bfa01bc69a0e38eebbbcf3b806fbcdf6fef5e) | 117 | 1,349,408 | 最优性 |
| 直接几何证明 | 93 | 525,378 | 最优性及连续最优布局唯一性 |

[独立依赖审计](../../audits/Direct22.lean)随全仓验证运行。它核对共享库中实际使用的声明，并检查三支直接证明及等号刚性均参与结论。

## P87 九位小数构型

[英文投稿草稿](minmax-arena.md) · [输入 JSON](p87-n22-v1.json) · [P87 证明讨论入口](https://minmaxarena.com/en/community?view=issues&type=proof&problem=circles-cover-disc&instance=p87-n22-v1#new-thread)

[竞技场题页](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n22-v1)的输入半径最多有九位小数。[JSON](p87-n22-v1.json) 将上述构型整体旋转约 0.02074373737176855 弧度、平移至 $(1,1)$，圆心取最近的九位小数，半径取 **0.253251460**。该构型由本项目生成。得分为 $10^9/253251460$，约为 3.948644560627607。

- [Grid.lean](../../DiskCovering/N22/Upper/Grid.lean) 以十亿分之一为单位记录圆心相对 $(1,1)$ 的整数偏移。`Grid.sites` 检查互异性及盘内约束，`Grid.covers` 通过有理数判据检查全盘覆盖。
- `DiskCovering.N22.grid_covering` 给出平移后的覆盖。`DiskCovering.N22.grid_minimum` 证明即使允许任意实圆心，以十亿分之一为单位的最小半径整数仍为 253251460。连续下界已排除 253251459 及以下的整数。

从仓库根目录运行以下命令。Python 用标准库按上述旋转角复算舍入坐标，再比对 JSON 和 Lean 整数表。浮点复算用于核对数据来源，覆盖由 Lean 以精确有理数验证。Lean 证明本身不读取 JSON。

```sh
python3 scripts/check_p87_22.py
lake build +DiskCovering.N22.Statement
lake env lean audits/N22.lean
lake env lean audits/Direct22.lean
```

[全仓验证](../verification.md) · [学术引用及构型来源](../../REFERENCES.md)
