# 二十二圆的精确最优覆盖

设 $c=\cos(\pi/7)$。用 22 个等半径闭圆盘覆盖闭单位圆盘，最小半径及 P87 最大得分为

$$
r_{22}=\frac{1}{\sqrt{32c^4-8c^2+1}},\qquad R_{22}=\frac{1}{r_{22}}.
$$

[Statement.lean](../../DiskCovering/N22/Statement.lean) 的 `DiskCovering.N22.exact` 直接给出欧氏平面闭球形式的精确值。其余入口与 n=21 对齐。下界对任意布局成立，允许圆心重合或位于目标盘外。没有证明最优布局唯一。

| 含义 | 公开定理 |
| --- | --- |
| 实坐标、标准欧氏度量 | `Cover22.global22`、`Cover22.global22_metric` |
| 22 个显式圆心覆盖整个盘 | `Cover22.covering_construction22` |
| 任意非负可行半径的下界 | `Cover22.lower_bound22` |
| 目标圆心平移到 $(1,1)$ | `Cover22.global22_arena` |
| 22 个单位盘能覆盖的最大圆盘 | `Cover22.global22_max_disc` |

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

## 为什么不能更小

1. [Reduce22](../../DiskCovering/N22/Classification/Reduce22.lean) 和 [Canonical22](../../DiskCovering/N22/Classification/Canonical22.lean) 将任何严格改进归约为边界长度为 13、14 或 15 的剖分见证。七重旋转对称性只用于构造候选。
2. [After13](../../DiskCovering/N22/Classification/After13.lean) 排除 13 外盘。[FinalTopology22](../../DiskCovering/N22/Classification/FinalTopology22.lean) 与 [Optimal22](../../DiskCovering/N22/Optimal22.lean) 排除 15 外盘。[After14_22](../../DiskCovering/N22/Classification/After14_22.lean) 将剩余情形归约到一张有 28 个面的网络。
3. [Last22](../../DiskCovering/N22/Lower/Last22.lean) 把 28 个面见证、22 个圆心和 14 个弧端点组成 64 点网络。严格改进会使 112 条杆都缩短。由平衡关系得到位移能量的严格上界，再由[内部消元](../../DiskCovering/N22/Lower/Interior22.lean)、[弧端点估计](../../DiskCovering/N22/Lower/SumPairs22.lean)和[边界消元](../../DiskCovering/N22/Lower/Boundary22.lean)得到相反的不等式。[Impossible22](../../DiskCovering/N22/Lower/Impossible22.lean) 给出矛盾。
4. [Optimal22](../../DiskCovering/N22/Optimal22.lean) 将上界和三支排除合成 `DiskCover.TwentyTwo.optimal22`。压缩证书在 Lean 展开阶段解码，[枚举树](../../DiskCovering/N22/Certificates/Sieve22.lean)和[投影](../../DiskCovering/N22/Certificates/Trail22.lean)的判定由内核核验。重放无需外部枚举程序。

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
```

[全仓验证](../verification.md) · [学术引用及构型来源](../../REFERENCES.md)
