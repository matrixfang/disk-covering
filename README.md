# Disk Covering — 单位圆盘最优覆盖的 Lean 证明

**matrixfang** · [学术引用](REFERENCES.md#引用本仓库) · [CITATION.cff](CITATION.cff) · [代码 MIT](LICENSE) · [文稿、图示与数据 CC BY 4.0](LICENSE-CC-BY-4.0.txt)

给定 $n$ 个等半径闭圆盘，怎样放置它们才能用最小的半径盖住整个闭单位圆盘？本项目用 Lean 4 验证具体构型确实覆盖单位盘，并证明任何更小的半径都不可行。

设 $D=\{x\in\mathbb R^2:\|x\|_2\le 1\}$。对每个正整数 $n$，目标是求

$$
r_n=\inf_{c_1,\ldots,c_n\in\mathbb R^2}\ \max_{x\in D}\ \min_{1\le i\le n}\|x-c_i\|_2.
$$

圆心可以重合，也可以位于单位盘外。覆盖允许重叠，必须包括边界和内部。[问题历史](docs/history.md)介绍五圆游戏和十一圆为何打破了八至十圆的规律。

## 已验证的结果

| 圆盘数 | 最小半径（近似） | 精确值与全局最优性 | Lean 入口 | 最小多项式 |
| --- | --- | --- | --- | --- |
| [11](docs/n11/README.md) | 0.37998385311983868972 | [隔离根、构型与证明](docs/n11/proof.md) | [global11 / global11_metric](DiskCovering/N11/Statement.lean) | 未完成 |
| [21](docs/n21/README.md) | 0.26284507240358458065 | [隔离根、构型与证明](docs/n21/proof.md) | [Cover21.global21 / global21_metric](DiskCovering/N21/Statement.lean) | 未完成 |
| [22](docs/n22/README.md) | 0.25325145983509235808 | [七重对称构型、精确值与唯一性](docs/n22/README.md) | [Cover22.global22 / global22_metric](DiskCovering/N22/Statement.lean) | 未形式化 |
| [23](docs/n23/README.md) | 0.24995377658605018325 | [隔离根、组合排除与修正能量](docs/n23/proof.md) | [DiskCovering.N23.global / global_metric](N23/Statement.lean) | 未完成 |
| [24](docs/n24/README.md) | 0.24530165016852390995 | [隔离根、分支排除与修正能量](docs/n24/proof.md) | [DiskCovering.N24.global / global_metric](N24/Statement.lean) | 未完成 |

<p align="center"><img src="assets/n11/layout.svg" width="360" alt="十一圆构型，外圈九个圆盘，内部两个圆盘"> <img src="assets/n21/layout.svg" width="360" alt="二十一圆构型，外圈十三个圆盘，内部八个圆盘"></p>

五项定理均将最小半径夹在相邻的两个 $10^{-60}$ 的整数倍之间，同时提供初等实坐标形式与基于 [Spec.lean](DiskCovering/Spec.lean) 中 `EuclideanSpace ℝ (Fin 2)` 及 `Metric.closedBall` 的标准度量空间形式（并提供规范命名 `DiskCovering.N11.global`、`DiskCovering.N21.global`、`DiskCovering.N22.global`、`DiskCovering.N23.global`、`DiskCovering.N24.global` 及其 `_metric` 版本）。所有案例都允许任意竞争布局。二十一圆的[子盘推论](DiskCovering/N21/Transfer.lean)还可用于其他规模的覆盖下界。后续研究方向见[路线图](ROADMAP.md)。

**二十二圆的连续最优布局在整体旋转和换标意义下唯一**，见 [unique 与 congruent](DiskCovering/N22/Statement.lean)。令 $c=\cos(\pi/7)$，则 $r_{22}=1/\sqrt{32c^4-8c^2+1}$。[精确值定理](DiskCovering/N22/Statement.lean)还给出了 P87 的最大目标半径。若输入半径最多保留九位小数，最小可行值为 **0.253251460**，见[构型和验证方法](docs/n22/README.md#p87-九位小数构型)。另附 [P87 英文投稿草稿](docs/n22/minmax-arena.md)和[可导入的 JSON](docs/n22/p87-n22-v1.json)。

## 证明路线

1. [几何与归约](docs/methodology.md)从任意覆盖提取边界弧和三角面的见证。
2. 十一圆与二十一圆通过[构型筛选](docs/n11/reduction.md)排除分支。[二十二圆](docs/n22/proof.md)直接分析 13、14、15 个外盘的情形，无需枚举剖分。[二十三圆](docs/n23/proof.md)和[二十四圆](docs/n24/proof.md)用组合证书缩小范围，再用角差界和修正能量排除严格改进。
3. [精确构造与下界](docs/n11/proof.md)验证覆盖并排除严格改进。二十二圆进一步用[网络刚性](DiskCovering/N22/Lower/Rigid22.lean)确定等号情形。
4. Lean 逐项检查[证书](docs/n11/certificates.md)，再[审计定理依赖](docs/verification.md)。

## 重放

安装 elan、Python 3.9+ 和 Git 后，在仓库根目录运行

```sh
lake exe cache get
./scripts/verify.sh
```

[统一入口](DiskCovering.lean)导入十一、二十一、二十二圆。[二十三圆](docs/n23/README.md)和[二十四圆](docs/n24/README.md)分别独立编译，共用标准题面。Python 标准库负责调度，二十四圆另用 Lean 工具链自带的 leanc 恢复证书。所有证明都以 Lean 源码复验，无需 plantri 或数值求解器。详见[验证指南](docs/verification.md)。

## 相关工作与平台

- [MinMax Arena](https://minmaxarena.com/) 的 [P87 · Equal discs covering a disc](https://minmaxarena.com/en/problems/circles-cover-disc) 可用于比较不同构型。竞技场公布的目标半径为 $R=1/r$，目标半径越大，对应本项目的覆盖半径越小。本项目从[十一圆](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n11-v1)和[二十一圆](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n21-v1)的九位小数坐标出发，重新求解两个方程组。[数据快照](third_party/minmax-p87.json)沿用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，可按[复算说明](docs/arena.md)核对每一个隔离盒分子和有理圆心。
- PiKaChu345 的 [Unit Disk Covering Benchmark](https://pikaaa345.github.io/disk-covering-benchmark/) 同时考查构型、全局最优性和最小多项式。两种平台与本仓库证明的关系见[引用说明](REFERENCES.md)。
- [PiKaChu345 的视频](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1642)介绍了构型枚举与筛选。[Yixuan Ma 的 Lean 项目](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d)已包含十一圆、二十一圆和二十二圆最优性证明。早期探索曾参考其坐标、接触关系和筛选方法。

[引用与数据来源](REFERENCES.md)列出历史文献、其他公开证明、坐标转换与第三方许可。本仓库从 `circles_on_circle` 的十一圆成果起步，保留原定理名称。

## 引用与许可

研究中使用本项目时，建议引用 **matrixfang**、仓库标题、实际使用的 Git 提交和定理名。可复制 [BibTeX 示例](REFERENCES.md#引用本仓库)。

原创 Lean 源码和脚本采用 MIT。原创研究文稿、图示和数据采用 CC BY 4.0。转载或改编图文时请保留署名、来源和许可链接，并说明改动。MinMax Arena 数据及历史第三方材料的署名见[许可范围](REFERENCES.md#许可范围)。
