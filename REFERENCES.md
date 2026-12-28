# 引用与数据来源

## 历史文献

Gábor Fejes Tóth (2005). [*Thinnest Covering of a Circle by Eight, Nine, or Ten Congruent Circles*](https://library.slmath.org/books/Book52/files/18fejes.pdf). In *Combinatorial and Computational Geometry*, MSRI Publications 52, pp. 361–376。第 361 页回顾五圆游戏、Neville 1915 年的猜想、Bezdek 对五圆与六圆的工作，以及 Melissen 和 Schuur 给出的十一圆反例。这里的历史叙述依据该文引言，游戏是五圆问题的一条历史线索。

论文把小圆盘半径固定为 1，求能覆盖的最大目标半径，记为 $R_n$。将整幅图按 $1/R_n$ 缩放，就得到本仓库的单位目标圆盘，故 $r_n=1/R_n$。论文证明

$$
r_n=\frac{1}{1+2\cos(2\pi/(n-1))},\qquad n=8,9,10.
$$

把 11 代入右侧得到 $(3-\sqrt{5})/2\approx 0.381966$。仅凭本仓库的[有理上界](DiskCovering/N11/Upper/RationalBound.lean)就能看出这个数过大。要证明更小的候选半径已经无法改进，还需[全局下界](DiskCovering/N11/Lower/Continuous.lean)。

## MinMax Arena 竞技场

[MinMax Arena](https://minmaxarena.com/) 的 [P87 · Equal discs covering a disc](https://minmaxarena.com/en/problems/circles-cover-disc) 以单位半径的小圆盘能覆盖的目标圆盘半径 $R$ 计分。若一个构型的得分为 $R$，等比缩放后便得到 $r_n \le 1/R$。要证明等号成立，还需排除所有半径小于 $1/R$ 的覆盖。

**MinMax Arena, *Equal discs covering a disc*, P87**，[数据集](https://minmaxarena.com/data/circles-cover-disc.json)，`generatedAt` 为 `2026-12-26T02:22:34.581Z`，许可为 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。[本地节选](third_party/minmax-p87.json)仅保留两个实例的标识、完整 `answer` 和来源元数据，并附下载原文件的 SHA-256。在线文件会更新。

| 实例 | 数据集所列历史构型 | 输入半径 | Lean 覆盖上界与见证 |
| --- | --- | --- | --- |
| [p87-n11-v1](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n11-v1) | Hans Melissen，1997 | 0.379983854 | [0.37998385311983868974](DiskCovering/N11/Upper/RationalBound.lean) |
| [p87-n21-v1](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n21-v1) | Jeremy Tan，2018 | 0.262845073 | [精确根覆盖见证 Realized21](DiskCovering/N21/Upper/Realized21.lean) |

构型署名依据数据集的 `knownBest.source` 及 Erich Friedman 汇编的 [*Circles Covering Circles*](https://erich-friedman.github.io/packing/circovcir/)。这些署名指历史构型。九位小数的具体坐标取自 MinMax Arena，两个实例的 `holder` 均为空。

**改动说明**　将圆心平移 $(-1,-1)$，重排、旋转，重新计算接触点和方程组根，再生成有理圆心。二十一圆另调整非活跃盘的位置。详见[复算步骤](docs/arena.md)。平台编辑器要求圆心互异且位于目标盘内，本仓库三个 Lean 全局定理允许任意平面圆心，包括重合圆心。平台分数和状态均不作为证明前提。

### 二十二圆的构型与输入

[MinMax Arena · p87-n22-v1](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n22-v1) 与 Erich Friedman 的 [*Circles Covering Circles*](https://erich-friedman.github.io/packing/circovcir/) 将二十二圆构型归于 **Jeremy Tan（2018）**。竞技场上「空投」的成绩 3.94864456 可作显示精度下的比较。这里不主张首创构型或刷新纪录。

[九位小数输入](docs/n22/p87-n22-v1.json)由 matrixfang 根据[三角式](docs/n22/README.md)旋转、平移和舍入生成，采用 CC BY 4.0。未复制参赛者坐标。题页用于核对输入格式和计分方式。上面的双实例快照只用于十一圆和二十一圆。

## PiKaChu345 的视频与公开基准

- **PiKaChu345**，[《透过圆盘覆盖问题看四代AI模型的发展与局限》](https://www.bilibili.com/video/BV1pjkQzrES5/)，哔哩哔哩，BV1pjkQzrES5。参见 [27:22](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1642) 和 [27:43](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1663) 附近关于十一圆构型规模及筛选判据的介绍。视频为本项目研究构型筛选提供了思路。仓库里 49 → 7 → 1 的具体归约见 [Preserved.lean](DiskCovering/N11/Classification/Preserved.lean)。
- **pikaaa345**，[*Unit Disk Covering Benchmark*](https://github.com/pikaaa345/disk-covering-benchmark)。见[项目说明](https://pikaaa345.github.io/disk-covering-benchmark/about.html)、[十一圆中文题面](https://pikaaa345.github.io/disk-covering-benchmark/n11.zh.html)和[机器可读条目](https://pikaaa345.github.io/disk-covering-benchmark/problems/n11.json)。基准将构型、连续覆盖、全局最优性和最小多项式纳入同一道题。公开答案指纹只用于比对答案数据。本仓库的 [global11](DiskCovering/N11/Statement.lean) 不依赖指纹或排行榜，也没有断言任何一元多项式不可约。

## Yixuan Ma 的形式化与早期研究输入

**Yixuan Ma (2026).** [*disk-covering-lean: Optimal Coverings of the Unit Disk Formalized in Lean 4*](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d), v1.1.0. 作者、题名和版本依照上游 [CITATION.cff](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/CITATION.cff)。上游已给出包括十一圆在内的最优性形式化，可对照其 [N11 证明](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11)和[分类方法](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11/Lower/Classification)。

本项目早期版本使用了 Ma 的 [n11.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n11.json) 和 [n21.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n21.json) 作为有理覆盖输入和求根初值，也参考了其[二十一圆形式化](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N21)的接触与筛选思路。探索阶段的预算估计曾采用 [ResourcePairs.lean](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N21/Lower/Classification/ResourcePairs.lean) 的斜率和截距。历史版本中的相应材料保留 [Apache-2.0 许可](third_party/disk-covering-lean-LICENSE)。

十一圆和二十一圆当前版本沿用已建立的方程组和证明结构，从 MinMax Arena 的输入重新计算数值解。复算不读取 Ma 的数据文件，Lean 不导入其库，也不假设其最优性定理。复现相同的根不构成独立发现原构型的主张。

二十二圆已有 Ma 的 [`DiskCovering.N22.optimalRadius_22`](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N22/Completion.lean)。研究剩余构型时也参考了其[标量排除方法](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N22/Lower/Residual/ActualScalarExclusion.lean#L218)。本仓库用[精确扇区覆盖](DiskCovering/N22/Upper/Exact22.lean)、[直接几何归约](docs/n22/proof.md)和[等号刚性](DiskCovering/N22/Lower/Rigid22.lean)证明最优性和唯一性，不导入上游定理或坐标文件。

## 二十一圆证书版本

最初合入的 Sieve IV 源码包 `Cover21-IV.zip` 的 SHA-256 为 `3ac1fa3822c101e6c526d04f411e9ab71fe1b0e7b182b11d97bb437086bd7a32`。合入时 388 个模块中复用了 57 个，新增 331 个。此后更新了有理上界、14 号圆心及其[覆盖不等式](DiskCovering/N21/Upper/Slack21.lean)。重放只需当前仓库。

## 十一圆的相关工作

以下列出同一问题的其他公开证明项目，便于比较证明路线。本仓库未重放这些外部项目，也不主张首次解决十一圆问题。

- Y. Zhang and Z. Zhou (VonEquinox), [*DiskCoveringSolve*](https://github.com/VonEquinox/DiskCoveringSolve), 2026。参见其 [cover11](https://github.com/VonEquinox/DiskCoveringSolve/tree/main/cover11) 的计算机辅助证明与证书。
- Liyang1145, [*DiskCoveringProofs*](https://github.com/Liyang1145/DiskCoveringProofs), 2026。该项目也收录十一圆证明。相关工作目录可参照 Ma 的[报告及参考文献](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/docs/report.tex#L484-L509)。

## 图编号与验证工具

Gunnar Brinkmann, Heidi Van den Camp and Brendan McKay, [*plantri* 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/)。本项目使用 `plantri -P -c2m2 -a 11` 的输出作目录对照，从 1 开始计行。第 25059 行是

```text
11 bcd,aec,abefgd,acgh,bfc,ceig,cfijkhd,dgk,fjg,gik,gjh
```

[Target.lean](DiskCovering/N11/Classification/Target.lean) 在 `targetRow` 中直接给出上述编码，并证明 `legal` 与 `sound`。[Preserved.lean](DiskCovering/N11/Classification/Preserved.lean) 的归约通过 Lean 的分支证明完成，重放不调用 plantri，也无需相信目录完备。

验证使用 [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) 和 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。版本见 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json)。

## 引用本仓库

建议在论文或研究报告中注明实际使用的 Git 提交及定理名。[CITATION.cff](CITATION.cff) 提供软件引用元数据。以下示例指向收录三个案例且通过 Lean 审计的证明版本。引用其他版本时，请将提交号、链接和年份换成相应版本的信息。

> matrixfang (2026). *Disk Covering — 单位圆盘最优覆盖的 Lean 证明* [Lean 4 软件与形式化证明]. GitHub, [226875d](https://github.com/matrixfang/disk-covering/tree/226875d1996be7dd32088246b107d7f32a729864). 定理 [global11](DiskCovering/N11/Statement.lean)、[Cover21.global21](DiskCovering/N21/Statement.lean)、[Cover22.global22](DiskCovering/N22/Statement.lean) 与 [DiskCovering.N22.unique](DiskCovering/N22/Statement.lean)。

```bibtex
@misc{matrixfang2026diskcovering,
  author = {{matrixfang}},
  title  = {{Disk Covering} — 单位圆盘最优覆盖的 {Lean} 证明},
  year   = {2026},
  url    = {https://github.com/matrixfang/disk-covering/tree/226875d1996be7dd32088246b107d7f32a729864},
  note   = {Lean 4, commit 226875d, theorems global11, Cover21.global21, Cover22.global22 and DiskCovering.N22.unique}
}
```

## 许可范围

© 2026 matrixfang。按材料类型适用以下许可。上面的学术引用格式是建议，使用 MIT 代码无需额外承诺论文引用。

| 材料 | 适用许可与署名 |
| --- | --- |
| 原创 Lean 证明源码、审计源码和脚本，包括 `DiskCovering.lean`、`DiskCovering/`、`audits/`、`scripts/` | [MIT](LICENSE)。分发软件副本或实质性部分时保留版权与许可声明。 |
| 原创研究文稿、证明讲解、图示与数据，包括 README、路线图、`docs/`、`assets/` | [CC BY 4.0](LICENSE-CC-BY-4.0.txt)。分享时注明 matrixfang、作品来源和许可，标明所作修改并保留已有改动说明。 |
| [MinMax Arena 数据节选](third_party/minmax-p87.json)及其在圆心表和图示中的改编 | 原数据采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。复用这些数据时保留 [P87 来源、时间戳、历史构型署名与改动说明](#minmax-arena-竞技场)。代码中的数据也保留相应署名。 |
| 早期提交中取自 Yixuan Ma 的材料 | 继续适用 [Apache-2.0](third_party/disk-covering-lean-LICENSE)。详见[早期研究输入](#yixuan-ma-的形式化与早期研究输入)。 |

转载二十一圆图示时可参考以下署名，若有改动请补充说明。

> 图示 © 2026 [matrixfang](https://github.com/matrixfang/disk-covering)，[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。历史构型由 Jeremy Tan 于 2018 年发现，Erich Friedman 收录。坐标源自 [MinMax Arena P87](https://minmaxarena.com/data/circles-cover-disc.json)（2026-12-26T02:22:34.581Z，CC BY 4.0），经平移、重排、旋转、重新求根和调整非活跃圆心后绘制。
