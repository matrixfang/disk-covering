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

[十一圆子题](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n11-v1)沿用 P87 的提交约定。编辑器把单位目标圆盘的圆心放在 $(1,1)$，要求各圆心互异且位于目标盘内。将每个圆心平移 $(-1,-1)$ 即可与本项目的坐标对照。[global11](DiskCovering/N11/Statement.lean) 对平面上任意十一圆心成立，允许重合。此处引用竞技场供比较构型和计分方式，证明数据来源见下文 Yixuan Ma 一节。

## PiKaChu345 的视频与公开基准

- **PiKaChu345**，[《透过圆盘覆盖问题看四代AI模型的发展与局限》](https://www.bilibili.com/video/BV1pjkQzrES5/)，哔哩哔哩，BV1pjkQzrES5。参见 [27:22](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1642) 和 [27:43](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1663) 附近关于十一圆构型规模及筛选判据的介绍。视频为本项目研究构型筛选提供了思路。仓库里 49 → 7 → 1 的具体归约见 [Preserved.lean](DiskCovering/N11/Classification/Preserved.lean)。
- **pikaaa345**，[*Unit Disk Covering Benchmark*](https://github.com/pikaaa345/disk-covering-benchmark)。见[项目说明](https://pikaaa345.github.io/disk-covering-benchmark/about.html)、[十一圆中文题面](https://pikaaa345.github.io/disk-covering-benchmark/n11.zh.html)和[机器可读条目](https://pikaaa345.github.io/disk-covering-benchmark/problems/n11.json)。基准将构型、连续覆盖、全局最优性和最小多项式纳入同一道题。公开答案指纹只用于比对答案数据。本仓库的 [global11](DiskCovering/N11/Statement.lean) 不依赖指纹或排行榜，也没有断言任何一元多项式不可约。

## Yixuan Ma 的形式化与坐标数据

**Yixuan Ma (2026).** [*disk-covering-lean: Optimal Coverings of the Unit Disk Formalized in Lean 4*](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d), v1.1.0. 作者、题名和版本依照上游 [CITATION.cff](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/CITATION.cff)。上游已给出包括十一圆在内的最优性形式化，可对照其 [N11 证明](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11)和[分类方法](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11/Lower/Classification)。

- 固定提交为 `88645cdcbf05f58dde6e8ec48b9a3a8817c8769d`。[原始 n11.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n11.json) 的本地副本 SHA-256 为 `9f71e3f9b62922c78a42a2572ffc39ac9879e5ca4c122331d9f9de3f369d5eb4`。
- [RationalBound.lean](DiskCovering/N11/Upper/RationalBound.lean) 按原顺序将 11 对 `centers[i].x.decimal` 和 `centers[i].y.decimal` 转成约分后的有理数。全部 22 项已逐项核对。数据沿用上游 [Apache-2.0 许可](third_party/disk-covering-lean-LICENSE)，该文件仅适用于相应的第三方材料。
- 本项目对这些有理坐标取半径 0.37998385311983868974，用 [Rational.check_iff](DiskCovering/Certificates/Rational.lean) 验证覆盖。此半径留有舍入余量。
- 上述布局还用于数值求根的初值。按精确见证的圆心编号 0 至 10，依次取原编号 `4, 1, 0, 6, 3, 5, 2, 8, 7, 9, 10`，再将各点绕原点旋转 π。迭代所得近似值用于构造隔离盒。精确最优见证由 [110 元方程组](DiskCovering/N11/Exact/Input.lean) 的盒内根构造，坐标编号和朝向见 [Frame.lean](DiskCovering/N11/Exact/Frame.lean)。本仓库未导入上游 Lean 库或将其最优性结论作为前提。

## 二十一圆的坐标与证书

- Yixuan Ma, [*disk-covering-lean* 的 N21 形式化](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N21)。版本、作者与许可同上。[n21.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n21.json) 的本地原件 SHA-256 为 `2d72306389ed5bff3b14e65543f5db093c789e7f18d2a1fe34e7e21e9ea93493`。
- [Upper21.lean](DiskCovering/N21/Upper/Upper21.lean) 按原编号将 21 对小数坐标转为有理数，42 项均与原文件逐项核对。原始数据和接触关系用于寻找候选。[精确根](DiskCovering/N21/Exact/E21Root.lean)、[覆盖](DiskCovering/N21/Upper/Realized21.lean)及[最优性](DiskCovering/N21/Optimal.lean)在本仓库内验证。原始材料沿用[第三方许可](third_party/disk-covering-lean-LICENSE)。
- 本项目合入的是 `circles_on_circle` 中的 Sieve IV 定稿。原始源码包 `Cover21-IV.zip` 的 SHA-256 为 `3ac1fa3822c101e6c526d04f411e9ab71fe1b0e7b182b11d97bb437086bd7a32`。388 个模块中复用已有 57 个，新增 331 个，按目录重写导入路径。全部证明正文与原包一致。此校验值对应合入前的 ZIP，重放无需下载它。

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

引用时请注明仓库标题 *Disk Covering — 单位圆盘最优覆盖的 Lean 证明*、所用 Git 提交的永久链接，以及 [global11](DiskCovering/N11/Statement.lean) 或所用定理的名称。使用上面的舍入坐标时请同时引用 Ma 的软件与数据。
