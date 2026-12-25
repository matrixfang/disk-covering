# Disk Covering — 单位圆盘最优覆盖的 Lean 证明

给定正整数 $n$，用 $n$ 个等半径闭圆盘覆盖闭单位圆盘，求最小公共半径 $r_n$。本仓库按圆盘数量整理构型、全局最优性证明和可重放的 Lean 证书。

## 相关平台

- [MinMax Arena](https://minmaxarena.com/) 的 [P87 · Equal discs covering a disc](https://minmaxarena.com/en/problems/circles-cover-disc) 可用于比较不同构型。竞技场公布的目标半径为 $R=1/r$，分数越大，对应本项目的覆盖半径越小。可直接查看[十一圆子题](https://minmaxarena.com/en/problems/circles-cover-disc/p87-n11-v1)。
- PiKaChu345 的 [Unit Disk Covering Benchmark](https://pikaaa345.github.io/disk-covering-benchmark/) 同时考查构型、全局最优性和最小多项式。两种平台与本仓库证明的关系见[引用说明](REFERENCES.md)。

## 当前结果 · 十一圆

**用 11 个等半径闭圆盘覆盖闭单位圆盘，最小半径约为 0.37998385311983868972。** 圆心可以取平面上任意点，可以重合。[全局定理 `global11`](Proof/ElevenStatement.lean) 同时断言最小值可达到、任何更小半径均不可行，并给出严格区间

```text
0.379983853119838689722261606136093214308718956152215317016388
    < r₁₁ <
0.379983853119838689722261606136093214308718956152215317016389
```

[精确值](Proof/ElevenOptimal.lean) 为 √(z₅₆)，其中 z 是 [110 元方程组](Proof/E11Input.lean) 在指定闭盒内的唯一实根，下标从 0 开始。证明对竞争布局没有对称性假设。根的唯一性限于这个盒子，最优布局的全局唯一性未证。

<p align="center"><img src="layout.svg" width="480" alt="十一圆覆盖示意图，2 和 6 为内盘，其余九盘覆盖边界"></p>

图按[隔离盒中心](Proof/E11Input.lean)和 [centers11](Proof/E11Frame.lean) 绘制。深色小点标出 9 个边界接触点和 9 个内部三圆接触点。图中编号与精确见证一致。

## 问题从哪里来

20 世纪之交，集市上流行过一种游戏。玩家要用五个一样大的圆片盖住布上画的圆，圆片一旦放下就不能挪动。去掉落子顺序的限制，允许事先安排所有圆心，就得到一个几何优化问题。给定圆片数，要把每片做到多小，才能连目标圆盘的边界和内部一起盖住？这段历史见 [Gábor Fejes Tóth（2005），第 361 页](https://library.slmath.org/books/Book52/files/18fejes.pdf#page=1)。

**为什么研究第 11 个圆盘？** 对 8、9、10 个圆盘，都可以把一个放在正中央，其余均匀排成一圈，达到最优。把同一公式延伸到 11 个圆盘，得到的半径约为 0.381966。Melissen 和 Schuur 找到了更好的排法，推翻了这条外推规律。上图把两片放在内部、九片放在外圈。要证明它最优，还须排除所有半径更小的排法，包括完全不对称的排法。[历史文献与公式换算](REFERENCES.md#历史文献)

[PiKaChu345 的视频](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1642)介绍了如何从大量候选构型中筛选可能的最优解。[Unit Disk Covering Benchmark 的十一圆题面](https://pikaaa345.github.io/disk-covering-benchmark/n11.zh.html)还要求列出最优半径的最小多项式并证明其不可约。本仓库证明了覆盖和全局最优性，采用隔离方程组根的方式给出精确值，未完成该基准的最小多项式部分。

[Yixuan Ma 的 Lean 形式化](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11)已给出十一圆的全局最优性证明。本项目以其公开的 11 对圆心坐标验证有理上界，并用作求根初值。[引用说明](REFERENCES.md)记录了坐标转换、固定版本和许可。

## 重放证明

在安装了 Lean 工具链管理器 elan、Git 和 POSIX shell 的环境中，从仓库根目录运行

```sh
lake exe cache get
./verify.sh
```

首次获取依赖需要联网。[版本配置](lakefile.toml) 固定 Mathlib 的提交，[工具链](lean-toolchain) 固定 Lean 4.36.0。本仓库从 `circles_on_circle` 项目的十一圆精确证明导出，包含全部 317 个证明模块和生成的 Lean 证书。验证无需 Python、数值求解器或 plantri。

[verify.sh](verify.sh) 构建 `ElevenProof`，再执行 [Audit.lean](Audit.lean)，逐项检查 780 份公理报告。成功时末尾显示

```text
'global11' depends on axioms: [propext, Classical.choice, Quot.sound]
780 axiom reports verified
```

只想核对最终命题时，可在构建后运行 `lake env lean Proof/ElevenStatement.lean`。本地证明不使用 `sorry`、自定义公理或 `native_decide`。

## 阅读路线

| 要核对的问题 | 证明入口 |
| --- | --- |
| 覆盖的量词、距离和半径区间是什么？ | [global11](Proof/ElevenStatement.lean) |
| 为什么只需研究九外两内的一张图？ | [归约说明](REDUCTION.md) · [49 → 7 → 1](Proof/ElevenPreserved.lean) |
| 为什么候选确实覆盖整个闭盘？ | [根的存在与唯一性](Proof/E11Root.lean) · [几何见证](Proof/E11Cover.lean) · [覆盖充分性](Proof/ElevenTarget.lean) |
| 如何排除严格改进？ | [数学证明](PROOF.md) · [角度定位](Proof/ElevenZoneTree.lean) · [受力平衡](Proof/ElevenStress.lean) |
| 如何检查枚举树和投影表？ | [证书阅读指南](GUIDE.md) · [投影模板](Proof/ProjectionLeaf.lean) |
