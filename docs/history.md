# 从五圆游戏到十一圆覆盖

20 世纪之交，集市上流行过一种游戏。玩家要用五个一样大的圆片盖住布上画的圆，圆片一旦放下就不能挪动。去掉落子顺序的限制，允许事先安排所有圆心，就得到一个几何优化问题。给定圆片数，要把每片做到多小，才能连目标圆盘的边界和内部一起盖住？这段历史见 [Gábor Fejes Tóth（2005），第 361 页](https://library.slmath.org/books/Book52/files/18fejes.pdf#page=1)。

**为什么研究第 11 个圆盘？** 对 8、9、10 个圆盘，都可以把一个放在正中央，其余均匀排成一圈，达到最优。把同一公式延伸到 11 个圆盘，得到的半径约为 0.381966。Melissen 和 Schuur 找到了更好的排法，推翻了这条外推规律。[本仓库的十一圆构型](n11/README.md)把两片放在内部、九片放在外圈。要证明它最优，还须排除所有半径更小的排法，包括完全不对称的排法。[历史文献与公式换算](../REFERENCES.md#历史文献)

[PiKaChu345 的视频](https://www.bilibili.com/video/BV1pjkQzrES5/?t=1642)介绍了如何从大量候选构型中筛选可能的最优解。[Unit Disk Covering Benchmark 的十一圆题面](https://pikaaa345.github.io/disk-covering-benchmark/n11.zh.html)还要求列出最优半径的最小多项式并证明其不可约。本仓库证明了覆盖和全局最优性，采用隔离方程组根的方式给出精确值，未完成该基准的最小多项式部分。

[Yixuan Ma 的 Lean 形式化](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11)已给出十一圆的全局最优性证明。早期探索用过 Ma 的坐标。当前版本从 MinMax Arena 的九位小数构型[重新求根](arena.md)，再生成有理上界。[引用说明](../REFERENCES.md)记录了坐标转换、固定版本和许可。
