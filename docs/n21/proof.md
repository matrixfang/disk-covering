# 二十一圆的全局最优性证明

1. [E21Input.lean](../../DiskCovering/N21/Exact/E21Input.lean) 定义 173 元方程组和隔离盒。[Coords21.lean](../../DiskCovering/N21/Exact/Coords21.lean) 给出坐标对应关系。边界交点 (0,10) 固定于 (1,0)。14 号盘有余量，不参加决定半径的 68 条活跃距离方程。`Cover21.realized` 仍对全部 21 盘和整个闭单位盘证明覆盖。候选坐标的来源与独立核验范围见 [引用说明](../../REFERENCES.md)。
2. 假定有严格改进。有限覆盖见证、外圈弧长及中心子盘的六盘下界把外圈长度限制到 12、13、14。从空面集出发，Lean 核验动态选边、每个可用第三点、首次出现的换标、剪枝条件与子树引用。B=14 和 B=12 均无幸存叶。[Last13.lean](../../DiskCovering/N21/Classification/Last13.lean) 证明存在严格改进就会有一个指定的 27 面见证。生成时没有要求最后只剩一种构型。
3. [ZoneResult.lean](../../DiskCovering/N21/Lower/ZoneResult.lean) 汇总 85 次单侧投影（见 `ZonePart0..3.lean`）得到 24 个角差界。[Rival21.lean](../../DiskCovering/N21/Lower/Rival21.lean) 旋转对齐后给出边界点位移平方 ≤ 1/400，并将 13 个边界点与 14 个活跃面点分别放进竞争布局的同一坐标系。每个面点的三条距离共用一个见证。这里不需要竞争布局的面点真的达到最大距离。
4. 记参考杆向量为 a，竞争向量为 b，位移为 Δ=b−a，令 u=−2a·Δ。严格缩短推出 u>‖Δ‖²。单位圆上相应的量 v 正好等于边界点位移平方。[Balance21.lean](../../DiskCovering/N21/Lower/Balance21.lean) 只用根方程第 81 至 172 行与固定点位移为零，经稀疏双线性多项式反射得到 Σwu = Σλv = B。令 Q=Σw‖Δ‖²，则 Q<B。
5. [BlockBound.lean](../../DiskCovering/N21/Lower/BlockBound.lean) 核验 2×2 块的误差和对角余量。[QuadraticElimination.lean](../../DiskCovering/Optimization/QuadraticElimination.lean) 与 [Stiff21.lean](../../DiskCovering/N21/Lower/Stiff21.lean) 以整数稀疏二次型 $LDL^T$ 消元反射一次核验 92 步消元，把 68 个杆块及 12 个边界块合并，得到

   ```text
   (111/100) B ≤ Q + 3 Σw u² + 8 Σλ v².
   ```

6. [Weights21.lean](../../DiskCovering/N21/Lower/Weights21.lean) 从根盒给出 w≥1/200、λ≥0、Σλ≤59914/1000000。因此 Σλ≤12w 对每根杆成立，进而 u≤12/400。右端严格小于 (1 + 3×12/400 + 8/400)B = (111/100)B。[FiniteStress.lean](../../DiskCovering/Optimization/FiniteStress.lean) 证明任意有限指标集的这一矛盾。[Optimal.lean](../../DiskCovering/N21/Optimal.lean) 由此排除全部严格改进，并与上界合并。

## 如何核对 Sieve IV 的枚举

设 $B$ 为外圈圆盘数。每个父状态选一条必须补面的有向边，列出可能成为第三顶点的所有标签。[FastDag.lean](../../DiskCovering/N21/Classification/FastDag.lean) 与 [Piece.lean](../../DiskCovering/N21/Classification/Piece.lean) 按固定顺序逐项检查证书。零值要求递归检查子状态，非零值必须给出排除该孩子的证明。漏掉一个候选会导致长度或对应关系检查失败。搜索时用来选择下一条边的启发式不参与正确性论证。

| 外圈数 | 证明入口 | 检查结果 |
| --- | --- | --- |
| 12 | [Exclude12](../../DiskCovering/N21/Classification/Exclude12.lean) | 无严格改进 |
| 13 | [Last13](../../DiskCovering/N21/Classification/Last13.lean) | 保留一张有 27 个面的图，交给连续下界 |
| 14 | [Exclude14](../../DiskCovering/N21/Classification/Exclude14.lean) | 无严格改进 |

“保留一张图”指严格改进若存在，就有该图的见证。它不意味着所有最优构型都同构。分支数据见[分类证书](../../DiskCovering/N21/Classification/Tables/)，角差收紧数据见[下界证书](../../DiskCovering/N21/Lower/Tables/)。

## 从数值到精确值

[精确覆盖见证](../../DiskCovering/N21/Upper/Realized21.lean)直接在 [从竞技场坐标求根](../arena.md) 得到的精确根构型（配合第 14 号盘的有理圆心 $(44/100,0)$）上验证闭单位盘覆盖。最终方程组含 92 个坐标变量、1 个平方半径、68 个距离乘子和 12 个径向乘子。它由 68 条等距条件、12 条单位圆条件、乘子归一化以及 92 条平衡方程组成。根盒使用最大范数半径 $10^{-65}$。[压缩映射证明](../../DiskCovering/N21/Exact/E21Root.lean)只在这个盒中给出唯一根。最后的[坐标定理](../../DiskCovering/N21/Statement.lean)对任意竞争圆心量化。

[返回案例](README.md) · [验证指南](../verification.md)
