# 21 个等半径闭圆盘覆盖闭单位圆盘的最小半径

[Optimal.lean](../../DiskCovering/N21/Optimal.lean) 的 `Cover21.optimum` 证明

```lean
IsLeast {r : ℝ | 0 ≤ r ∧ ∃ c : Layout 21, Covers c (r^2)} candidate
```

[Statement.lean](../../DiskCovering/N21/Statement.lean) 的 `Cover21.global21` 把圆心和距离展开为实坐标，同时给出

```text
0.262845072403584580653861950178999493509063772851358688245421
  < r₂₁ <
0.262845072403584580653861950178999493509063772851358688245422
```

竞争布局允许圆心重合、退化和任意不对称。未主张最优布局唯一。上界和下界使用同一实数，即 [Candidate21.lean](../../DiskCovering/N21/Exact/Candidate21.lean) 中 173 元方程组的隔离根第 92 项的平方根，编号从 0 开始。第 92 项自身是平方半径。由 `minimum_eq`，该半径也等于紧性证明得到的 `DiskCover.TwentyOne.R`。

<p align="center"><img src="../../assets/n21/layout.svg" width="480" alt="二十一圆覆盖，外圈十三盘，内部八盘，14 号盘位于横轴上"></p>

按[隔离盒中心](../../DiskCovering/N21/Exact/E21Input.lean)和[坐标定义](../../DiskCovering/N21/Exact/Coords21.lean)绘图。深色小点标出 13 个边界接触点和 14 个内部三圆接触点。14 号盘的圆心取 $(44/100,0)$，它不参与确定半径的 68 条活跃距离方程，但参与最终覆盖验证。

## 如何核对

- [证明与证书导读](proof.md)从严格改进的归约走到受力平衡与全局下界。
- [精确根](../../DiskCovering/N21/Exact/E21Root.lean)与[覆盖见证](../../DiskCovering/N21/Upper/Realized21.lean)给出可达到的上界。
- [公理清单](../../audits/N21.lean)和[重放命令](../verification.md)用于复验。候选坐标与证书版本见[引用说明](../../REFERENCES.md)。

## 跨规模复用

[Transfer.lean](../../DiskCovering/N21/Transfer.lean) 把结果封装为 `exact_bound` 与 `rational_bound`。对任意 n、任意落在单位盘内的半径 ρ>0 的测试子盘，若覆盖半径 r < 0.2628450724ρ，则至少 22 个圆心距测试子盘中心不超过 ρ+r。两个测试子盘共同使用时，[shared_budget](../../DiskCovering/N21/Transfer.lean) 将能同时服务两者的标签集上界计入总预算，允许共用标签。此模块依赖已证最优性，不参与 21 盘下界本身。
