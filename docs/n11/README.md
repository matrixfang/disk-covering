# 十一圆的全局最优性

**用 11 个等半径闭圆盘覆盖闭单位圆盘，最小半径约为 0.37998385311983868972。** 圆心可以取平面上任意点，可以重合。[全局定理 `global11`](../../DiskCovering/N11/Statement.lean) 同时断言最小值可达到、任何更小半径均不可行，并给出严格区间

```text
0.379983853119838689722261606136093214308718956152215317016388
    < r₁₁ <
0.379983853119838689722261606136093214308718956152215317016389
```

[精确值](../../DiskCovering/N11/Optimal.lean) 为 √(z₅₆)，其中 z 是 [110 元方程组](../../DiskCovering/N11/Exact/Input.lean) 在指定闭盒内的唯一实根，下标从 0 开始。[Statement.lean](../../DiskCovering/N11/Statement.lean) 还同步提供 `global11_metric`、显式覆盖构造 `covering_construction11`、通用下界 `lower_bound11`、Arena $(1,1)$ 容器形式 `global11_arena` 以及 11 个单位闭圆盘最大被覆盖半径 $R_{11}=1/r_{11}$ 的 `global11_max_disc`（`2.631690772619808205521501159505696105167116847823853445969749` 与末位 `+1` 之间）。证明对竞争布局没有对称性假设。根的唯一性限于这个盒子，最优布局的全局唯一性未证。

<p align="center"><img src="../../assets/n11/layout.svg" width="480" alt="十一圆覆盖示意图，2 和 6 为内盘，其余九盘覆盖边界"></p>

图按[隔离盒中心](../../DiskCovering/N11/Exact/Input.lean)和 [centers11](../../DiskCovering/N11/Exact/Frame.lean) 绘制。深色小点标出 9 个边界接触点和 9 个内部三圆接触点。图中编号与精确见证一致。

## 阅读路线

| 要核对的问题 | 证明入口 |
| --- | --- |
| 覆盖的量词、距离和半径区间是什么？ | [global11](../../DiskCovering/N11/Statement.lean) |
| 为什么只需研究九外两内的一张图？ | [归约说明](reduction.md) · [49 → 7 → 1](../../DiskCovering/N11/Classification/Preserved.lean) |
| 为什么候选确实覆盖整个闭盘？ | [根的存在与唯一性](../../DiskCovering/N11/Exact/Root.lean) · [几何见证](../../DiskCovering/N11/Upper/Cover.lean) · [覆盖充分性](../../DiskCovering/N11/Classification/Target.lean) |
| 如何排除严格改进？ | [数学证明](proof.md) · [角度定位](../../DiskCovering/N11/Lower/ZoneTree.lean) · [受力平衡](../../DiskCovering/N11/Lower/Stress.lean) |
| 如何检查枚举树和投影表？ | [证书阅读指南](certificates.md) · [投影模板](../../DiskCovering/N11/Classification/ProjectionLeaf.lean) |

[验证指南](../verification.md) · [坐标来源与相关工作](../../REFERENCES.md)
