# 从 MinMax Arena 坐标复算两个候选

[数据快照](../third_party/minmax-p87.json)保留了 [MinMax Arena P87](https://minmaxarena.com/en/problems/circles-cover-disc) 的两组九位小数输入。历史构型分别归于 Hans Melissen 和 Jeremy Tan。数据许可为 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)，详见[来源、版本和改动说明](../REFERENCES.md)。

二十二圆由三角式生成九位小数输入，见[构型及复算](n22/README.md#p87-九位小数构型)。下面的求根步骤仅适用于十一圆和二十一圆。

## 两种检查

在仓库根目录运行。数值复算使用 Python 3.12、NumPy 2.5.5 和 python-flint 0.9.0，读取仓库内文件即可。使用已装好这些依赖的解释器。

```sh
python3 scripts/arena_roots.py
```

默认只读。预期核对结果如下。

| n | 边界两圆点 | 内部三圆点 | 活跃圆心 | 与隔离盒一致的整数分子 |
| --- | ---: | ---: | ---: | ---: |
| 11 | 9 | 9 | 11 | 110 / 110 |
| 21 | 13 | 14 | 20 | 173 / 173 |

加上 `--write` 可重新生成 [11 盘](../DiskCovering/N11/Upper/RationalBound.lean)的有理圆心表（该有理上界由 Lean 的 [Rational.check_iff](../DiskCovering/Certificates/Rational.lean) 验证）；21 盘已直接用隔离盒精确根在 [Realized21](../DiskCovering/N21/Upper/Realized21.lean) 中验证覆盖，无需单独维护有理数暴力枚举表，脚本会核对全部 173 个隔离盒分子与 [Slack21](../DiskCovering/N21/Upper/Slack21.lean) / [Coords21](../DiskCovering/N21/Exact/Coords21.lean) 中的第 14 号圆心 $(44/100,0)$。

```sh
./scripts/verify.sh
```

这一步独立于 Python。它核验根在指定盒内存在且唯一、覆盖成立和全局最优性，并检查公理依赖。数值迭代的残差仅用于发现复算错误。精确结果以 [Lean 定理及其审计](verification.md)为准。

## 从输入到隔离盒

1. [复算脚本](../scripts/arena_roots.py)从每个坐标减去 1。下列排列按 Lean 圆心编号列出对应的 Arena `placements` 下标，均从 0 开始。

   - 11 盘用 `7, 10, 1, 2, 9, 3, 0, 6, 4, 8, 5`。
   - 21 盘用 `8, 17, 14, 16, 12, 20, 10, 13, 15, 18, 9, 3, 2, 5, 7, 6, 1, 0, 4, 11, 19`。

2. 枚举两圆心的垂直平分线与单位圆的交点，以及非共线三圆心在盘内的外心。保留距离与输入半径相差小于 $10^{-8}$、且与最近圆心距离相差小于 $10^{-10}$ 的候选。将得到的标签集合与 [110 元](../DiskCovering/N11/Exact/Input.lean)及 [173 元](../DiskCovering/N21/Exact/E21Input.lean)方程组的等距约束逐组核对。
3. 将固定的边界接触点旋至 $(1,0)$。以初始圆心、交点和半径平方确定几何变量，再通过最小二乘求平衡乘子初值。使用 150 位十进制工作精度做 8 次 Newton 迭代，要求每个方程的残差绝对值小于 $10^{-110}$。
4. 将全部变量乘 $10^{88}$ 后取最近整数，逐项与 Lean 的 `numerator` 比较。这是首次用到已存分子。两个案例的所有整数均一致，因此沿用原来的隔离盒和相应根证书。将活跃圆心从盒中心再舍入到小数点后 24 位，写成约分后的有理数。

## 21 盘的 14 号圆心

Arena 下标 7 的圆心参与初始接触检测，但没有进入任何活跃点。求根后仍需给它选择位置，才能覆盖整个盘。取 [Slack21](../DiskCovering/N21/Upper/Slack21.lean) 中涉及该盘的五个辅助点，在横轴百分位网格上找距这五点均小于 0.2628 的最右位置，得到 $(44/100,0)$。这一阈值只用于选择有余量的坐标。Lean 再用实际的平方半径验证五条不等式及[完整覆盖](../DiskCovering/N21/Upper/Realized21.lean)。
