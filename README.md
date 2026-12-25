# Eleven-disk covering in Lean 4

**用 11 个等半径闭圆盘覆盖闭单位圆盘，最小半径约为 0.37998385311983868972。** 圆心可以取平面上任意点，可以重合。[全局定理 `global11`](Proof/ElevenStatement.lean) 同时断言最小值可达到、任何更小半径均不可行，并给出严格区间

```text
0.379983853119838689722261606136093214308718956152215317016388
    < r₁₁ <
0.379983853119838689722261606136093214308718956152215317016389
```

[精确值](Proof/ElevenOptimal.lean) 为 √(z₅₆)，其中 z 是 [110 元方程组](Proof/E11Input.lean) 在指定闭盒内的唯一实根，下标从 0 开始。证明对竞争布局没有对称性假设。根的唯一性限于这个盒子，最优布局的全局唯一性未证。

<p align="center"><img src="layout.svg" width="480" alt="十一圆覆盖示意图，2 和 6 为内盘，其余九盘覆盖边界"></p>

图按[隔离盒中心](Proof/E11Input.lean)和 [centers11](Proof/E11Frame.lean) 绘制。深色小点标出 9 个边界接触点和 9 个内部三圆接触点。图中编号与精确见证一致。

## 重放证明

在安装了 Lean 工具链管理器 elan、Git 和 POSIX shell 的环境中，从仓库根目录运行

```sh
lake exe cache get
./verify.sh
```

首次获取依赖需要联网。[版本配置](lakefile.toml) 固定 Mathlib 的提交，[工具链](lean-toolchain) 固定 Lean 4.36.0。仓库包含全部 317 个证明模块和生成的 Lean 证书。验证无需 Python、数值求解器或 plantri。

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

## 来源与致谢

本仓库从 `circles_on_circle` 项目的十一圆精确证明导出，收录用于重放的 Lean 源码。数值搜索脚本和旧版粗下界不在本仓库中。

Yixuan Ma 的 [disk-covering-lean](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d) 已包含十一圆最优性证明。本项目 [ElevenUpper.lean](Proof/ElevenUpper.lean) 中的 11 对圆心取自其公开数据，用于验证有理上界和初始化数值求根。请参阅[引用与数据来源](REFERENCES.md)，其中列出原始文件、转换方式、第三方许可、相关证明项目和图编号来源。
