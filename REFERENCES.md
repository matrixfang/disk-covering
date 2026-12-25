# 引用与数据来源

## 直接使用的数据

**Yixuan Ma (2026).** [*disk-covering-lean: Optimal Coverings of the Unit Disk Formalized in Lean 4*](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d), v1.1.0. 作者、题名和版本依照上游 [CITATION.cff](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/CITATION.cff)。上游已给出包括十一圆在内的最优性形式化，可对照其 [N11 证明](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11)和[分类方法](https://github.com/TonyMaYiXuan/disk-covering-lean/tree/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/DiskCovering/N11/Lower/Classification)。

- 固定提交为 `88645cdcbf05f58dde6e8ec48b9a3a8817c8769d`。[原始 n11.json](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/data/configurations/n11.json) 的本地副本 SHA-256 为 `9f71e3f9b62922c78a42a2572ffc39ac9879e5ca4c122331d9f9de3f369d5eb4`。
- [ElevenUpper.lean](Proof/ElevenUpper.lean) 按原顺序将 11 对 `centers[i].x.decimal` 和 `centers[i].y.decimal` 转成约分后的有理数。全部 22 项已逐项核对。数据沿用上游 [Apache-2.0 许可](third_party/disk-covering-lean-LICENSE)，该文件仅适用于相应的第三方材料。
- 本项目对这些有理坐标取半径 0.37998385311983868974，用 [Rational.check_iff](Proof/Rational.lean) 验证覆盖。此半径留有舍入余量。
- 上述布局还用于数值求根的初值。按精确见证的圆心编号 0 至 10，依次取原编号 `4, 1, 0, 6, 3, 5, 2, 8, 7, 9, 10`，再将各点绕原点旋转 π。迭代所得近似值用于构造隔离盒。精确最优见证由 [110 元方程组](Proof/E11Input.lean) 的盒内根构造，坐标编号和朝向见 [E11Frame.lean](Proof/E11Frame.lean)。本仓库未导入上游 Lean 库或将其最优性结论作为前提。

## 十一圆的相关工作

以下列出同一问题的其他公开证明项目，便于比较证明路线。本仓库未重放这些外部项目，也不主张首次解决十一圆问题。

- Y. Zhang and Z. Zhou (VonEquinox), [*DiskCoveringSolve*](https://github.com/VonEquinox/DiskCoveringSolve), 2026。参见其 [cover11](https://github.com/VonEquinox/DiskCoveringSolve/tree/main/cover11) 的计算机辅助证明与证书。
- Liyang1145, [*DiskCoveringProofs*](https://github.com/Liyang1145/DiskCoveringProofs), 2026。该项目也收录十一圆证明。相关工作目录可参照 Ma 的[报告及参考文献](https://github.com/TonyMaYiXuan/disk-covering-lean/blob/88645cdcbf05f58dde6e8ec48b9a3a8817c8769d/docs/report.tex#L484-L509)。

## 图编号与验证工具

Gunnar Brinkmann, Heidi Van den Camp and Brendan McKay, [*plantri* 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/)。本项目使用 `plantri -P -c2m2 -a 11` 的输出作目录对照，从 1 开始计行。第 25059 行是

```text
11 bcd,aec,abefgd,acgh,bfc,ceig,cfijkhd,dgk,fjg,gik,gjh
```

[ElevenTarget.lean](Proof/ElevenTarget.lean) 在 `targetRow` 中直接给出上述编码，并证明 `legal` 与 `sound`。[ElevenPreserved.lean](Proof/ElevenPreserved.lean) 的归约通过 Lean 的分支证明完成，重放不调用 plantri，也无需相信目录完备。

验证使用 [Lean 4.36.0](https://github.com/leanprover/lean4/tree/v4.36.0) 和 [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。版本见 [lean-toolchain](lean-toolchain)、[lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json)。

## 引用本仓库

引用时请注明仓库标题 *Eleven-disk covering in Lean 4*、所用 Git 提交的永久链接，以及 [global11](Proof/ElevenStatement.lean) 或所用定理的名称。使用上面的舍入坐标时请同时引用 Ma 的软件与数据。
