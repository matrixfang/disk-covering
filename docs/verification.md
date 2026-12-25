# 重放与审计

## 从干净的克隆开始

需要 Git、elan、POSIX shell、awk 和 mktemp。使用 [lean-toolchain](../lean-toolchain) 指定的 Lean 4.36.0 和 [lake-manifest.json](../lake-manifest.json) 锁定的 Mathlib 与传递依赖。首次获取工具链、源码和 Mathlib 缓存需要网络。进入仓库根目录后运行

```sh
lake exe cache get
./scripts/verify.sh
```

缓存用于外部依赖。所有本地证明和证书都以 Lean 源文件提供。要测试从零构建，请在新的克隆中运行以上命令。有内存压力时可用 `LEAN_NUM_THREADS=4 ./scripts/verify.sh` 限制并发。

## 验证了什么

[脚本](../scripts/verify.sh)先执行 `lake build DiskCovering`。当前[统一入口](../DiskCovering.lean)导入 [N11.Statement](../DiskCovering/N11/Statement.lean)，其传递依赖连同该文件共 317 个模块，含 57 个共享模块和 260 个十一圆模块。加上统一入口，Lake 构建 318 个本地模块。Lake 的任务总数还包含外部依赖和编译步骤。

随后脚本在 Lake 环境中运行 [audits/N11.lean](../audits/N11.lean)。审计文件额外执行 780 次 `#print axioms`，其中 704 项对应投影排除叶，其他 76 项涵盖全局结论与中间定理。[核对程序](../scripts/check-axioms.awk)按名称检查报告和公理列表，拒绝缺项、重复、额外公理和总数不符。成功时末尾应显示

```text
'global11' depends on axioms: [propext, Classical.choice, Quot.sound]
780 axiom reports verified
```

这些报告反映所列定理的传递公理依赖。请同时阅读坐标形式的主定理，核对它是否确实表达了想证明的问题。定理允许任意平面圆心，半径非负，覆盖整个闭单位圆盘。最小多项式和布局唯一性不在结论中。

## 单独复核十一圆

```sh
lake build +DiskCovering.N11.Statement
lake env lean DiskCovering/N11/Statement.lean
lake env lean audits/N11.lean
```

最后一条输出完整公理报告。自动逐项比对请运行统一验证脚本。旧版源码导入路径已经调整，Lean 定理名 `global11` 和 `DiskCover.Plantri.FixedRim.Eleven.optimum` 保持不变。

[案例入口](n11/README.md) · [证明方法](methodology.md) · [版本与来源](../REFERENCES.md)
