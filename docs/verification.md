# 重放与审计

## 从干净的克隆开始

需要 Git、elan、POSIX shell、awk 和 mktemp。使用 [lean-toolchain](../lean-toolchain) 指定的 Lean 4.36.0 和 [lake-manifest.json](../lake-manifest.json) 锁定的 Mathlib 与传递依赖。首次获取工具链、源码和 Mathlib 缓存需要网络。进入仓库根目录后运行

```sh
lake exe cache get
./scripts/verify.sh
```

缓存用于外部依赖。所有本地证明和证书都以 Lean 源文件提供。要测试从零构建，请在新的克隆中运行以上命令。有内存压力时可用 `LEAN_NUM_THREADS=4 ./scripts/verify.sh` 限制并发。

若要另外复算两个 Newton 根，参见[从竞技场数据重建候选](arena.md)。Lean 重放无需执行 Python。

## 验证了什么

[脚本](../scripts/verify.sh)先执行 `lake build DiskCovering`。[统一入口](../DiskCovering.lean)同时导入两个案例和子盘推论。以下计数包括各入口本身。

| 案例 | 本地依赖闭包 | 审计清单 | 不重复报告数 |
| --- | ---: | --- | ---: |
| [十一圆](n11/README.md) | 317 | [N11.lean](../audits/N11.lean) | 780 |
| [二十一圆及子盘推论](n21/README.md) | 389 | [N21.lean](../audits/N21.lean) | 1,527 |

两个闭包重叠 58 个模块，加上统一入口共 649 个本地库模块。二十一圆复用十一圆目录下的角度网格和有向边唯一性引理，没有导入十一圆最优性定理。原始 Sieve IV 包的 388 个模块合入时，复用的 [Unique](../DiskCovering/N11/Classification/Unique.lean) 还导入了 [Collapse](../DiskCovering/Reduction/Collapse.lean)，所以二十一圆闭包增加一个模块。

随后脚本在 Lake 环境中分别执行两份审计清单。Sieve IV 原包的 1,532 份报告中有 5 次重复。合入时按定理名去重。[核对程序](../scripts/check-axioms.awk)按名称和预期公理列表逐条检查，拒绝缺项、重复和额外公理。二十一圆中 9 个定理的公理列表较短，已在审计清单中逐项标注。成功时末尾应显示

```text
'global11' depends on axioms: [propext, Classical.choice, Quot.sound]
780 axiom reports verified
'Cover21.global21' depends on axioms: [propext, Classical.choice, Quot.sound]
1527 axiom reports verified
```

这些报告反映所列定理的传递公理依赖。请同时阅读坐标形式的主定理，核对它是否确实表达了想证明的问题。定理允许任意平面圆心，半径非负，覆盖整个闭单位圆盘。最小多项式和布局唯一性不在结论中。

## 单独复核十一圆

```sh
lake build +DiskCovering.N11.Statement
lake env lean DiskCovering/N11/Statement.lean
lake env lean audits/N11.lean
```

## 单独复核二十一圆和子盘推论

```sh
lake build +DiskCovering.N21.Statement +DiskCovering.N21.Transfer
lake env lean DiskCovering/N21/Statement.lean
lake env lean audits/N21.lean
```

每组命令的最后一条输出完整公理报告。自动逐项比对请使用统一验证脚本。

[十一圆](n11/README.md) · [二十一圆](n21/README.md) · [证明方法](methodology.md) · [版本与来源](../REFERENCES.md)
