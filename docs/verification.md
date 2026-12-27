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

[脚本](../scripts/verify.sh)先执行 `lake build DiskCovering`。[统一入口](../DiskCovering.lean)同时导入标准题面规格 [Spec.lean](../DiskCovering/Spec.lean)、三个案例和子盘推论。以下计数包括各入口本身。

| 案例 | 本地依赖闭包 | 审计清单 | 不重复报告数 |
| --- | ---: | --- | ---: |
| [十一圆](n11/README.md) | 127 | [N11.lean](../audits/N11.lean) | 796 |
| [二十一圆及子盘推论](n21/README.md) | 156 | [N21.lean](../audits/N21.lean) | 1,281 |
| [二十二圆](n22/README.md) | 199 | [N22.lean](../audits/N22.lean) | 445 |

十一圆与二十一圆仅共享 42 个与具体圆盘数无关的核心模块（包括 [Spec](../DiskCovering/Spec.lean)、[CosineBounds](../DiskCovering/Optimization/CosineBounds.lean)、[AngleGrid](../DiskCovering/Optimization/AngleGrid.lean)、[UniqueSides](../DiskCovering/Reduction/UniqueSides.lean)、[QuadraticElimination](../DiskCovering/Optimization/QuadraticElimination.lean) 等），`DiskCovering/N11/` 与 `DiskCovering/N21/` 之间零交叉导入，二十二圆与前两例共用 81 个模块，其中 30 个位于 `N21/Classification/`。加上统一入口共 360 个本地库模块。

随后脚本在 Lake 环境中依次执行三份公理清单与独立内核常量图审计：

1. [核对程序](../scripts/check-axioms.awk)按名称和预期公理列表逐条检查 `audits/N11.lean`、`audits/N21.lean` 与 `audits/N22.lean`，拒绝缺项、重复和任何非标公理。成功时输出：

```text
'global11' depends on axioms: [propext, Classical.choice, Quot.sound]
796 axiom reports verified
'Cover21.global21' depends on axioms: [propext, Classical.choice, Quot.sound]
1281 axiom reports verified
'Cover22.global22' depends on axioms: [propext, Classical.choice, Quot.sound]
445 axiom reports verified
```

2. [KernelAudit.lean](../audits/KernelAudit.lean) 首先通过无证明转换的 `example` 锁死主要公开定理（包括 `DiskCovering.N22.exact`、`DiskCovering.N22.grid_minimum`、`global11`、`global11_metric`、`DiskCovering.N11.global`、`DiskCovering.N11.global_metric`、`Cover21.global21`、`Cover21.global21_metric`、`DiskCovering.N21.global`、`DiskCovering.N21.global_metric`、`DiskCovering.feasibleRadiiSq_eq_metric`）的字面类型签名，随后遍历内核 `Environment` 中上述公开入口与推论传递可达的全部 `ConstantInfo` 依赖 DAG，确保零 `unsafe`、零项目 `opaque`、零 `@[extern]` / `@[implemented_by]` 替换，且公理严格限于 `[propext, Classical.choice, Quot.sound]`（不含 `sorryAx`、`Lean.ofReduceBool` 或 `Lean.trustCompiler`）。

请同时阅读 [Spec.lean](../DiskCovering/Spec.lean) 与各案例 `Statement.lean`，可直接对照初等实坐标形式与 Mathlib `Metric.closedBall` 标准度量空间形式。定理允许任意平面圆心，半径非负，覆盖整个闭单位圆盘。最小多项式和布局唯一性不在结论中。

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

## 单独复核二十二圆

```sh
lake build +DiskCovering.N22.Statement
lake env lean DiskCovering/N22/Statement.lean
lake env lean audits/N22.lean
```

可另运行 `python3 scripts/check_p87_22.py` 对照 JSON 与 Lean 中的整数表，见[九位小数构型](n22/README.md#p87-九位小数构型)。

每组命令的最后一条输出完整公理报告。自动逐项比对请使用统一验证脚本。

[十一圆](n11/README.md) · [二十一圆](n21/README.md) · [证明方法](methodology.md) · [版本与来源](../REFERENCES.md)

## 额外重放二十二圆的三个入口

以下可选步骤逐个重放编译产物中的新增声明。请先完成上面的构建。在本次 macOS 验证中，Lean 4.36.0 的 `leanchecker` 同时处理两个入口时发生过进程崩溃，分别运行均通过。

```sh
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Upper.Grid
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Optimal22
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Statement
```
