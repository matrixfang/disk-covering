# 重放与审计

## 从干净的克隆开始

需要 Python 3.9+、Git、elan、POSIX shell、awk 和 mktemp。使用 [lean-toolchain](../lean-toolchain) 指定的 Lean 4.36.0 和 [lake-manifest.json](../lake-manifest.json) 锁定的 Mathlib 与传递依赖。首次获取工具链、源码和 Mathlib 缓存需要网络。进入仓库根目录后运行

```sh
lake exe cache get
./scripts/verify.sh
```

缓存用于外部依赖。所有本地证明和证书都以 Lean 源文件提供。要测试从零构建，请在新的克隆中运行以上命令。有内存压力时可用 `LEAN_NUM_THREADS=4 ./scripts/verify.sh` 限制并发。

若要另外复算两个 Newton 根，参见[从竞技场数据重建候选](arena.md)。二十三、二十四圆的编译调度仅使用 Python 标准库。二十四圆还需能用 Lean 工具链自带的 leanc 编译和链接本机程序。

## 二十三圆的独立编译

[verify.sh](../scripts/verify.sh) 在统一入口的三个案例审计结束后运行 [verify23.py](../scripts/verify23.py)。单独复验见[二十三圆](n23/README.md)。该步骤检查 585 个本地证明模块与一个公开入口，并单独导入共享的 Spec。它对 Optimal23 和 Statement 分别运行 leanchecker，再核对 [13 项公理报告](../audits/N23.lean)。下文的统一入口统计和 KernelAudit 仅涵盖原三个案例。

## 二十四圆的独立编译

[verify24.py](../scripts/verify24.py) 在二十三圆之后运行。它核对[输入清单](../N24/SHA256SUMS)，在 `.lake/n24` 恢复证书，检查[展开摘要](../N24/proof.sha256)和依赖闭包。含共享题面共 4,201 个模块。单独运行及资源需求见[二十四圆](n24/README.md)。

编译后，脚本用 leanchecker 逐个重放 Micro24 和 Statement，核对 [14 项公理报告](../audits/N24.lean)，并运行[签名与依赖审计](../audits/KernelAudit24.lean)。从公开定理沿类型和证明项追踪到 97,568 个常量，只出现 propext、Classical.choice 和 Quot.sound。恢复程序不在定理的导入链上。

## 统一入口验证了什么

[脚本](../scripts/verify.sh)先执行 `lake build DiskCovering`。[统一入口](../DiskCovering.lean)同时导入标准题面规格 [Spec.lean](../DiskCovering/Spec.lean)、三个案例和子盘推论。以下计数包括各入口本身。

| 案例 | 本地依赖闭包 | 审计清单 | 不重复报告数 |
| --- | ---: | --- | ---: |
| [十一圆](n11/README.md) | 127 | [N11.lean](../audits/N11.lean) | 796 |
| [二十一圆及子盘推论](n21/README.md) | 156 | [N21.lean](../audits/N21.lean) | 1,281 |
| [二十二圆](n22/README.md) | 148 | [N22.lean](../audits/N22.lean) | 183 |

十一圆与二十一圆共用 42 个核心模块，两者的案例目录之间没有交叉导入。二十二圆的 148 个模块包括 93 个专属模块、最小值存在性引理和与前两例共用的 54 个模块，其中 8 个位于 `N21/Classification/`。三个案例连同统一入口共涉及 336 个本地库模块。二十二圆删除了枚举与投影批次的审计项，加入三支直接证明、等号刚性和唯一性。

随后脚本执行三份公理清单、二十二圆依赖检查和统一入口的内核常量图审计。

1. [核对程序](../scripts/check-axioms.awk)按名称和预期公理列表逐条检查 `audits/N11.lean`、`audits/N21.lean` 与 `audits/N22.lean`，拒绝缺项、重复和任何非标公理。以下是三份清单通过时的输出。

```text
'global11' depends on axioms: [propext, Classical.choice, Quot.sound]
796 axiom reports verified
'Cover21.global21' depends on axioms: [propext, Classical.choice, Quot.sound]
1281 axiom reports verified
'Cover22.global22' depends on axioms: [propext, Classical.choice, Quot.sound]
183 axiom reports verified
```

2. [Direct22.lean](../audits/Direct22.lean) 在仅导入二十二圆入口的进程中核对模块名，并从公开结论沿类型和证明项追踪项目声明。共享库中有通用枚举工具，其导入路径也提供面集合、边关系的可判定实例和阈值见证。审计限制这些模块中可用的声明，并检查最终证明实际用到了 `geometric15`、`geometric13`、`geometric14` 和 `rigid`。

3. [KernelAudit.lean](../audits/KernelAudit.lean) 用 Lean 的 `example` 核对主要公开定理的类型，包括 `DiskCovering.N22.exact`、`unique`、`congruent` 和 `grid_minimum`。随后遍历各案例公开入口及推论的传递依赖，检查 `unsafe`、项目中的 `opaque` 及外部实现替换。公理只允许 `propext`、`Classical.choice`、`Quot.sound`，排除 `sorryAx`、`Lean.ofReduceBool` 和 `Lean.trustCompiler`。

[证明版本 226875d](https://github.com/matrixfang/disk-covering/tree/226875d1996be7dd32088246b107d7f32a729864) 的二十二圆独立审计遍历了 133 个项目模块中的 3,076 个声明。全仓内核审计遍历了 64,900 个常量，其中 30,792 个来自项目。前者跟踪二十二圆公开结论的项目依赖，后者从全部案例入口出发并计入外部库。模块导入数与证明项实际引用的模块数可以不同。

请同时阅读 [Spec.lean](../DiskCovering/Spec.lean) 和各案例的 `Statement.lean`。所有案例都允许任意平面圆心，要求半径非负并覆盖整个闭单位盘。布局唯一性只针对二十二圆的连续最优值。五例均未形式化最小多项式。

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
lake env lean audits/Direct22.lean
lake env lean audits/N22.lean
```

可另运行 `python3 scripts/check_p87_22.py` 对照 JSON 与 Lean 中的整数表，见[九位小数构型](n22/README.md#p87-九位小数构型)。

每组命令的最后一条输出完整公理报告。自动逐项比对请使用统一验证脚本。

[十一圆](n11/README.md) · [二十一圆](n21/README.md) · [证明方法](methodology.md) · [版本与来源](../REFERENCES.md)

## 额外重放二十二圆的主要入口

以下可选步骤逐个重放编译产物中的新增声明。请先完成上面的构建。每个模块单独启动一次 `leanchecker`，避免在同一进程处理多个入口。

```sh
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Upper.Grid
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Unique22
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Optimal22
LEAN_NUM_THREADS=1 lake env leanchecker -v DiskCovering.N22.Statement
```
