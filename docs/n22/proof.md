# n=22 直接几何归约的 Lean 证明

[构型与定理](README.md) · [Lean 入口](../../DiskCovering/N22/Statement.lean) · [复验说明](../verification.md)

令 s 为小盘半径的平方。本页记外盘数为 B，角度单位 U=π/5000000。其余角度默认使用弧度。每一支按需要缩放目标盘，使小盘半径严格小于 1。因此可在临界半径直接使用严格不等式，同时保留原问题中的等号情形。所有小数常量均按有理数处理。构建时 Lean 直接检查各段多项式界。

## 外盘数的上下界

[Direct22.fromTopology](../../DiskCovering/N22/Direct22.lean) 从任意覆盖提取有向剖分与见证，全程保留原圆心及平方半径。外盘由边界边的起点标记，允许弧长为零。由候选半径上界可得 s<0.253252²。[Span22](../../DiskCovering/N22/Classification/Span22.lean) 和 [Reduce22](../../DiskCovering/N22/Classification/Reduce22.lean) 用边界弧长得 B≥13。

[Range22.sevenInner](../../DiskCovering/N22/Classification/Range22.lean) 给出另一侧。取 R=3.94863，所有外心模长严格大于 R−1，因此半径 1.94863 的圆周完全由内盘覆盖。选覆盖原点的盘，其模长小于 1，在该圆周上的半角小于 π/8。其余单盘的半角都小于 860000U。跨过角度零点的弧拆成两段，总长不变，见 `clip`。若至多六张内盘，半角和至多 π/8+5·860000U=0.985π，矛盾。这样直接得到 B≤15，无需六盘问题的独立下界。

## B = 15 的角度预算

[Fifteen22.geometric15](../../DiskCovering/N22/Classification/Fifteen22.lean) 证明 `Direct.Exclude 15`。将坐标乘以 3.948。由于乘以候选半径后严格小于 1，所有覆盖点都在相应单位小盘内部，因而可直接在临界半径取点。

[RimData22](../../DiskCovering/N22/Classification/RimData22.lean) 从原始见证提取 15 个外盘的模长、方向和分配半角 w。损失 L=408000U−w 非负，和为 1120000U。任选一张覆盖原点的内盘 C，[Gaps22](../../DiskCovering/N22/Classification/Gaps22.lean) 给另外六个方向排序，[Sectors22](../../DiskCovering/N22/Classification/Sectors22.lean) 给间隔 g 分配方向严格在其内部的外盘，记这些盘的损失和为 b。各组不交，允许方向重复和零间隔。

* C 的方向不在间隔内部时，4g≤5540000U+5b。只需处理 g>π/4。在平分线上取 t=min(d−1,2.5)，其中 d 是本组外盘最小模长，空组取 t=2.5。所有外盘和 C 都无法严格覆盖这个点。剩余内盘到平分线的角距至少 g/2，[Cuts15.priceGap](../../DiskCovering/N22/Classification/Cuts15.lean) 给出所需界。
* 至多一个间隔需要放宽到 4g≤4π/3+5b。在半径 2 处去掉两端各 π/6，余下的开弧只能由该组外盘覆盖。[Cuts15.priceTwo](../../DiskCovering/N22/Classification/Cuts15.lean) 与有限区间的长度不等式给出放宽界。

相加得 8π≤5·5540000U+4π/3+5·1120000U<8π。

## B = 13 的面积与角差

[Thirteen22.geometric13](../../DiskCovering/N22/Classification/Thirteen22.lean) 证明 `Direct.Exclude 13`。整个论证从抽象有向剖分和圆盘见证出发，不要求圆心连线给出无交叉嵌入，也不需要抽出简单环或使用多边形耳定理。

### 两个投影和

缩放因子 R=3.94863。交接点的单位方向为 p，前后外心为 u,v。设 e=(v−u)/2。每个面计有向面积，各边界边另外计

    Wλ = (R+λ) det(p,e) − det(u,v)/2。

总量为 Tλ。[Flux22](../../DiskCovering/N22/Classification/Flux22.lean) 证明抽象剖分的反向边抵消。[Sum13](../../DiskCovering/N22/Classification/Sum13.lean) 将剩下的边界项望远镜求和，得到 Tλ=(R+λ)Σ t sin a，其中 a 是分配半角、t 是外心沿弧中线的坐标。[Projection13](../../DiskCovering/N22/Classification/Projection13.lean) 用端点约束和 sin、cos 的多项式下界证明三条仿射支撑线。由 Σa=π 得 T₀․₅>48.523。后面还要用 T₀=R T₀․₅/(R+.5)>43.069。

[noChord13](../../DiskCovering/N22/Classification/Span22.lean) 排除了外弦。[Local13](../../DiskCovering/N22/Classification/Local13.lean) 用平方和给出普通面 1.2991、合并 W₀․₅ 的边界面 2.1716、单独 W₀․₅ 的 0.881 三个上界。每条边界边预扣 0.8725 后，逐面上界统一为 1.2991。[Deficit13](../../DiskCovering/N22/Classification/Deficit13.lean) 据此证明全部 22 点在用，共 29 面，每个有向面积大于 0.7972。[Four13](../../DiskCovering/N22/Classification/Four13.lean) 另外排除一个顶点邻接四个连续外点及原点盘邻接外点。

### 混合面恰有八张

记 m 为一外两内面的数目。外盘的有向主辐角差沿边界和为 2π，见 [Lap13](../../DiskCovering/N22/Classification/Lap13.lean)。估算混合面的角度时可独立使用稍小的缩放 3.948。对每个外点 i，记 kᵢ 为其混合面数，Lᵢ=408000U−wᵢ。ΣLᵢ=304000U。

[Flow13](../../DiskCovering/N22/Classification/Flow13.lean) 在内内边计零，在内外边仅当外端 kᵢ≤1 时计有向主辐角差。外外边计主差，并对两端中每个 kᵢ≥2 的端点扣 1200000U。该扣项足以抵消一条内外边的主差。[Step13](../../DiskCovering/N22/Classification/Step13.lean) 证明每张边界面的三项和≤0，每张混合面在 kᵢ≤1 时至多 1320000U+2Lᵢ，其余为零。kᵢ≥2 时两次扣项之和≤1320000U·kᵢ。因此

    10000000U ≤ 1320000U·m + 608000U。

[Mixed13](../../DiskCovering/N22/Classification/Mixed13.lean) 得 m≥8。

[Corner13](../../DiskCovering/N22/Classification/Corner13.lean) 和 [Stars13](../../DiskCovering/N22/Classification/Stars13.lean) 给出逐面角和 π 及每个内点的角和为 2π 的正整数倍。所有内角的 θ−π/3 之和至少为 (m−7)π/3。[Hinge13](../../DiskCovering/N22/Classification/Hinge13.lean) 从同一单位盘内三点直接推出指定锐角 θ 处面积≤sin θ(1+cos θ)，另外两角不受限制。证明用重心权重 cos θ, 1/2, 1/2。同一角另有面积乘 (1−cos θ) 不超过对边半长平方乘 sin θ。[Weighted13](../../DiskCovering/N22/Classification/Weighted13.lean) 将这两界和 Wλ 的二次上界结合。[Tangent13](../../DiskCovering/N22/Classification/Tangent13.lean) 与 [Trig13](../../DiskCovering/N22/Classification/Trig13.lean) 用 sin 在 [0,π] 上的凹性证明所需支撑线。

所有内角各加 .45(θ−π/3) 后，边界面≤2.1694，混合面≤1.3371，全内面≤1.2991。[Balance13](../../DiskCovering/N22/Classification/Balance13.lean) 将首项放宽至 2.1716，[Eight13](../../DiskCovering/N22/Classification/Eight13.lean) 得

    48.523 < T₀․₅ ≤ 49.0164 + .038m − .45(m−7)π/3。

故 m=8。

### 用低度内点得到矛盾

[Multiplicity13](../../DiskCovering/N22/Classification/Multiplicity13.lean) 证明每个外点最多支撑两张混合面。若 kᵢ≥3，混合面下界中的预算至少浪费 1560000U，大于 m=8 时的全部余量 1168000U。现在将所有内外边都计主差，外外边不扣费。八张混合面的上界之和至多 8·1320000U+4·304000U=11776000U。两张混合面若共用一条内边，实际贡献相消，至少浪费 2640000U。[Reverse13](../../DiskCovering/N22/Classification/Reverse13.lean) 排除了这种共边。

[Degree13](../../DiskCovering/N22/Classification/Degree13.lean) 证明九个内点的面次数之和为 53。选面次数 d≤5 的内点 i。其每张混合面的内边反向必属于一张全内面，每张全内面至多接两条这样的边。因此 i 的混合面次数 t 满足 3t≤2d，得到 t≤3，见 [Light13](../../DiskCovering/N22/Classification/Light13.lean)。

最后改用 T₀。给每个内角加 .35(θ−π/3)，给 i 处再加 .30(θ−π/3)。[Bare13](../../DiskCovering/N22/Classification/Bare13.lean) 与 [Special13](../../DiskCovering/N22/Classification/Special13.lean) 逐面核验如下上界。

| 面 | 未含 i | 含 i |
|---|---:|---:|
| 边界 | 1.7347 | 1.749 |
| 混合 | 1.3222 | 1.3818 |
| 全内 | 1.2991 | 1.3169 |

含 i 的混合面只需两个单角界取平均，分别在 i 加 .60 和在外点加 −.70，面积上界分别为 1.3731 和 1.3904。最终得到

    43.069 < T₀ ≤ 13·1.7347 + 8·1.3222 + 8·1.2991
                    + .0178d + .0418t − .65π/3 ≤ 43.0553。

## B = 14 的环与支撑

[Center14.isolated](../../DiskCovering/N22/Classification/Center14.lean) 取 R=3.94863，M=407510U。若两个圆心模长≤1.06，在半径 2.06 及以外删去它们。用六间隔法，记 b 为间隔内部外盘的损失和，逐隙有 3g≤3780000U+10b。[Cuts14](../../DiskCovering/N22/Classification/Cuts14.lean) 的 lowPrice 允许在半径 2.06 上抵扣一个外盘的固定角宽，故不需另数宽隙。六项之和小于 6π。再沿唯一原点盘的反向射线取半径 .06，推出其模长<.94，故不能与外点邻接。

[Circuit22](../../DiskCovering/N22/Classification/Circuit22.lean) 证明有限有向图中，若不存在控制全部边权的顶点势函数，则存在权重和为正的简单有向环。

### 从外盘邻接关系提取七环

[Annulus14](../../DiskCovering/N22/Classification/Annulus14.lean) 和 [Loop14](../../DiskCovering/N22/Classification/Loop14.lean) 令一外两内面 (O,b,a) 给出边 a→b，权重为圆心方向的有向主差。两个端点都在原点盘之外，故只有七个可用顶点。若有势函数，在内内边上用势差替换主差，每个面之和均不正。反向边消去，而边界和为 2π，矛盾。于是有正权简单环。含外点的面有公共覆盖点，各中心方向在同一开半圆内，因此这一步不需要平面直线嵌入。

[Support14](../../DiskCovering/N22/Classification/Support14.lean) 记环长为 n，角增量为 gᵢ，外支撑为 Oᵢ，分配半角的损失为 L。逐边有

    |gᵢ| ≤ 1716000U，    3gᵢ ≤ 3970000U + 5L(Oᵢ)。

[Lift14](../../DiskCovering/N22/Classification/Lift14.lean) 将主差沿行走路径提升，得总和恰为 2π、6≤n≤7。[Seven14](../../DiskCovering/N22/Classification/Seven14.lean) 用同一支撑的角宽限制证明，重复只能是相邻两边。重复对满足

    3(gᵢ+gⱼ) ≤ 6580000U + 5L(Oᵢ)。

逐外点计费，重复对至少浪费 1360000U。所有外盘的总损失为 705140U。即使 n=7，全部可浪费量也只有 1315700U，n≤6 时为负。因此恰有七个不同内点和七个不同支撑。

### 排除内弦

[Heptagon14](../../DiskCovering/N22/Classification/Heptagon14.lean) 记内点为 qᵢ，面为 (Oᵢ,qᵢ₊₁,qᵢ)。若两个非相邻内点连边，短链只有两步或三步。以该弦的几何中点决定端点方向偏差 x。对于模长 u 的端点，[Chord14.endPrice](../../DiskCovering/N22/Classification/Chord14.lean) 给出 a,b，使其两侧任一环边的增量 g、对应支撑的损失 L 满足

    3g ≤ aU+5L，    g ≤ bU+5L，    (a+b)U+2x ≤ 7275000U。

[NoChord14](../../DiskCovering/N22/Classification/NoChord14.lean) 对短链内侧用第二个界，外侧用第一个界。两端的 x 之和至少为短链的有向角增量，已计入整圈提升的可能性。两步时推出 30000000U≤29985700U。三步时还对中间那一步使用 |g|≤1716000U，同样矛盾。

### 七个局部角度界

[Split14](../../DiskCovering/N22/Classification/Split14.lean) 把 gᵢ 拆成 qᵢ 到 Oᵢ 的主差 ℓᵢ 和 Oᵢ 到 qᵢ₊₁ 的主差 rᵢ。令 Δᵢ=rᵢ+ℓᵢ₊₁。这里允许带符号角。令 d 为支撑模长，t 为三盘公共点模长，x 为两个内心相对公共点方向的较大绝对角差，y 为外心的绝对角差，w 为支撑盘允许的边界半角，h 为该盘所张的方向半角上界 asin(1/d) 或适用的更小角。用到的约束为

    1.94863 ≤ d−1 ≤ t ≤ R，    t²sin²x ≤ 1，    d²sin²h ≤ 1，
    t²+d²−2td cos y < 1，    R²+d²−2Rd cos w < 1。

[Envelope14](../../DiskCovering/N22/Classification/Envelope14.lean) 用三角函数支撑线把角度的线性组合换成有理函数。乘以正的 dt² 后，对 k/d 用以 d≥2.94863 为条件的二次上界，再对 d 配方。余下多项式至多五次。[Limits14](../../DiskCovering/N22/Classification/Limits14.lean) 在各闭区间 [a,b] 上用 (t−a)ʲ(b−t)ⁿ⁻ʲ 的非负线性组合证明其符号。两条简单界直接使用 d−1≤t。七个界都以精确有理数和 π 表示，各段系数在 Lean 源码中给出并由内核验证。

### 支撑顺序和步长

[Positions14](../../DiskCovering/N22/Classification/Positions14.lean) 将支撑方向提升到分配弧附近，令 wᵢ 为到该弧两端角距的较大值，bᵢ 为分配半角。此处 wᵢ≥bᵢ，取两端较大值保证两端都适用。记

    D = 7M+Σwᵢ−π，    0 ≤ Σ(wᵢ−bᵢ) ≤ D。

[Advance14](../../DiskCovering/N22/Classification/Advance14.lean) 对相邻两支撑分别使用 .6ℓ+w−M、.6r+w−M 不超过 20.9°，其余五项用 .6g+w−M≤28.584°，得 D<Δᵢ<π。将两支撑按边界索引正向提升，其角差介于 −D 和 2π+D 之间，且与 Δᵢ 模 2π 相等，故必相等。这一步证明顺序一致，也覆盖分配半角为零的情形。

[Steps14](../../DiskCovering/N22/Classification/Steps14.lean) 记前进边数为 aᵢ≥1。由 ΣΔᵢ=2π，得 Σaᵢ=14。逐步余量

    Pᵢ = wᵢ+wᵢ₊₁+2(aᵢ−1)M−Δᵢ ≥ 0，    ΣPᵢ=2D。

若步长不全为 2，则有短步 aᵣ=1 和长步 aₗ≥3。[Charges14](../../DiskCovering/N22/Classification/Charges14.lean) 用 .52g+w−M≤24.26° 作基准，短步两端各计 .23(w−对应主差)，长步两端各计 .39(对应主差−w−2M)。加计后短、长、共用端点的上界分别为 22.59°、21.85°、20.25°。短步端点各扣 1.635°，长步端点各扣 2.375°，共用时两者可同时扣，共扣 8.02°。短步计入量非负，长步至少为 −.78D。由 14M−π=25.38504° 得

    187.2°+8.02°+.22D ≤ 7·24.26°+25.38504° = 195.20504°。

矛盾。因此每步恰好前进两条边。

### 从步长恢复全部 28 面

[Diagonal14](../../DiskCovering/N22/Classification/Diagonal14.lean) 排除任意两个支撑间的边。非相邻时两个方向都至少跨四条边，与弦中点所给角宽冲突。相邻时，其余五项用 .4g+w−M≤18.15°，两端改用 diagonalLimit 的 13.66°。调整量至少为 −Pᵢ/2≥−D，于是 144°−25.38504°≤5·18.15°+2·13.66°，矛盾。

[Fan14](../../DiskCovering/N22/Classification/Fan14.lean) 用边界主差和为 2π 证明原点盘必须出现。否则所有面都含外点，因为无内弦排除了三个环顶点成面。含原点盘的面必有两个相邻环顶点，方向由混合面的有向边唯一决定。沿原点盘的边取反向配对面，得到七张扇形面。

[Arms14](../../DiskCovering/N22/Classification/Arms14.lean) 对每张混合面的两条内外边取反向面。第三点必为非支撑外点。这样有四族各七张面，旋转面内标号后仍然互异。[Exhaust14](../../DiskCovering/N22/Classification/Exhaust14.lean) 用面数上界 2·22−14−2=28 得到穷尽性。每段支撑到下一支撑的两条边界边都以同一内点为第三点。

[Labels14](../../DiskCovering/N22/Classification/Labels14.lean) 将支撑依次换标为 0,2,…,12，间隔外点为 1,3,…,13，内环 qᵢ₊₁ 为 14+i，原点盘为 21。[Fourteen22](../../DiskCovering/N22/Classification/Fourteen22.lean) 将 14 条有序边界弧及 28 个公共点见证交给 [Direct22.terminal](../../DiskCovering/N22/Direct22.lean)。[Unique22](../../DiskCovering/N22/Unique22.lean) 由非严格能量刚性得到全局最优性和等号唯一性。

## 从 28 面到等号刚性

在原单位目标盘中，把每张面的共同覆盖点接到三个圆心，把每个弧端点接到相邻两个外盘的圆心。共有 28·3+14·2=112 条杆。[参考网络](../../DiskCovering/N22/Lower/Frame22.lean)把面见证、圆心、弧端点分别编号为 0–27、28–49、50–63。[Units22](../../DiskCovering/N22/Lower/Units22.lean) 用七重旋转复用参考杆长计算。位移是竞争网络与参考网络对应节点的差，且竞争网络的每一条杆都不增长。

取首端点角为参考角 t，令 uᵢ 表示第 i 个端点相对参考位置的角差，故 u₀=0。[Window22](../../DiskCovering/N22/Lower/Window22.lean) 用边界次序和弧长上界限制每一对角差。[Margin22](../../DiskCovering/N22/Lower/Margin22.lean) 的 nonexpanding 将杆长约束展开为带权位移平方和及线性项。[平衡等式](../../DiskCovering/N22/Lower/Balance22.lean)和 [collapse](../../DiskCovering/N22/Lower/Impossible22.lean) 消去内部线性项，只剩弧端点的径向贡献。

[内部消元](../../DiskCovering/N22/Lower/Interior22.lean)通过 [combined](../../DiskCovering/N22/Lower/Rods22.lean) 将端点二次型 cost 控制在带权杆位移平方和以内。[SumPairs22](../../DiskCovering/N22/Lower/SumPairs22.lean) 对 14 个端点的 91 对角差逐一求下界，结合[边界消元](../../DiskCovering/N22/Lower/Boundary22.lean)及 [CapEnergy22](../../DiskCovering/N22/Lower/CapEnergy22.lean)，得到

    10¹⁰ · load · totalRad(u) + 7000 Σuᵢ² ≤ cost ≤ 10¹⁰ · load · totalRad(u)。

两端相减给出 Σuᵢ²=0。[Rigid22](../../DiskCovering/N22/Lower/Rigid22.lean) 的 connectedRods 利用正权和连通性，先使各杆两端位移相等，再从节点 50 的零位移推出所有节点不动。[Direct22](../../DiskCovering/N22/Direct22.lean) 从一条达到候选长度的杆取回 s 的下界。最后，[Unique22](../../DiskCovering/N22/Unique22.lean) 把两个布局对应到参考网络的置换和转角复合，得到换标与旋转意义下的唯一性。

两份消元证书只存储初始矩阵的非零权重和端点。[Codec22](../../DiskCovering/N22/Certificates/Codec22.lean) 在 Lean 展开时重建后继整数矩阵。[EnergyElim22](../../DiskCovering/N22/Lower/EnergyElim22.lean) 的 positive 以及 `decide +kernel` 验证每次消元和终止条件。重建程序本身不能代替非负性的证明。
