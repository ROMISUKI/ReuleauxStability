# 四篇论文的 Lean 4 证明索引

统一入口是 [Formalization.lean](Formalization.lean)。索引按四篇论文的顺序列出 42 项编号结果，其中包括第一篇的例 5.2。四个子目录分别保存证明；`Audit/` 中的检查文件只导入证明，证明不依赖检查文件。原论文和各自的 `supplement/` 保持原样。论文中关于早期 Lean 附件覆盖范围的说明，适用于当时的附件。

## 验收结果

`lake build` 成功完成 19,624 项任务。源码扫描、全局声明审计和八份专题检查全部通过。未发现 `sorry`、`admit`、自加公理、`native_decide` 或启用 `debug.skipKernelTC` 的代码。Lean 报告的公理依赖并集恰为 `propext`、`Classical.choice`、`Quot.sound`。

| 项目 | 论文编号项 | 项目模块 | 声明 | 其中的定理声明 | 成对检查 |
|---|---:|---:|---:|---:|---:|
| WhiskerPowers | 10 | 218 | 5,303 | 4,023 | 575 |
| Math0018 | 11 | 159 | 4,627 | 3,796 | 396 |
| ReuleauxStability | 9 | 126 | 2,222 | 1,814 | 289 |
| IntervalLemniscates | 12 | 182 | 2,446 | 2,062 | 411 |
| 统一入口与环境检查 | — | 2 | 1 | 1 | — |
| **合计** | **42** | **687** | **14,599** | **11,696** | **1,671** |

模块统计包括各篇入口。定理声明数包含 Lean 生成的辅助定理。1,671 对检查涉及 1,662 个不同的声明，包含定理和定义。构建中的 33 条不同警告均来自第二、三篇用旧式 `import` 加载 Mathlib 新模块，Lake 建议迁移到 `module` 语法。本次保留了这两篇的导入方式。

## 复验

版本固定在 [lean-toolchain](lean-toolchain) 和 [lakefile.toml](lakefile.toml)：Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。若在新机器解压源码，需准备 Elan、Git 和 Python 3，首次联网运行 `lake exe cache get` 可取得 Mathlib 编译缓存。然后在项目根目录运行：

```powershell
python -B -X utf8 Audit/verify.py
```

[脚本](Audit/verify.py) 扫描占位证明和跳过内核检查的选项，运行 `lake build`、`lake env lean -j2 Audit/All.lean`，然后按下文顺序逐篇运行检查。加上 `--record` 就会在全部通过后更新[本次验收记录](Audit/results.txt)，其中保留了每条 `#check` 和 `#print axioms` 的 Lean 输出。也可以单独运行检查文件，例如 `lake env lean -j2 Audit/Math0018.lean`。

- [全局检查](Audit/All.lean) 比较磁盘上的全部证明模块与 `import Formalization` 实际加载的模块，逐个读取声明并调用 `Lean.collectAxioms`。允许集合为 `propext`、`Classical.choice`、`Quot.sound`。统计的定理声明包含 Lean 自动生成的辅助定理。
- 各篇检查文件保留 `#check` 和 `#print axioms`。脚本核对命令配对、实际报告数、声明名和公理集合。多份检查可重复覆盖同一声明。下表第一列链接到原稿中相应命题的起始行，第二列链接到 Lean 证明。部分结论由几个声明共同表达。

## 1. WhiskerPowers

[PDF](WhiskerPowers/07_final/main.pdf) · [原稿](WhiskerPowers/07_final/main.tex) · [入口](Formalization/WhiskerPowers.lean) · 检查：[主结果](Audit/WhiskerPowers.lean)、[容量](Audit/WhiskerCapacity.lean)、[核与分辨](Audit/WhiskerKernel.lean)

主要命名空间 `WhiskerPowers`。`symbolic` 使用极小素理想处局部化后收缩的交。`defect` 取符号幂在普通幂商环中的像；`discrepancy_scalars` 给出同一对象上的叶变量作用。

| 原文 | Lean 入口 | 内容 |
|---|---|---|
| [定理 1.1](WhiskerPowers/07_final/main.tex#L79) | [Capacity.even_formula](Formalization/WhiskerPowers/Capacity/Interface.lean)、[Capacity.odd_main、Capacity.first_generator](Formalization/WhiskerPowers/Capacity/Main.lean) | 任意域；偶圈等幂，奇圈分解、指定自由基、首次分离和首个商模同构。另见 [even_rees、odd_rees](Formalization/WhiskerPowers/Rees.lean)。 |
| [引理 2.1](WhiskerPowers/07_final/main.tex#L255) | [Graded.gradedEquiv、Graded.leaf_lemma](Formalization/WhiskerPowers/GradedPiece.lean) | 分别保留核心、叶子的多重次数，提取叶滤过系数。 |
| [定理 3.1](WhiskerPowers/07_final/main.tex#L294) | [Capacity.capacity_theorem](Formalization/WhiskerPowers/Capacity/Theorem.lean) | 满容量匹配和、低容量零空间、奇圈例外及唯一向量。 |
| [引理 3.2](WhiskerPowers/07_final/main.tex#L345) | [matching_ideal](Formalization/WhiskerPowers/Capacity/Monomials.lean)、[box_integral](Formalization/WhiskerPowers/Capacity/Boxes.lean)、[integerBox_integral、maximum_matching](Formalization/WhiskerPowers/Capacity/Optimum.lean) | 匹配生成、任意整数坐标盒截取后的顶点整性，以及附录的最大整数匹配公式。 |
| [引理 3.3](WhiskerPowers/07_final/main.tex#L396) | [Capacity.Glue.quotient_intersection、Capacity.Glue.glueEquiv](Formalization/WhiskerPowers/GlueQuotient.lean)、[Incidence.quotient_intersection](Formalization/WhiskerPowers/IncidenceGlue.lean)、[一般情形的核](Formalization/WhiskerPowers/IncidenceKernel.lean) | 商环中的交、冒号理想、次数移位、极大理想湮灭和次数集中。推广用 `Fin n` 枚举边，各顶点的关联边集非空，适用于有边且没有孤立点的任意有限图。 |
| [引理 4.1](WhiskerPowers/07_final/main.tex#L536) | [KernelSequence.lemma_4_1](Formalization/WhiskerPowers/KernelSequence.lean#L102)、[原胞腔分辨](Formalization/WhiskerPowers/KernelSequence/CellResolution.lean)、[全局正合性](Formalization/WhiskerPowers/KernelSequence/GlobalExact.lean)、[扭曲和推前](Formalization/WhiskerPowers/KernelSequence/KernelTwist.lean) | `GlobalSheaf.exact_positive`、`homology_zero` 和 `kernel_exact` 给出层复形的正次正合性、零次同调和短正合列。 |
| [推论 5.1](WhiskerPowers/07_final/main.tex#L659) | [discrepancy_generators、discrepancy_cohenMacaulay、proper_induced](Formalization/WhiskerPowers/Results.lean) | 最小生成数用 `spanFinrank` 表达；Cohen–Macaulay 结论给出支撑维数 `2*n` 和同长度的叶变量正则序列。真诱导子图包括两种奇偶性。 |
| [例 5.2](WhiskerPowers/07_final/main.tex#L680) | [example_ranks、pentagon_basis、net_class、net_extra_generator](Formalization/WhiskerPowers/Examples.lean) | 秩 1、10、22，十个基向量、六项见证及额外的平方项。 |
| [定理 6.1](WhiskerPowers/07_final/main.tex#L702) | [primary_decomposition、embedded_iff](Formalization/WhiskerPowers/Results.lean)、[primary_factors](Formalization/WhiskerPowers/Irredundant.lean) | 主分量、冗余条件、嵌入伴随素理想及整闭性。 |
| [推论 6.2](WhiskerPowers/07_final/main.tex#L735) | [odd_containment、resurgence、discrepancy_annihilator](Formalization/WhiskerPowers/Results.lean) | 全部包含关系、两种复苏常数、湮灭理想和最小湮灭指数。 |

定理 3.1 的全局提升采用代数证明：匹配消元、对角关系校正、逐列消去额外次数，最后把系数降回原域。[sectionA](Formalization/WhiskerPowers/Capacity/Global.lean) 在全部标准乘积图上检验齐次截面。`Capacity.fullCapacity` 证明了带 `_of_full` 的中间定理所需的条件。主定理不要求使用者提供容量假设，也不需要另行假设层上同调消失。

引理 4.1 的综合定理取 `t=s+1`、`2*t ≤ total a`、`2 ≤ n`，使用无限域上的公共仿射图；论文 §4 取代数闭包。[射影直线](Formalization/WhiskerPowers/KernelSequence/ProjectiveLine.lean) 由两条仿射直线沿反演粘合，`ProductCharts.product` 证明乘积泛性质。全局层复形在每一维都使用原坐标细分的面；[线丛直和](Formalization/WhiskerPowers/KernelSequence/GlobalLines.lean) 和[边界矩阵](Formalization/WhiskerPowers/KernelSequence/SheafMatrix.lean) 给出每一项与微分。[理想层的交](Formalization/WhiskerPowers/KernelSequence/IdealTests.lean) 用唯一因子分解刻画。`E_twist` 以 `E` 的指定基表示 `E ⊗ O(-2t)`，再沿小对角推前。没有另证粘合模型与 Mathlib `Proj` 的同构或无基张量积泛性质。早期仿射图上的 `resolution` 和 `kernel_sequence` 也保留在入口中。

另见[无三角形的指定首次分离阶](Formalization/WhiskerPowers/TriangleFree.lean)、[图 2 的标号锐例及 `t=1` 时非零的核](Formalization/WhiskerPowers/CellExamples.lean)、[与裸圈单项式边理想的包含关系比较](Formalization/WhiskerPowers/CoreComparison.lean)。最后一项分别在两个多项式环中使用极小素理想处的局部化定义。

## 2. Math0018

[PDF](Math0018/07_final/treewords.pdf) · [原稿](Math0018/07_final/treewords.tex) · [入口](Formalization/Math0018.lean) · 检查：[主结果](Audit/Math0018.lean)、[双臂比较](Audit/Math0018Arms.lean)、[精细计数](Audit/Math0018Extra.lean)

主要命名空间 `TreeWords.Tree`、`TreeWords.Arms`、`TreeWords.Soft`。[Tree](Formalization/Math0018/Tree.lean) 使用有限带标号树，从左到右交换；`cycles` 包括固定点。[transitive_iff](Formalization/Math0018/Transitive.lean) 证明满支撑等价于生成子群在顶点上的传递性。允许任意换位时，[Unrestricted.minimum_length](Formalization/Math0018/Unrestricted.lean) 证明对 `m+1` 个顶点上有 `k+1` 个循环的每个指定目标，最短传递分解长度恰为 `m+k`。限定在给定树上时，`H` 按循环数汇总；`J_cycleType` 和 `J_sum_targets` 单独处理一个长循环及其余固定点。

| 原文 | Lean 入口 | 内容 |
|---|---|---|
| [定理 1](Math0018/07_final/treewords.tex#L119) | [extrema](Formalization/Math0018/Extrema.lean)、[extrema_iso](Formalization/Math0018/ExtremalIso.lean)、[generating_function](Formalization/Math0018/PathFormula.lean) | 星形和路径界、平局、图同构等号条件、二元普通生成函数。 |
| [定理 2](Math0018/07_final/treewords.tex#L143) | [uniform_lower、branching_cost](Formalization/Math0018/Extrema.lean)、[sparse_asymptotic](Formalization/Math0018/BranchExamples.lean)、[sqrt_window](Formalization/Math0018/Window.lean) | 无最大度限制的下界、有界度上界、稀疏误差、平方根窗口。 |
| [命题 3](Math0018/07_final/treewords.tex#L227) | [cycle_nullity、cycle_rank、minimum_length](Formalization/Math0018/Rank.lean)、[cycle_criterion、identity_iff](Formalization/Math0018/Criterion.lean) | 任意长度的二元零度公式与极小长度的交错判据。 |
| [引理 4](Math0018/07_final/treewords.tex#L406) | [two_arm](Formalization/Math0018/Arms/Comparison.lean) | 对可测边界函数逐系数比较，保留原文的因子 `1/3`。 |
| [推论 5](Math0018/07_final/treewords.tex#L461) | [ArmMerge.strict、ArmMerge.words](Formalization/Math0018/Arms/Merge.lean) | 双臂合并的严格增益同时适用于软权重和词计数。 |
| [引理 6](Math0018/07_final/treewords.tex#L494) | [two_reserved](Formalization/Math0018/ReservedSites.lean) | 两个保留位置。计算中用空位次数 `m-k`，生成函数处还原为活跃次数 `k`。 |
| [引理 7](Math0018/07_final/treewords.tex#L514) | [three_gain、two_gain](Formalization/Math0018/Arms/Local.lean)、[three_upper、two_upper](Formalization/Math0018/Arms/LocalUpper.lean) | 两种局部操作的下界和上界，参数为 `λ / 2^18`。 |
| [引理 8](Math0018/07_final/treewords.tex#L624) | [one_interaction](Formalization/Math0018/LogCost.lean) | 增加一条相互作用边的对数代价和稀疏误差。 |
| [定理 9](Math0018/07_final/treewords.tex#L736) | [J_one](Formalization/Math0018/Beta.lean)、[cycle_type_estimate](Formalization/Math0018/TypeEstimate.lean) | Beta 权重及所有 `1 ≤ k < m` 的一致误差。 |
| [定理 10](Math0018/07_final/treewords.tex#L872) | [max_asymptotics](Formalization/Math0018/NearMaximum.lean)、[uniform_refined_stability、near_maximum_iff_littleO](Formalization/Math0018/UniformMaximum.lean)、[maximizer_core](Formalization/Math0018/Maximum.lean) | 两个最大值渐近式、稳定性、近极大等价条件和精确极大者的界。 |
| [定理 11](Math0018/07_final/treewords.tex#L1002) | [eventual_classification_iso、distinct_even](Formalization/Math0018/Classification.lean) | 固定 `k` 后充分大阶的完整同构分类。`k = 1` 的偶数阶有两类，`k ≥ 2` 的偶数阶只有一类。 |

§7 开头的星形公式 [J_of_isStar](Formalization/Math0018/RefinedStar.lean) 给出 `k < m` 时 `Jₖ = (m+k)! / k!`。证明把单次出现的位置落在同一面上的非交叉弦图与起点集合建立双射，见 [Circular.family_card](Formalization/Math0018/CircularPairs.lean)。`J_transposition` 证明 `k=m-1` 时任意树都有 `Jₖ = Hₖ`。

其他入口：[图 1 两棵树的计数、度数及直径](Formalization/Math0018/Spiders.lean)、[单目标比较](Formalization/Math0018/ExtraSingle.lean)、[有限阶反例及分类起点下界](Formalization/Math0018/ExtraTable.lean)、[runner_up](Formalization/Math0018/RunnerUp.lean)、[六边路径计数](Formalization/Math0018/PathRow.lean)。图 1 使用[已证明正确的前缀计数递推](Formalization/Math0018/FiveCorrect.lean)，六边路径使用生成函数的有理系数递推。[Seven.reversal](Formalization/Math0018/Seven.lean) 对七顶点的 `S(2,2,2)` 和路径证明 `H₂` 前小后大，而限制到循环型 `(5,1,1)` 时分别为 `54,768` 和 `48,048`。这些数值都通过内核计算。`runner_up` 把非路径极大者限制到只有一个三度分叉的树。具体最优臂长和所有 `k` 的最早分类起点仍是论文提出的问题。

## 3. ReuleauxStability

[PDF](ReuleauxStability/07_final/reuleaux.pdf) · [原稿](ReuleauxStability/07_final/reuleaux.tex) · [入口](Formalization/ReuleauxStability.lean) · [检查](Audit/ReuleauxStability.lean)

命名空间 `Reuleaux`。[Body](Formalization/ReuleauxStability/Support.lean) 是 `ConvexBody ℂ`，面积取二维 Lebesgue 测度。[Motion](Formalization/ReuleauxStability/Orbit.lean) 使用全部欧氏等距变换。角度在 `[0,π]` 上按模 `π` 的较短距离计算。小量展开用归一化余项的单侧极限表达。

| 原文 | Lean 入口 | 内容 |
|---|---|---|
| [定理 1.1](ReuleauxStability/07_final/reuleaux.tex#L81) | [theorem_1_1、inverse_expansion](Formalization/ReuleauxStability/Main.lean)、[pentagon_infima](Formalization/ReuleauxStability/Examples.lean) | 小距离层的最小值存在，两条锐展开、五边形锐性及反演展开。 |
| [引理 2.1](ReuleauxStability/07_final/reuleaux.tex#L173) | [lemma_2_1、all_sectors_iff、consecutive_nodes](Formalization/ReuleauxStability/MatchingStatement.lean) | 刚体匹配、三维切空间、节点自由度和二阶线性化误差。 |
| [定理 3.1](ReuleauxStability/07_final/reuleaux.tex#L262) | [theorem_3_1、angular_pentagons](Formalization/ReuleauxStability/AngularConcentration.lean) | 一阶下极限、集中判据和每个方向的五边形实现。 |
| [引理 4.1](ReuleauxStability/07_final/reuleaux.tex#L389) | [lemma_4_1](Formalization/ReuleauxStability/SixLayers.lean) | 六层紧性、矩和能量。 |
| [引理 4.2](ReuleauxStability/07_final/reuleaux.tex#L428) | [lemma_4_2](Formalization/ReuleauxStability/AdjacentLimit.lean)、[lemma_4_2_local](Formalization/ReuleauxStability/LocalWeakStar.lean) | 相邻两层的截断上界。 |
| [引理 5.1](ReuleauxStability/07_final/reuleaux.tex#L501) | [sharp_profile](Formalization/ReuleauxStability/SharpProfile.lean)、[density_profile](Formalization/ReuleauxStability/Density.lean) | 测度和密度两种形式，包括几乎处处的等号条件。 |
| [定理 5.2](ReuleauxStability/07_final/reuleaux.tex#L560) | [theorem_5_2](Formalization/ReuleauxStability/Selection.lean) | 二阶上极限以及两种尺度下的密度和一阶矩收敛。 |
| [推论 5.3](ReuleauxStability/07_final/reuleaux.tex#L628) | [angular_corollary_5_3](Formalization/ReuleauxStability/AngularTails.lean)、[matched_angular_criteria](Formalization/ReuleauxStability/MatchedCriteria.lean) | 同一个节点选择须对所有固定 `R > 1` 满足尾量判据。与定理 3.1 共用同一刚体匹配。 |
| [命题 7.1](ReuleauxStability/07_final/reuleaux.tex#L807) | [proposition_7_1](Formalization/ReuleauxStability/SymmetricStrips.lean) | 三重对称类的锐下斜率、全局上界及局部锐性。 |

另见[双内部法向的七边形](Formalization/ReuleauxStability/TwoNormals.lean)、[第三层和单一截断半径反例](Formalization/ReuleauxStability/Examples.lean)、[内切半径](Formalization/ReuleauxStability/Inradius.lean)。

## 4. IntervalLemniscates

[PDF](IntervalLemniscates/07_final/intervals.pdf) · [原稿](IntervalLemniscates/07_final/intervals.tex) · [入口](Formalization/IntervalLemniscates.lean) · [检查](Audit/IntervalLemniscates.lean)

命名空间 `IntervalLemniscates`。`K` 是有限个互不相交的非退化闭区间之并，对数容量为一。[capacity_from_log、bands_log_energy_maximizer](Formalization/IntervalLemniscates/LogEnergy.lean) 将截断定义和双重对数能量积分联系起来。[平衡概率](Formalization/IntervalLemniscates/EnergyMaximizer.lean) 由能量极值刻画，[唯一性](Formalization/IntervalLemniscates/BandUniqueness.lean) 保证各定理使用同一测度。[多项式表述](Formalization/IntervalLemniscates/PolynomialStatements.lean) 接受 `ℂ[X]`，`roots_poly` 和 `zerosIn_eq` 把根元组转成 `Polynomial.roots` 的多重集计数。

| 原文 | Lean 入口 | 内容 |
|---|---|---|
| [定理 1.1](IntervalLemniscates/07_final/intervals.tex#L73) | [theorem_1_1](Formalization/IntervalLemniscates/BandOrders.lean)、[theorem_1_1_polynomial](Formalization/IntervalLemniscates/PolynomialStatements.lean#L70) | `n ≥ 2`，`0 ≤ b ≤ 1`，两个极小值均取到，面积和实长度的上界由同一多项式实现。 |
| [定理 1.2](IntervalLemniscates/07_final/intervals.tex#L91) | [theorem_1_2](Formalization/IntervalLemniscates/BandRigidity.lean)、[theorem_1_2_for](Formalization/IntervalLemniscates/FixedEquilibrium.lean)、[theorem_1_2_polynomial](Formalization/IntervalLemniscates/PolynomialStatements.lean#L90) | 同一端点和连通分量中的圆盘及根数、端点邻域上界、局部正偏差和全体实区间的偏差界。 |
| [引理 2.1](IntervalLemniscates/07_final/intervals.tex#L199) | [lemma_2_1](Formalization/IntervalLemniscates/Density.lean) | 构造测度的质量、区间上常势及势增量下界。 |
| [引理 3.1](IntervalLemniscates/07_final/intervals.tex#L306) | [lemma_3_1](Formalization/IntervalLemniscates/BandsEquilibrium.lean) | 平衡密度和 Green 函数。 |
| [引理 3.2](IntervalLemniscates/07_final/intervals.tex#L343) | [lemma_3_2、CollarEstimates](Formalization/IntervalLemniscates/BandCollar.lean) | 法向导数、Poisson 延拓、余项、梯度及迹估计。角坐标见 [angle_poisson、angle_kernel_bounds](Formalization/IntervalLemniscates/AngleFormulas.lean)。 |
| [引理 4.1](IntervalLemniscates/07_final/intervals.tex#L417) | [lemma_4_1](Formalization/IntervalLemniscates/BandDepth.lean) | 亏损量下界与深点。 |
| [引理 4.2](IntervalLemniscates/07_final/intervals.tex#L484) | [lemma_4_2](Formalization/IntervalLemniscates/BandFinite.lean) | 有限次数的代价。 |
| [引理 4.3](IntervalLemniscates/07_final/intervals.tex#L531) | [lemma_4_3](Formalization/IntervalLemniscates/PolynomialResults.lean) | 任意正水平下的半圆盘。 |
| [推论 4.4](IntervalLemniscates/07_final/intervals.tex#L574) | [corollary_4_4](Formalization/IntervalLemniscates/BandWidth.lean)、[corollary_4_4_polynomial](Formalization/IntervalLemniscates/PolynomialCorollaries.lean#L74)、[chebyshev_width](Formalization/IntervalLemniscates/Chebyshev.lean) | 实区间最大长度的下界及 Chebyshev 例。 |
| [引理 6.1](IntervalLemniscates/07_final/intervals.tex#L746) | [lemma_6_1](Formalization/IntervalLemniscates/BulkCost.lean)、[IsExample.bulk](Formalization/IntervalLemniscates/PolynomialResults.lean#L70) | 原稿所取参数下，内部覆盖圆盘的面积和至多为 `104π/n²`，其余部分在两端圆盘内。 |
| [定理 6.2](IntervalLemniscates/07_final/intervals.tex#L774) | [theorem_6_2](Formalization/IntervalLemniscates/ModelExamples.lean)、[theorem_6_2_polynomial](Formalization/IntervalLemniscates/PolynomialModel.lean#L50)、[lobe_quadrature](Formalization/IntervalLemniscates/Quadrature.lean) | 两端放大后的对称差面积收敛、上界常数和形状积分。 |
| [定理 7.1](IntervalLemniscates/07_final/intervals.tex#L884) | [theorem_7_1](Formalization/IntervalLemniscates/SharpModel.lean)、[theorem_7_1_polynomial](Formalization/IntervalLemniscates/PolynomialModel.lean#L86) | 两端计数偏差模型内的两个锐极限，以及达到极限时参数的必要尺度。 |

`[-2,2]` 的容量归一化是 [capacity_standard](Formalization/IntervalLemniscates/EnergyIdentity.lean)。§2 的构造另见[最左区间上的测度替换](Formalization/IntervalLemniscates/ReplacementCover.lean)和[任意紧实支撑上的复势截断](Formalization/IntervalLemniscates/ComplexTruncation.lean)。一般区间并下界还使用逐区间扫掠和有限差分。另有[单根且全在区间内部时的下确界](Formalization/IntervalLemniscates/PolynomialCorollaries.lean)和[连通分量的可缩性与单连通性](Formalization/IntervalLemniscates/ComponentTopology.lean)。定理 6.2 给出无限制问题的上界；定理 7.1 的锐常数带有原文的模型限制。[CountBound.line_estimates](Formalization/IntervalLemniscates/LineGlobal.lean) 给出 §7 的全直线平方积分估计和导数界。

## 阅读范围

按论文的数学命题复核，允许等价表述和不同证明路线。文献回顾、未决问题、早期附件的执行日志和穷举脚本的运行次数不作为 Lean 定理。所有证明依赖均以 Lean 读取的声明为准；检查程序不能自动判断自然语言和形式化命题是否等价。

额外复算：第一篇原附件的 `jets.py` 和 `capacities.py` 分别检查了 52 组多项式计算和 597,780 组容量输入，输出均与所附日志一致。第二篇原附件的 `check.py` 通过全部精确比较。这些 Python 程序独立于 Lean 证明；第三、四篇的浮点演示未列入本次复验。
