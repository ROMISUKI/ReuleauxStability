Duration: 5m53s
Command exited with code 0.

Command output:
Job codex-261229045131-fc7eb1 started (target=codex, access=readonly, permissions=unrestricted, model=gpt-6.3-astra, effort=xhigh).
Collect with: cospan wait codex-261229045131-fc7eb1
# Job codex-261229045131-fc7eb1 (target=codex, readonly, status=done, session=01a2c023-c308-7f12-aec5-a545f598b3d4)
<!-- interactive_resume: codex resume 01a2c023-c308-7f12-aec5-a545f598b3d4 -->

Status: DONE

# ReuleauxStability 数学忠实性审计

**结论：9 项编号命题全部获得实质覆盖，未发现偷换数学对象、遗漏关键量词、错误常数、额外实质性假设或空真命题。**

| 审计分类 | 数量 |
|---|---:|
| `EXACT_MATCH` | 4 |
| `EQUIVALENT_REFORMULATION` | 5 |
| `PARTIAL_OR_STRONGER_HYPOTHESIS` | 0 |
| `MISMATCH_OR_VACUOUS` | 0 |

本次按数学语义分类。展开定义即可得到原命题的归入精确匹配，需要合并多个声明、转换坐标或改写渐近表达式的归入等价重述。

**审计范围与限制**：全程只读。已核对原稿与 Lean 包内论文副本的 SHA-256，两者一致。检查了全部 125 个子模块的导入覆盖关系、核心定义、九项声明及相关证明。当前 Lean 包缺少 `.lake` 构建目录，因此未重新编译，公理检查部分依据经过校验的已有记录。

以下 Lean 文件均相对于 `AI4MATH-Lean4/Formalization/ReuleauxStability/`，声明统一属于 `Reuleaux` 命名空间。`R` 表示 [Audit/results.txt](X:/AI4MATH/AI4MATH-Lean4/Audit/results.txt) 中保存的完整 Lean `#check` 类型输出。

---

## 一、核心数学定义

| 对象 | Lean 定义及证据 | 审计结论 |
|---|---|---|
| 平面凸体 | `Support.lean:11`，`abbrev Body := ConvexBody ℂ` | 忠实。复平面采用实欧氏结构，凸体非空、紧、凸。单位等宽排除了空内部的退化情形。 |
| 支撑函数 | `Support.lean:12,24–28`，`Regularity.lean:11–12` | `supp` 是实内积的上确界，另证最大值取得。`angular` 使用 \(e^{i\theta}\)。 |
| 单位等宽 | `Support.lean:13`，`Regularity.lean:45` | 对**所有单位方向**要求 \(h(u)+h(-u)=1\)，与论文完全一致。 |
| 面积差 \(\Delta\) | `Support.lean:14`，`Sections.lean:147–158`，`Area.lean:79–80` | 使用真正的二维 Lebesgue 测度，减去 \((\pi-\sqrt3)/2\)。没有相对面积归一化。 |
| 勒洛三角形 | `Triangle.lean:11–13,22–27,32–40,148` | 三个单位闭圆盘的交，圆心构成单位等边三角形，已证明等宽。 |
| 三角形面积 | `Rigidity.lean:87`，`triangle_area` | 明确证明 `volume.real (triangle : Set ℂ) = (π-√3)/2`。 |
| 刚体变换 | `Orbit.lean:10,13–17`，`Motion.lean:55–62` | `Motion` 包含全部欧氏等距双射，包括反射。`place` 是其中的旋转和平移参数化。 |
| Hausdorff 距离 | `Support.lean:89–90`，`Motion.lean:73–74` | 已证明 Mathlib 的 Hausdorff 距离等于支撑函数的一致距离。 |
| 轨道距离 \(d\) | `Orbit.lean:126–132`，`Triangle.lean:40,176–177` | 对全部 `Motion` 取下确界，另证下确界取得，故等于论文的最小值。 |
| 勒洛五边形 | `Arcs.lean:10–23,95` | 用边界接触点的半径零、半径一轨迹交替刻画。严格递增的切换角排除零长度弧。 |
| 曲率差与角集中 | `CurvatureData.lean:10–13,27–30`，`AngularLaw.lean:10–15`，`AngularConcentration.lean:10–11,31–32` | 曲率差、权重、概率归一化、模 \(\pi\) 短距离及最小平均距离全部吻合。 |

### 1. 反射问题已明确解决

实际定义为

```lean
abbrev Motion := ℂ ≃ᵢ ℂ
def orbitDist (T K : Body) := ⨅ g : Motion, dist K (moved T g)
```

更重要的是，`FixedFit.lean:11–36` 证明了镜面对称性及以下声明。

```lean
theorem copies (g : Motion) :
    ∃ φ ∈ Icc (-L) L,
      moved triangle g = moved triangle (place φ (g 0))
```

因此，即使把勒洛三角形的轨道限制到保向刚体变换，所得 \(d\) 也完全相同。论文第 69 行的说明获得直接形式化。

### 2. 五边形族确实具有五条单位圆弧

`Arcs.lean:15–18` 的定义要求半周内五段严格正长度的轨迹依次具有半径 \(0,1,0,1,0\)。`Trace.opposite` 将另一半周的半径变为 \(1-r\)，合计恰有五条单位圆弧。

论文第 705–716 行的特定构造也得到覆盖。

- `Strips.lean:98–99,133–158` 给出补偿方程及 `splitBody`。
- `Pentagon.lean:131–149` 给出精确弧段及 `split_pentagon`。
- `EndpointTail.lean:17–19` 验证三个实际曲率差测度。

相应弧长为 \(s,s,L-s+b_s,L-s+b_s,L-2b_s\)，与原稿一致。

### 3. 角概率测度归一化正确

`AngularLaw.lean:13–15` 使用 \((SM)^{-1}\)，而 `Spread.lean:10` 定义 `wt x := S*w x`，两处的 \(S\) 正好抵消，获得论文的

\[
d\mu(jL+s)=\frac{w(s)q_j(s)}{M}\,ds.
\]

`Spread.lean:14` 与 `AngularLaw.lean:10` 给出

\[
\delta(x,y)=\min(|x-y|,\pi-|x-y|).
\]

`angular_support`、`matched_probability` 和 `angular_minimum` 分别证明支撑范围、概率性质和最小值取得。使用 \([0,\pi]\) 表示角商空间是有效的等价实现。

---

## 二、九项编号命题逐项审计

下表同时引用**源代码中的完整声明位置**和**Lean 展开后的精确类型记录**，便于逐项复核隐式参数及量词。

| 论文命题 | Lean 声明及精确签名位置 | 分类 |
|---|---|---|
| 定理 1.1，TeX:81–91 | `theorem_1_1` — `Main.lean:63–69`；`pentagon_infima` — `Examples.lean:91–93`。R:4307–4324,5259–5263 | `EQUIVALENT_REFORMULATION` |
| 引理 2.1，TeX:173–184 | `lemma_2_1` — `MatchingStatement.lean:153–158`；`all_sectors_iff`:41–44；`consecutive_nodes`:97–98。R:4073–4084,4096–4109 | `EQUIVALENT_REFORMULATION` |
| 定理 3.1，TeX:262–271 | `theorem_3_1` — `AngularConcentration.lean:71–78`；`angular_pentagons`:86–92。R:4491–4512 | `EQUIVALENT_REFORMULATION` |
| 引理 4.1，TeX:389–396 | `lemma_4_1` — `SixLayers.lean:157–163`；`layer_data_local` — `LocalWeakStar.lean:108–110`。R:4712–4723,4760–4764 | `EQUIVALENT_REFORMULATION` |
| 引理 4.2，TeX:428–440 | `lemma_4_2` — `AdjacentLimit.lean:112–117`；`lemma_4_2_local` — `LocalWeakStar.lean:78–86`。R:4741–4753,4769–4783 | `EQUIVALENT_REFORMULATION` |
| 引理 5.1，TeX:501–510 | `density_profile` — `Density.lean:77–83`；`sharp_profile` — `SharpProfile.lean:115–119`。R:4836–4840,4845–4851 | `EXACT_MATCH` |
| 定理 5.2，TeX:560–570 | `theorem_5_2` — `Selection.lean:205–213`；`matched_selection`:180–182。R:4985–5002 | `EXACT_MATCH` |
| 推论 5.3，TeX:628–634 | `angular_corollary_5_3` — `AngularTails.lean:104–112`；`matched_angular_criteria` — `MatchedCriteria.lean:10–20`。R:5110–5144 | `EXACT_MATCH` |
| 命题 7.1，TeX:807–812 | `proposition_7_1` — `SymmetricStrips.lean:114–119`；`threefold_measures`:122–126。R:5479–5496 | `EXACT_MATCH` |

### 1. 定理 1.1 — 两项锐渐近展开

关键类型原文为

```lean
Tendsto (fun t => (leading*t-minArea t)/√t^3)
  (𝓝[>] 0) (𝓝 beta)
```

以及

```lean
Tendsto (fun t => (leading-minRatio t)/√t)
  (𝓝[>] 0) (𝓝 beta)
```

- `Compactness.lean:85–91` 的 `minArea` 取遍所有等宽且 \(d=t\) 的凸体。
- `Leading.lean:10–12` 的 `minRatio` 严格采用 \(0<d\le\rho\)。
- `Main.lean:64–65` 明确给出极小元及其对全部竞争者的最小性，还覆盖 \(t=0\)。
- `Examples.lean:67–93` 将两个下确界分别限制到真正的勒洛五边形，并证明同一组展开。

因此没有把“渐近锐性”误写成“某个五边形在每个距离层上精确最优”。后者仍是论文第 862–864 行的开放问题。

附带的反演展开 `inverse_expansion`（`Main.lean:72,87–88`）亦正确，系数等于 \(\beta c^{-5/2}\)。

### 2. 引理 2.1 — 匹配与切空间

`lemma_2_1` 给出所有整数切换节点上的匹配，并明确量化

\[
d\le L/48,\qquad \|f\|_\infty\le245d,\qquad
|d-D(f)|\le Cd^2.
\]

这里 \(C\) 在对凸体的全称量词之前选取，具有论文要求的一致性。

`MatchingStatement.lean:110–114,131–132` 以全实轴上的一致范数定义 `tangentDistance`，并证明其与三扇区拟合量一致。

`all_sectors_iff` 的右侧精确为

```lean
∃ u v φ : ℝ, ∀ x,
  f x = u*cos x + v*sin x + φ*deriv H x
```

`SectorODE.lean:12–17` 仅在开扇区要求二阶微分方程，未额外要求跨节点导数连续。`consecutive_nodes` 给出任意三个连续节点值的存在唯一性。

**全部子结论覆盖。**

### 3. 定理 3.1 — 一阶极值序列

`theorem_3_1` 的输入为任意序列

```lean
(K : ℕ → Body) (h : ∀ i, UnitWidth (K i))
(p : ∀ i, 0 < d (K i))
(t : Tendsto (fun i => d (K i)) atTop (𝓝 0))
```

结论同时包含下极限界与集中充要条件。

值得注意的是，主声明内部出现了 `∃ m : ℕ → Motion`。仅阅读这一条声明，确实可能怀疑匹配选择受到限制。

但 `MatchedCriteria.lean:10–20` 的 `matched_angular_criteria` 明确以**任意给定的** `g : ℕ → Motion` 为参数，在最终节点匹配且趋近参考三角形的条件下证明同一充要关系，消除了此疑点。

`angular_pentagons` 对每个 `z ∈ Icc 0 π` 构造五边形序列，并要求

```lean
Tendsto (fun i => meanGap (K i) z) atTop (𝓝 0)
```

故覆盖固定参考三角形下的每个集中方向，包括切换点。

### 4. 引理 4.1 — 六层紧性、矩与能量

`SixLayers.lean:102–108` 的 `LayerData` 明确包含

- 三组质量相等，配对为 \((0,5),(2,1),(4,3)\)；
- `∑ i, P (distribution (g i)) ≤ 1`；
- `loss / layerScale^3` 收敛到六个 `I` 之和。

`loss` 正是 \(Q\)，`layerScale` 正是 \(\sqrt{2SM}\)。

两个容易遗漏的问题均已解决。

1. `lemma_4_1` 使用 `StrictMono φ` 提取共同子序列，六层共享同一个子序列。
2. `layer_data_local` 对任意给定的局部弱星极限证明 `LayerData`，因此结论并不限于某个特别选择的极限。

`LocalWeakStar.lean:13–27` 证明局部测试与全半轴测试在一致有界条件下的转换。`CurvatureData.lean:103–108` 则证明实际重标度密度与原文零延拓函数几乎处处相同。

### 5. 引理 4.2 — 相邻两层截断上界

`AdjacentLimit.lean:11–14` 的定义为

```lean
def stripQuotient (μ ν : Measure ℝ) (R s : ℝ) :=
  let α := core μ (R*s)
  let β := core ν (R*s)
  (leading*D (v α) 0 (v (rev β)) - (W α+W β))/s^3
```

这正是论文的 \((cD(f_R)-M_R)/\epsilon^3\)。

`lemma_4_2_local` 的上界为

\[
\frac{J(g_1^R)+J(g_2^R)}2
-\bigl(P(g_1^R)+P(g_2^R)\bigr)B(X,Y).
\]

- 两侧截断一阶矩分别严格为正。
- `TruncatedEndpoint` 采用几乎处处意义的最小右端点。
- `adjacent_endpoint_bound`（`LocalWeakStar.lean:93–101`）另证端点存在。
- **没有要求两条截断带满足匹配方程，也没有要求截断质量相等。**

`Half μ := μ ≤ box (L/2)`（`Halves.lean:12`）表达原文所用的近半扇区及密度上界。对固定有限 \(R\)，最终 \(R\epsilon<L/2\)，不会损失原命题的适用范围。

### 6. 引理 5.1 — 锐剖面不等式及取等条件

`Density.lean:13–16` 精确规定可测性、几乎处处 \(0\le g\le1\) 和本质右端点。

`density_profile` 的核心结论为

```lean
let p := Real.sqrt (P (distribution g) + P (distribution f))
let E := objective (distribution g) (distribution f) X Y
E ≤ gamma * p^3 ∧ (E = gamma * p^3 ↔
  g =ᵐ[halfLine] (Icc 0 p).indicator 1 ∧
  f =ᵐ[halfLine] (Icc 0 p).indicator 1)
```

`SharpProfile.lean:9–12` 和 `Moments.lean:8–10` 展开后恰好得到论文的 \(B,I,J,P,\gamma\)。

这里等质量指未加权质量，且严格为正。取等条件是双向的几乎处处相等，完整覆盖原文。

### 7. 定理 5.2 — 二阶选择

`Selection.lean:207–213` 的关键结论为

```lean
limsup (fun i => (gain (K i) : EReal)) atTop ≤ beta
```

以及达到极限时，同一组重标记满足

```lean
Selected atTop T (fun i => layerScale (moved (K i) (g i))) ∧
Selected atTop T (fun i => distanceScale (K i))
```

`Selection.lean:55–66` 的 `Selected` 明确逐层给出完整 \(L^1(\mathbb R_+)\) 收敛和一阶矩收敛。

| 层 | 密度极限 | 一阶矩极限 |
|---|---|---:|
| 选中节点的两侧 | \(\mathbf1_{[0,1]}\) | 各 \(1/2\) |
| 其余四层 | \(0\) | 各 \(0\) |

`SelectionScale.lean:10–14` 的 `Relabel` 仅允许三个循环节点选择。`matched_selection` 对任意合格匹配成立，且结论涉及**整个序列**，没有弱化为子序列收敛。

### 8. 推论 5.3 — 二阶尾量充要条件

`AngularTails.lean:109–112` 原文如下。

```lean
(Tendsto (fun i => gain (K i)) atTop (𝓝 beta) ↔
  ∃ z : ℕ → ℝ, (∀ i, SwitchAngle (z i)) ∧ ∀ R : ℝ, 1 < R →
    Tendsto (fun i => (angularLaw (A i)).real
      {x | R*√(2*d (K i)) < angularGap (z i) x} /
      √(d (K i))) atTop (𝓝 0))
```

全部敏感量词正确。

- \(\exists z_n\) 位于 \(\forall R>1\) 之前。
- 每个 \(z_n\) 必须是切换节点。
- 半径为 \(R\sqrt{2d}\)。
- 尾事件采用严格大于。
- 尾概率除以 \(\sqrt d\) 后趋零。
- 必要性和充分性均成立。

`MatchedCriteria.lean:10–20` 保证该判据与定理 3.1 使用同一匹配。

另外，`Examples.lean:200–202,221–224` 还形式化了排除 \(R=1\) 和单一固定半径不足的反例。

### 9. 命题 7.1 — 三重对称及全局反向界

`SymmetricStrips.lean:114–119` 的完整声明为

```lean
theorem proposition_7_1 :
    (∀ K : ℕ → Body, (∀ i, UnitWidth (K i)) →
      (∀ i, Threefold (K i)) →
      (∀ i, 0 < d (K i)) →
      Tendsto (fun i => d (K i)) atTop (𝓝 0) →
        3/(1+S) ≤ liminf (fun i => excess (K i)/d (K i)) atTop) ∧
    (∀ K : Body, UnitWidth K → excess K ≤ 3*d K) ∧
    SharpThreefold centered (3/(1+S)) ∧
    SharpThreefold symmetricEnds 3
```

`Symmetry.lean:12–13` 允许任意旋转中心。`SharpThreefold`（`SymmetricStrips.lean:85–89`）要求实际三重对称等宽体、最终正距离、距离趋零及比值趋于指定常数。

因此锐下斜率、任意等宽体的全局上界、三重对称类中的两个锐性构造均完整成立。

---

## 三、隐藏陷阱专项核查

### 常数与符号

| 数学量 | Lean 实现 | 证据 | 结论 |
|---|---|---|---|
| \(L=\pi/3\) | `π / 3` | `Sector.lean:8` | 正确 |
| \(S=\sqrt3/2\) | `sin L`，另证 `S_eq` | `Sector.lean:9,22` | 正确 |
| \(k=1/\sqrt3\) | `1/(2*S)` | `Strips.lean:13,17` | 正确 |
| \(c=2/\sqrt3\) | `leading := 2/√3` | `Slope.lean:10–12` | 正确 |
| \(\gamma=(2-\sqrt3)/3\) | `gamma` | `SharpProfile.lean:10` | 正确 |
| \(\beta=2^{3/2}\gamma\) | `(√2)^3 * gamma` | `Cubic.lean:9` | 正确 |
| \(N(X,Y)\) | `√(X^2 + X*Y + Y^2)` | `Profile.lean:9` | 正确 |
| \(B(X,Y)\) | `(X+Y)/6 + N X Y/3` | `SharpProfile.lean:9` | 正确 |
| 二阶商 | `(leading*d K - excess K)/√(d K)^3` | `SharpFamily.lean:10` | 正确 |

独立代数复核也得到

\[
cd(K_s)-\Delta(K_s)
=\bigl(1-k(1+k)\bigr)s^3+O(s^4)
=\gamma s^3+O(s^4).
\]

由于 \(d(K_s)\sim s^2/2\)，相应二阶商趋于 \(2^{3/2}\gamma\)。符号和系数一致。

### 极限、量词与空真性

| 检查点 | 结果 |
|---|---|
| 实变量右极限 | `𝓝[>] 0` 在 R:4317–4324 明确展开为 `nhdsWithin 0 (Set.Ioi 0)`。 |
| 序列趋零 | 全称量化任意 \(K:\mathbb N\to Body\)，并明确要求正距离。 |
| 实数 `liminf` | `Slope.lean:82–87`、`Symmetry.lean:187–192` 明确建立上下有界性。 |
| 二阶 `limsup` | 使用 `EReal`，避免无下界序列造成实数上极限语义问题。 |
| 概率归一化 | `AngularConcentration.lean:65–69` 从节点匹配及 \(d>0\) 推出 \(M>0\)。 |
| 距离层非空 | `Levels.lean:77–79` 给出最小元，`SharpFamily.lean:72–73` 给出五边形族的距离层实现。 |
| 空真风险 | `split_gain`、`angular_pentagons`、`threefold_sharp`、`ends_sharp` 均给出实际几何见证。 |

---

## 四、Lean 证明完整性与审计边界

[Audit/ReuleauxStability.lean:637–659](X:/AI4MATH/AI4MATH-Lean4/Audit/ReuleauxStability.lean#L637) 按模块遍历声明并收集传递公理依赖，包括私有声明和生成的辅助声明。

本次只读复核结果如下。

- 125 个子模块全部可由正式入口传递导入。
- 289 个 `#check` 与 289 个 `#print axioms` 名称配对一致。
- 已有记录中的 289 项公理报告均仅包含 `propext`、`Classical.choice`、`Quot.sound`。
- 130 个相关文件的 SHA-256 与包内清单一致。
- 未在正式证明源码中发现 `sorry`、`admit`、自设公理或 `native_decide`。

[R:5533–5534](X:/AI4MATH/AI4MATH-Lean4/Audit/results.txt#L5533) 记录了 126 个模块、2,222 个声明、1,814 个定理声明的审计通过结果。

**唯一需要区分的是版本说明。** 论文 `reuleaux.tex:888–895` 所述仅形式化部分引理 5.1，针对的是早期 supplement。当前 `AI4MATH-Lean4` 独立证明包已明显超出该覆盖范围，索引 `LEAN_PROOFS.md:3` 已对此作出区分。

## 最终裁决

**数学命题忠实性通过，9/9。** `LEAN_PROOFS.md` 第 3 节对九项编号结果的覆盖描述有源码依据。未发现需要降级为部分形式化或条件性形式化的编号命题。

本次结论属于独立源码与声明语义审计。已有内核验收记录通过一致性核对，但本次未重新执行 Lean 编译。未修改任何文件。
Job diagnostics (tail, up to 8192 bytes). Full log: C:\Users\段小段\.cospan\trajectories\AI4MATH-c0a3c7fe6bca165f\jobs\codex-261229045131-fc7eb1.log
[cospan] worker started codex-261229045131-fc7eb1 pid=53832
2026-12-29T04:51:38.873247Z ERROR codex_skills_extension::host_service: failed to install system skills: io error while write system skill file: 系统找不到指定的路径。 (os error 3)
[cospan] target=codex model=gpt-6.3-astra effort=xhigh permissions=unrestricted duration=351.5s session=01a2c023-c308-7f12-aec5-a545f598b3d4

