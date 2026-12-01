# P01 作者稿与 Lean 定理的逐项对应

2026 年 11 月 30 日核查。作者稿正文及附录共有 22 条具名结果，单趟命题另有两个同义标签。计数对象是均匀排列上实际执行的普通插入，右移数和比较数各自独立取最小值。当前源码位于仓库的 `Shellsort` 和 `P01Proofs` 目录。

本表对应的 23 页作者版 PDF 的 SHA-256 为 `1d6541fb744580afa3be31d65dfa1e219bbc42fb6d61cd077b3a7e3926ab88bc`，匿名版为 `8e018e0ff44e9e8cd366316fcebf22fef558bd6dc186496ffc838869e0129b02`。

以下按文章标签列出 Lean 源模块和声明短名。前缀为文件名，点后为声明短名。部分论文断言包含计算值、紧性和两个计数器的等价表述，相应行保留组成这些断言的各个入口。

| 论文标签 | Lean 入口 | 逐条核实 |
| --- | --- | --- |
| `thm:jk-error` | `FirstConjecture.first_conjecture` | 任意正互素 h,g，未要求 g<h 或 h<n。真实末趟误差常数 π²/(2√3)。`arcScale` 在 m=⌊n/h⌋=0 取 1，在 m≥1 取 min(1,π²g²/(6m))。 |
| `p1-thm:gap-families` | `F09OrderFinite.order_optimal_iff_finite`、`comparison_order_optimal_iff_finite` | 两种计数分别与同一组双边尺度和有界公因数等价。对最终合法的族从首个合法项开始重编号。 |
| `thm:assembly` | `VerifiedMinimum.verified_unrestricted_rate`、`F09CertificateKnots.verified_kappa_precise`、`F09Verified.verified_optimal_gap_families`、`F09DivisorTwo.verified_noncoprime_minimizers_divisor_two` | 绝对余项 O(n⁵ᐟ⁴)；κ 下端包含、上端严格；最优族同时需要最终互素及到最优集的距离趋零。 |
| `prop:crit` | `CompactCost.compact_cost_bound`、`F09CriticalResults.actual_critical_uniform`、`F09PhaseIntegrationFinal.actual_threePass_critical_law` | d 是任意固定正整数，h=dH、g=dG、H 与 G 互素。单一常数同时作用于给定矩形中两种实际总费用；未归一化 n⁵ᐟ⁴ 等价于归一化 n⁻¹ᐟ⁴。 |
| `lem:second-window` | `F09SecondLimit.uniform_second_bounds`、`F09SecondAverage.double_positiveCount` | 正步长 g≤h，实际第二趟，ρ=h/g。两个独立同分布二项之差的正部均值等于绝对一阶矩的一半。 |
| `cor:jk-sign` | `SignedRectangle.signed_rectangle`、`ReferenceRate.Jinf_identity`、`ReferenceRate.psi_rate` | 对每个正紧矩形，存在同一阈值及正常数，同时控制其内所有合法互素表。时钟使用 ⌊n/h⌋/g²；未归一化亏量严格为正，同时与 n³ᐟ²、g³h³ᐟ² 同阶。 |
| `prop:interval` | `F09CertificateKnots.verified_kappa_precise`、`verified_noncoprime_separation`、`F09Verified.verified_variational_shapes` | κ 的有理端点为 60822153/10⁸、60827485406/10¹¹。所有 d≥2 及正 a,b 的下界为 61546/10⁵。完整极小参数集非空且紧。 |
| `cor:noncoprime` | `VerifiedMinimum.verified_noncoprime_rate`、`DivisorTwoAttainment.divisor_two_attained`、`DivisorTwoTrial.divisor_two_enclosure`、`F09NoncoprimeCost.verified_exact_minimizers_coprime`、`F09DivisorTwo.verified_noncoprime_minimizers_divisor_two` | 非互素极小值从 n≥5 定义，渐近系数 κ₂∈[0.61546,0.63837)，κ₂−κ>0.00718514594。逐一覆盖两类优化问题中的所有并列最优表。 |
| `cor:four` | `UniformLift.uniform_four_pass`、`DivisibleLift.divisible_minimum`、`FourthMinimum.verified_four_pass_rate`、`GlobalLift.verified_free_divisor`、`DivisorCoefficient.coefficient_two_bounds`、`PaperFamily.paper_optimal_four_pass_families` | 四趟范围为 n>dH>dG>d≥2。固定 d 的余项是 O_d(n⁵ᐟ⁴)。非整除长度以最大剩余类表示合法商表，只有文中单列的精确乘法式要求 n=dm、m≥4。自由 d 的最优解最终取 2；族的商步长最终互素；距离使用实数 n/2 缩放。系数改善严格大于 0.0214796，涵盖文中的 0.02147。 |
| `p1-prop:interface`（亦 `p1-prop:cost`、`p1-prop:transport`） | `PassInterface.one_pass_interface` | 任意输入、任意 k≥1，包括 k≥n。比较上界中的附加项为 n−min(n,k)，且同时给出链足距、全局足距及输运不等式。 |
| `p1-lem:first` | `FirstPassCostBounds.uniform_firstPassCost_scaled_identity`、`uniform_firstPassCost_lower`、`uniform_firstPassCost_upper`、`FootruleUpper.first_footrule_upper` | 精确有限修正为 r(h−r)/(4h)，足距根号项系数为 π/8。 |
| `p1-thm:two-pass` | `TaggedUpper.uniform_twoPass_footrule_bound` | 真实两趟后的全局足距，两个正互素步长，上界 n(g−1)√(h+3)/2。 |
| `p1-lem:l1` | `FirstFluctuation.first_footrule_all` | 对每个 2≤h≤n，下界分母为 9√2，包括 h=n 与 n<16。 |
| `p1-lem:circle` | `ArcTraceSharp.trace_paper` | m≥1，0<ℓ<g，t∈[1/4,3/4]，两界 min(r,√m)/(6√2) 与 3/8 同时成立。 |
| `p1-lem:arc` | `LastFluctuation.last_shifts_sharp` | 真实末趟，分母 512√2，根号中保留 ⌊n/h⌋，涵盖全部合法互素表。 |
| `prop:parity` | `ParityOrder.parity_proposition`、`ParityExample.example2052` | 所有 n≥1、奇 h≥3 仅 (n,h)=(2,3) 为零。对所有 n>h 下界 h√h/110592000，上界 (4π²/√3)h√h。数例 (20,5,2) 分别为 364/51 与 15/2。 |
| `p1-thm:optimal` | `FiniteOptimum.optimal_lower`、`ThreePassRefinedUpper.uniform_naturalThreePass_refined_upper`、`optimal_threePass_mean_refined_upper` | 两个最小值均从 n≥16 起有下界 n³ᐟ²/64。同一张表 (q²+1,q,1) 分别见证 2 与 5/2 的上界，q=⌊n¹ᐟ⁴⌋。 |
| `p1-prop:additive-lower` | `AppendixAdditive.additive_lower` | 所有合法三趟表，精确分母 2¹⁵ᐟ⁴3⁵ᐟ⁴，减去 n/4。 |
| `p1-lem:finite-lower` | `PaperEntropy.paper_finite_lower` | 任意合法三趟表，含 (n+1)/6 的非严格界，以及以 2 为底、常数 9/2 的严格对数下界。 |
| `p1-lem:coprime-scales` | `AppendixScales.coprime_scales` | 对每个 K>0 的有限预算，α、c_K、A_K 和 max 形式 U_K 以及两坐标的四个方向均与文章一致。 |
| `lem:phase-variances` | `PaperPhaseVariance.phase_variances` | 任意源长 s，包含 m,m+1，0≤ℓ≤G、G>0。取独立同法的两份源计数，G 个起始相位全部平均，右端使用 ℝ 上有符号差、最近整数及小数部分。 |
| `lem:phase-kernels` | `PaperLast.compact_last_floor` | 固定任意 d≥1，λ=⌊n/(dH)⌋/G²。实际末趟除以 nG√H，误差 C(D,d)(1/G+G/H)，保留跨类项系数 d−1。 |

## 未编号的定量结论

| 稿件位置 | Lean 模块及结论 |
| --- | --- |
| 第一节，全长度单侧界 | `OneSided.one_sided_additive` 同时给出加项 n(g−1)，以及 h≡1 (mod g) 时的半加项。 |
| 第一节与下界附录，公因数预算 | `PaperDivisorBudget` 对实际右移和比较分别导出 gcd(h,g)≤max(1,648K²)。 |
| 第三节，尺度定位和公因数分离 | `PaperScaleLog.paper_log_scale_penalty` 给出对数偏移的显式上界。`LargerDivisorStrict` 包含五个区间的十个下界、d≥3 时的严格 0.646 分离以及 z=291/200 的显式见证。 |
| 第二趟舍入小节 | `SecondPaperFinite.paper_second_rounding` 证明由真实长短链给出的有限绝对误差。`SecondNoncritical.paper_second_noncritical` 在 h→∞、h=o(n)、g²=o(√(nh)) 下给出系数 √π/8。 |
| 数值附录 | `PaperTableIntervals.certified_table` 逐个陈述十三个节点所印的二十六个有理端点。 |

## 单独的研究范围

随稿的 `supplement/parity-profile.tex` 给出随 n/h 变化的更精细系数；`large_divisor_limit.tex` 研究增长公因数；`chord-certificate.tex` 另述区间覆盖。22 条结论使用的 κ 及 κ₂ 分离已经由上述显式有理根核验。这里的签名检查不覆盖这些独立文本的逐条定理。

一般参数下的 Janson–Knuth 第二个猜想仍在研究。原稿 `thm:jk-error` 是绝对误差命题，`cor:jk-sign` 是临界矩形渐近符号命题，`prop:parity` 是 g=2 的全长度命题；这三项各自按上表边界闭合。