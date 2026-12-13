# 正文、形式声明与验收

[中文证明](PAPER.md) · [查新报告](PRIORITY.md) · [依赖和许可](NOTICE.md) · [逐项核验](verification/check.txt)

## 量词和编码

| 数学对象 | 入口 | 核对重点 |
|---|---|---|
| 非诱导彩虹副本与普遍起点 | [Graph.Copy、Graph.Universal](Rainbow/Graph.lean) | 比较无向边允许交换端点。全体更大阶数、全体配额、存在一种实现。每条无向边的重数按两方向计 |
| 一重细分 | [Adj、End、Placed](Rainbow/Subdivide.lean) | 有限类型 $W,E$ 分别编号原点和底边。单射原点像、互异的新中点和全部关联的异色性共同给出副本。前提 $a_i\ne b_i$ 表示底边不自环 |
| 匹配删环 $C$ | [Crown.Cut、Feasible](Rainbow/Core.lean) · [MatchingCut、cut_form](Rainbow/MatchHub.lean#L17) | 前者存独立集和匹配，后者存独立集和余下森林。通过等价式连接原上界。独立集外的所有未入森林的边都计入匹配 |
| 旧限制与条件 $B$ | [Almost](Rainbow/SplitForest.lean) · [SplitWood](Rainbow/MatchForce.lean#L16) | 前者限制额外边总数至多一，后者允许完全不同的顶点划分 |
| 阶与存在性 | [Below、LogUpper、Least](Rainbow/UpperTests.lean) · [Middle](Rainbow/Orders.lean) · [LowerScale](Rainbow/OrdersExtra.lean) | 严格小阶按任意实常数最终严格比较，并要求最小起点存在。Middle 给出具体常数的双侧界。LowerScale 只约束所有有效起点 |
| 带损保证 | [Persistent](Rainbow/OrdersExtra.lean) · [Surviving](Rainbow/Survive.lean) | 先定禁表预算，再定常数。每个充分大的 $k$ 先选配额，后给实现、禁点、禁色、删边。删边关系对称，有序对预算为 $2A$ |

## 主定理的依赖关系

| 正文 | 新证明与继承部分 |
|---|---|
| 定理 1、2 的两森林范围 | [MatchOrders](Rainbow/MatchOrders.lean) 的 matching_persistent 给下界见证。cut_persistent 换为原 Cut。small_iff、persistent_iff、middle_iff 分别给三种双向判断。middle_iff 须有非空支撑和 $2v$ 条边。负向依赖 [log_upper](Rainbow/UpperTests.lean)，密度上界依赖 [Persistent.middle](Rainbow/OrdersExtra.lean) |
| 引理 3、4 | [Reroute](Rainbow/Reroute.lean) 的 one_pair、one_end 为私有计数步。fragile_count 对每对取界。[PruneRisk](Rainbow/PruneRisk.lean) 交换求和后清除不合格中心。Replaceable 中的原中点可被禁用 |
| 引理 5 | [Shielded](Rainbow/Shielded.lean) 对每个失败点允许不同的点表和色表。grow_spokes 的归纳同时维护任意不同像点间的冲突限制。双表计数来自 [Spines](Rainbow/Spines.lean) |
| 第 4 节和定理 6 的中心分支 | [SafeGrove](Rainbow/SafeGrove.lean) 同时保证所有不同原点对的可替换性。[MatchExtend](Rainbow/MatchExtend.lean) 的 ban 保护其他端点的标签。可逐边给禁表，保持原中点不动。[matching_hub](Rainbow/MatchHub.lean#L55) 收回独立集并拼入跨边 |
| 定理 6 的两种输出 | [MatchForce](Rainbow/MatchForce.lean) 在原始 $S$ 上算脆弱性，只在 $U$ 上调用 [hub_or_full](Rainbow/ForkPool.lean)。第二种输出沿用 [full_done](Rainbow/Combine.lean)。两支共用 [join_sides](Rainbow/Join.lean) |
| 损伤与取整 | [resilient_matching](Rainbow/MatchForce.lean#L54) 以新色遮盖删边并禁用此色。沿用 [Holes](Rainbow/Holes.lean) 与 [Survive](Rainbow/Survive.lean) 的反向恢复。在 [Depth](Rainbow/Depth.lean)、[FanBudget](Rainbow/FanBudget.lean) 的整数估计中代入新的匹配预算 |
| 第 7 节 | [LeafSplit](Rainbow/LeafSplit.lean) 和 [CoreSplit](Rainbow/CoreSplit.lean) 处理剥叶、低度划分和移动顶点。[Feedback](Rainbow/Feedback.lean) 的私有 degrees 证明最小度至少二时删一个最大度点已足够，公开反馈点结论保留前提 $|T|\le5$。[Classes](Rainbow/Classes.lean) 的 Classified 合并三项判断，分别实例化全邻点类与七点类 |
| 第 8 节 | [Petals](Rainbow/Petals.lean) 显式给出 $t$ 个四点团及证书。[ManyEdges](Rainbow/ManyEdges.lean) 在任意独立集和任意森林选择下给出必要的例外边数，再取等。first_gap_bound 结合 [through_five](Rainbow/Five.lean) 与团界。八点结构见 [BoundaryEight](Rainbow/BoundaryEight.lean)，其最小性由 MatchingCut.seven 与 cut_form 得出 |

## 完整性检查

本次 15 个新增模块共 65 个具名公开定理及引理。导入依赖及入口合计 104 个模块、425 个具名公开定理及引理。逐项列表不包含私有证明和自动产生的辅助声明，但传递公理审计与重放包含它们。核验脚本检查源文件覆盖、固定版本、所有公开声明的打印清单，以及每个模块的重放记录。重复名仅允许完全相同的定理，连证明项和宇宙参数也要相同。

[独立实验](experiments.py)的 --seven 模式按边掩码枚举所有至多七点的带标号简单图，另测共边四点团、八点例和短颜色表。每个候选独立集去除后，用并查集计数最少删边数，再检查是否能选到这么多互异端点的边。每张图也直接检验两片诱导森林。结果在 [experiments.txt](verification/experiments.txt)。其中统计数字只是程序输出，没有作为研究定理或形式证明的输入。

项目范围的干净重放保留了固定工具链和外部依赖缓存这个信任边界。[Replay.lean](Replay.lean) 从模块中取出声明，将它们放入仅含外部导入的另一环境重新检查。没有将整个 mathlib 或编译器本身从源码重新引导验证。

## 逐项索引

省去共同前缀 `Rainbow.Routes.`。右栏同时指向 Lean 输出的完整类型和声明依赖的公理。

| 模块 | 源码中的定理或引理 | 核验记录 |
|---|---|---|
| BoundaryEight | [`Eight.ne`](Rainbow/BoundaryEight.lean#L18) | [类型与公理](verification/check.txt#L2476-L2477) |
| BoundaryEight | [`Eight.simple`](Rainbow/BoundaryEight.lean#L24) | [类型与公理](verification/check.txt#L2478-L2479) |
| BoundaryEight | [`Eight.cut`](Rainbow/BoundaryEight.lean#L44) | [类型与公理](verification/check.txt#L2480-L2482) |
| BoundaryEight | [`Eight.gap`](Rainbow/BoundaryEight.lean#L149) | [类型与公理](verification/check.txt#L2483-L2487) |
| Classes | [`point_degree`](Rainbow/Classes.lean#L15) | [类型与公理](verification/check.txt#L2488-L2490) |
| Classes | [`MatchingCut.cone`](Rainbow/Classes.lean#L31) | [类型与公理](verification/check.txt#L2491-L2494) |
| Classes | [`MatchingCut.seven`](Rainbow/Classes.lean#L62) | [类型与公理](verification/check.txt#L2495-L2498) |
| Classes | [`classify`](Rainbow/Classes.lean#L85) | [类型与公理](verification/check.txt#L2499-L2502) |
| Classes | [`cone_classification`](Rainbow/Classes.lean#L100) | [类型与公理](verification/check.txt#L2503-L2506) |
| Classes | [`seven_classification`](Rainbow/Classes.lean#L107) | [类型与公理](verification/check.txt#L2507-L2510) |
| Classes | [`first_gap_bound`](Rainbow/Classes.lean#L114) | [类型与公理](verification/check.txt#L2511-L2514) |
| CoreSplit | [`fans_disjoint`](Rainbow/CoreSplit.lean#L12) | [类型与公理](verification/check.txt#L2515-L2518) |
| CoreSplit | [`divide_low`](Rainbow/CoreSplit.lean#L24) | [类型与公理](verification/check.txt#L2519-L2522) |
| CoreSplit | [`divide_all`](Rainbow/CoreSplit.lean#L47) | [类型与公理](verification/check.txt#L2523-L2526) |
| CoreSplit | [`MatchingCut.light`](Rainbow/CoreSplit.lean#L58) | [类型与公理](verification/check.txt#L2527-L2530) |
| CoreSplit | [`MatchingCut.single`](Rainbow/CoreSplit.lean#L70) | [类型与公理](verification/check.txt#L2531-L2534) |
| CoreSplit | [`star_wood`](Rainbow/CoreSplit.lean#L88) | [类型与公理](verification/check.txt#L2535-L2538) |
| CoreSplit | [`MatchingCut.shift`](Rainbow/CoreSplit.lean#L109) | [类型与公理](verification/check.txt#L2539-L2543) |
| Feedback | [`handcount`](Rainbow/Feedback.lean#L13) | [类型与公理](verification/check.txt#L2544-L2547) |
| Feedback | [`MatchingCut.edges`](Rainbow/Feedback.lean#L30) | [类型与公理](verification/check.txt#L2548-L2551) |
| Feedback | [`heavy_size`](Rainbow/Feedback.lean#L54) | [类型与公理](verification/check.txt#L2552-L2555) |
| Feedback | [`outward`](Rainbow/Feedback.lean#L73) | [类型与公理](verification/check.txt#L2556-L2559) |
| Feedback | [`more_fan`](Rainbow/Feedback.lean#L85) | [类型与公理](verification/check.txt#L2560-L2563) |
| Feedback | [`MatchingCut.feedback`](Rainbow/Feedback.lean#L137) | [类型与公理](verification/check.txt#L2564-L2568) |
| LeafSplit | [`fan_mem`](Rainbow/LeafSplit.lean#L21) | [类型与公理](verification/check.txt#L2569-L2571) |
| LeafSplit | [`int_sub`](Rainbow/LeafSplit.lean#L25) | [类型与公理](verification/check.txt#L2572-L2574) |
| LeafSplit | [`fan_sub`](Rainbow/LeafSplit.lean#L29) | [类型与公理](verification/check.txt#L2575-L2577) |
| LeafSplit | [`fan_add`](Rainbow/LeafSplit.lean#L33) | [类型与公理](verification/check.txt#L2578-L2581) |
| LeafSplit | [`singleton_fan`](Rainbow/LeafSplit.lean#L60) | [类型与公理](verification/check.txt#L2582-L2584) |
| LeafSplit | [`low_two`](Rainbow/LeafSplit.lean#L66) | [类型与公理](verification/check.txt#L2585-L2588) |
| LeafSplit | [`trim_leaf`](Rainbow/LeafSplit.lean#L73) | [类型与公理](verification/check.txt#L2589-L2592) |
| LeafSplit | [`bare`](Rainbow/LeafSplit.lean#L107) | [类型与公理](verification/check.txt#L2593-L2594) |
| LeafSplit | [`dense_part`](Rainbow/LeafSplit.lean#L113) | [类型与公理](verification/check.txt#L2595-L2598) |
| ManyEdges | [`unavoidable`](Rainbow/ManyEdges.lean#L13) | [类型与公理](verification/check.txt#L2599-L2602) |
| ManyEdges | [`Petals.required`](Rainbow/ManyEdges.lean#L95) | [类型与公理](verification/check.txt#L2603-L2608) |
| ManyEdges | [`Petals.exact_cost`](Rainbow/ManyEdges.lean#L108) | [类型与公理](verification/check.txt#L2609-L2613) |
| ManyEdges | [`Petals.no_one`](Rainbow/ManyEdges.lean#L123) | [类型与公理](verification/check.txt#L2614-L2617) |
| ManyEdges | [`Petals.first_gap`](Rainbow/ManyEdges.lean#L127) | [类型与公理](verification/check.txt#L2618-L2625) |
| MatchExtend | [`extend_matching`](Rainbow/MatchExtend.lean#L14) | [类型与公理](verification/check.txt#L2626-L2638) |
| MatchForce | [`force_matching`](Rainbow/MatchForce.lean#L21) | [类型与公理](verification/check.txt#L2639-L2655) |
| MatchForce | [`resilient_matching`](Rainbow/MatchForce.lean#L54) | [类型与公理](verification/check.txt#L2656-L2668) |
| MatchHub | [`cut_form`](Rainbow/MatchHub.lean#L24) | [类型与公理](verification/check.txt#L2669-L2671) |
| MatchHub | [`matching_hub`](Rainbow/MatchHub.lean#L55) | [类型与公理](verification/check.txt#L2672-L2681) |
| MatchOrders | [`matching_persistent`](Rainbow/MatchOrders.lean#L16) | [类型与公理](verification/check.txt#L2682-L2685) |
| MatchOrders | [`cut_persistent`](Rainbow/MatchOrders.lean#L48) | [类型与公理](verification/check.txt#L2686-L2689) |
| MatchOrders | [`small_iff`](Rainbow/MatchOrders.lean#L53) | [类型与公理](verification/check.txt#L2690-L2693) |
| MatchOrders | [`persistent_iff`](Rainbow/MatchOrders.lean#L58) | [类型与公理](verification/check.txt#L2694-L2697) |
| MatchOrders | [`middle_iff`](Rainbow/MatchOrders.lean#L63) | [类型与公理](verification/check.txt#L2698-L2702) |
| Petals | [`Petals.ne`](Rainbow/Petals.lean#L21) | [类型与公理](verification/check.txt#L2703-L2705) |
| Petals | [`Petals.simple`](Rainbow/Petals.lean#L24) | [类型与公理](verification/check.txt#L2706-L2707) |
| Petals | [`Petals.cone`](Rainbow/Petals.lean#L27) | [类型与公理](verification/check.txt#L2708-L2710) |
| Petals | [`Petals.counts`](Rainbow/Petals.lean#L33) | [类型与公理](verification/check.txt#L2711-L2713) |
| Petals | [`Petals.others`](Rainbow/Petals.lean#L41) | [类型与公理](verification/check.txt#L2714-L2716) |
| Petals | [`Petals.cut`](Rainbow/Petals.lean#L46) | [类型与公理](verification/check.txt#L2717-L2720) |
| Petals | [`Petals.fit`](Rainbow/Petals.lean#L80) | [类型与公理](verification/check.txt#L2721-L2722) |
| Petals | [`Petals.survives`](Rainbow/Petals.lean#L83) | [类型与公理](verification/check.txt#L2723-L2725) |
| Petals | [`Petals.order`](Rainbow/Petals.lean#L86) | [类型与公理](verification/check.txt#L2726-L2728) |
| PruneRisk | [`aggregate`](Rainbow/PruneRisk.lean#L14) | [类型与公理](verification/check.txt#L2729-L2731) |
| PruneRisk | [`thin_centres`](Rainbow/PruneRisk.lean#L27) | [类型与公理](verification/check.txt#L2732-L2735) |
| Reroute | [`Replaceable.swap`](Rainbow/Reroute.lean#L21) | [类型与公理](verification/check.txt#L2736-L2738) |
| Reroute | [`Fragile.swap`](Rainbow/Reroute.lean#L26) | [类型与公理](verification/check.txt#L2739-L2741) |
| Reroute | [`fragile_count`](Rainbow/Reroute.lean#L79) | [类型与公理](verification/check.txt#L2742-L2744) |
| SafeGrove | [`Shielded.safe_grove`](Rainbow/SafeGrove.lean#L79) | [类型与公理](verification/check.txt#L2745-L2763) |
| Shielded | [`Shielded.spoke_peel`](Rainbow/Shielded.lean#L27) | [类型与公理](verification/check.txt#L2764-L2770) |
| Shielded | [`Shielded.labelled_forest`](Rainbow/Shielded.lean#L283) | [类型与公理](verification/check.txt#L2771-L2790) |
