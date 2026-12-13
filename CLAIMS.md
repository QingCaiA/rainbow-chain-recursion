# 定理、量词与证明位置

[论文正文](PAPER.md) · [主入口](Rainbow.lean) · [主声明摘录](verification/statements.txt) · [全库审计](Audit.lean) · [记录](verification/check.txt)

## 原始模型与检查点

| 核对对象 | Lean 定义与具体含义 |
|---|---|
| $T_m$ | [ChainRate.loose](Rainbow/Separation.lean#L42) 在有限顶点集 $0,\ldots,2m$ 上连接不同的 $x,y$，当且仅当二者落在某片的三个标签内。顶点集由每条主声明的 range 限定。[targets](Rainbow/Targets.lean#L11) 证明点数、含三角形、每个非空诱导子图有度至多二的点、不能改成一。 |
| 一份染色是否实现配额 | [pairs 与 mass](Rainbow/Basic.lean#L13) 计数不同端点的有序对。[Matches](Rainbow/Simultaneous.lean#L11) 要求对称，且每色的有序计数等于配额的两倍。标签为 Fin k，配额值为自然数。 |
| 全局彩虹副本 | [Graph.Copy](Rainbow/Graph.lean#L17) 要求顶点映射在给定集合上单射，任意两条同色目标边只能是同一无向边。它不限制非边。[Long.copy](Rainbow/Labels.lean#L128) 将较长的实际路线截取并标号。 |
| 起点与最小性 | [Graph.Universal](Rainbow/Graph.lean#L22) 是所有 $n\ge N$ 和所有合法向量后存在实现。[Nested.ExactStart](Rainbow/UpperPath.lean#L54) 用 IsLeast。主定理直接展开 IsLeast，比较定理用缩写。 |
| 规避与强迫的先后关系 | [universal](Rainbow/Recursive.lean#L11) 中染色在长度之前。反向见 [vector7](Rainbow/Critical.lean#L61) 与 [vector8](Rainbow/Critical.lean#L96)，先固定 $k$ 对应的一个阶数和一份可实现向量，再量化所有实现。没有借助规避性随阶数单调的假设。 |

[展开式独立对照](verification/Expanded.lean)用四个 #check 在各自局部重写边关系、合法向量、无向副本和计数。Lean 要求四条主定理的类型与这些公式按定义相等。[输出](verification/expanded.txt)独立保留，未给证明库增加声明。该检查另外执行，复现命令见 [README](README.md#verification)。

## 主声明

| 论文位置 | 声明 | 逻辑范围 |
|---|---|---|
| 定理 A | [Cascade.universal](Rainbow/Recursive.lean#L11) | 正整数 $k$，整数 $r\ge2$。达到 $(16r+10)k^{1+1/(2r+1)}$ 的每个阶数和每份向量有一次实现，同时避开所有 $m\ge2r$。 |
| 定理 A | [Cascade.upper](Rainbow/Recursive.lean#L29) · [vanishing](Rainbow/Recursive.lean#L48) | 所有 $m\ge2r$ 的最小起点上界，系数 $16r+11$。独立证明增量 $1/(2r+1)$ 趋零。 |
| 定理 A 的特例 | [eight](Rainbow/Recursive.lean#L54) · [ten](Rainbow/Recursive.lean#L60) | 分别覆盖所有至少八片、至少十片的图。九、十、十一片没有匹配下界声明。 |
| 定理 B | [Ascend.seven_order](Rainbow/Critical.lean#L77) | 正整数常数 $L$ 在最终量词前，所有充分大的 $k$ 取最小起点 $N$，有 $k^{8/7}/L<N\le59k^{8/7}$。见证为 $L=(2P)^8$。 |
| 定理 B | [Ascend.eight_order](Rainbow/Critical.lean#L112) | 同一量词顺序，$k^{10/9}/L<N\le75k^{10/9}$。见证为 $L=(2P)^{10}$。两处均取 $P=8\cdot10^{20}$。 |
| 第 2 节推论 | [Ascend.drops](Rainbow/Critical.lean#L137) | 任意固定非负实数倍，最终同时有八片高于线性、八片低于七片、八片起全部低于七片、十片起全部低于八片。 |
| 既有结果 | [four_order](Rainbow/OrderFour.lean) · [five_order](Rainbow/Five.lean) · [six_order](Rainbow/Orders.lean#L124) | 这些结果来自固定前序证明。未将其计作新增。 |

## 证明依赖

1. **第 3 至 4 节**　Ledger 把 [Sums](Rainbow/Sums.lean) 的允许宽度换成函数的值域。Batches 以 bank 的同一个归纳同时处理两种方向的支付。Widths 只用取整后的单调性、相邻宽度、端点值和内层乘积界。Indices 与 Layers 从实际支付记录构造对称染色和跨切口限制。Trim 对任意彩虹副本内缩割点区间。Recursive 最后取最小起点。
2. **第 5 节**　[Run](Rainbow/Run.lean) 已有反转、拼接、禁集、储备能力、保留单色连接的定义。[Height](Rainbow/Height.lean) 用三种预算定义四个高度，同时给出顶层禁集、所有层的 Wall 和计数用的短颜色表。
3. **第 6 节**　[Register](Rainbow/Register.lean)、[Scan](Rainbow/Scan.lean)、[Compare](Rainbow/Compare.lean)、[Direct](Rainbow/Direct.lean)、[Dense](Rainbow/Dense.lean) 是前序固定层对的样本估计。[bounded4](Rainbow/FourLevels.lean#L15) 用十六个层对和翻转。[balance](Rainbow/FourLevels.lean#L52) 用删除后的度数界。[crowded](Rainbow/Population.lean#L47) 校验各档指数。
4. **第 7 至 9 节**　[bridge_bad](Rainbow/Connect.lean#L37)、[firm](Rainbow/Tiles.lean#L33)、[window](Rainbow/Window.lean)、[bottleneck](Rainbow/Relay.lean)、[mutualCost](Rainbow/Cost.lean#L81) 为复用工具。Teams 把可用短表长度扩大到 80。different 证明任意足够大的两个单色类需要不同辅助色。[Link](Rainbow/Paths.lean#L12) 的方向由保留色归属决定。
5. **第 10 节**　[clash8](Rainbow/Clash8.lean#L13) 用四档和三个正高度。排除的是所有长度至少八的路线均不存在这一假设。
6. **第 11 节**　[anchor](Rainbow/FourLevels.lean#L144) 在小档实际上限和用于度估计的放宽上限之间分账。[room](Rainbow/Population.lean#L86) 处理非平方参数。Paths 的 linkTwo、linkThree 检查每次拼接所需全部顶点和颜色禁集。[Hot](Rainbow/Paths.lean#L69) 及 incompatible 证明辅助二着色。[clash7](Rainbow/Clash7.lean#L13) 把三档都限制到同一顶点附近。
7. **第 12 节**　FourFunds 取四组标签并处理除法余数。Witnesses 在同一向量上用 [any_budget](Rainbow/AnyBudget.lean#L64) 给出一次实现，再排除任何规避实现。Critical 在七片沿用 [rounding6](Rainbow/Orders.lean#L71)，八片使用 rounding8。两条最小起点结论和 drops 均在该模块内完成。

印刷证明中的 $R$ 在下界源码中写成 r，$m_0$ 写成 m。引理 2 中辅助平方条件的字母 $p$ 和第 10 节控制增长阶的指数参数 $p$ 属于不同局部记号。上界中的整数 $r$ 决定固定长度，和下界随 $k$ 变化的取整参数 $R$ 无关。

## 新增命名空间的全部公开具名定理和引理

下表按声明名称建立索引。部分引理是前序证明在新参数下的改写。表格不用于统计独立数学发现。

<!-- generated -->

| Namespace | Module | Named declarations in source order |
|---|---|---|
| Rainbow.Cascade | Batches.lean | [bank](Rainbow/Batches.lean#L10) · [payments](Rainbow/Batches.lean#L38) |
| Rainbow.Cascade | Indices.lean | [front_le](Rainbow/Indices.lean#L12) · [indexSet](Rainbow/Indices.lean#L15) · [Live.flip](Rainbow/Indices.lean#L52) · [baseSize](Rainbow/Indices.lean#L68) · [centre](Rainbow/Indices.lean#L73) |
| Rainbow.Cascade | Layers.lean | [addPoint](Rainbow/Layers.lean#L15) · [build](Rainbow/Layers.lean#L87) |
| Rainbow.Cascade | Ledger.lean | [rows](Rainbow/Ledger.lean#L20) · [batch](Rainbow/Ledger.lean#L75) · [openBank](Rainbow/Ledger.lean#L83) |
| Rainbow.Cascade | Recursive.lean | [universal](Rainbow/Recursive.lean#L11) · [upper](Rainbow/Recursive.lean#L29) · [vanishing](Rainbow/Recursive.lean#L48) · [eight](Rainbow/Recursive.lean#L54) · [ten](Rainbow/Recursive.lean#L60) |
| Rainbow.Cascade | Targets.lean | [targets](Rainbow/Targets.lean#L11) |
| Rainbow.Cascade | Trim.lean | [Live.charge](Rainbow/Trim.lean#L10) · [Live.locked](Rainbow/Trim.lean#L22) · [forbidden](Rainbow/Trim.lean#L30) |
| Rainbow.Cascade | Widths.lean | [chooseWidths](Rainbow/Widths.lean#L20) · [payLock](Rainbow/Widths.lean#L57) · [allocate](Rainbow/Widths.lean#L70) |
| Rainbow.Ascend | Clash7.lean | [clash7](Rainbow/Clash7.lean#L13) |
| Rainbow.Ascend | Clash8.lean | [clash8](Rainbow/Clash8.lean#L13) |
| Rainbow.Ascend | Critical.lean | [ninth_pow](Rainbow/Critical.lean#L14) · [tenth_eq](Rainbow/Critical.lean#L19) · [rounding8](Rainbow/Critical.lean#L24) · [vector7](Rainbow/Critical.lean#L61) · [seven_order](Rainbow/Critical.lean#L77) · [vector8](Rainbow/Critical.lean#L96) · [eight_order](Rainbow/Critical.lean#L112) · [slower](Rainbow/Critical.lean#L128) · [drops](Rainbow/Critical.lean#L137) |
| Rainbow.Ascend | FourFunds.lean | [fourFunds](Rainbow/FourFunds.lean#L10) |
| Rainbow.Ascend | FourLevels.lean | [bounded4](Rainbow/FourLevels.lean#L15) · [balance](Rainbow/FourLevels.lean#L52) · [swarm4](Rainbow/FourLevels.lean#L75) · [noted](Rainbow/FourLevels.lean#L89) · [excess](Rainbow/FourLevels.lean#L113) · [anchor](Rainbow/FourLevels.lean#L144) |
| Rainbow.Ascend | Height.lean | [Below.inc](Rainbow/Height.lean#L13) · [ranks](Rainbow/Height.lean#L23) · [rowSupply](Rainbow/Height.lean#L30) · [closeRun](Rainbow/Height.lean#L43) · [summit](Rainbow/Height.lean#L62) · [walls](Rainbow/Height.lean#L80) · [Wall.hit](Rainbow/Height.lean#L126) · [lists](Rainbow/Height.lean#L133) |
| Rainbow.Ascend | Paths.lean | [Link.flip](Rainbow/Paths.lean#L16) · [Link.up](Rainbow/Paths.lean#L21) · [linkTwo](Rainbow/Paths.lean#L29) · [linkThree](Rainbow/Paths.lean#L46) · [Near.ne](Rainbow/Paths.lean#L63) · [incompatibleUp](Rainbow/Paths.lean#L74) · [incompatible](Rainbow/Paths.lean#L114) |
| Rainbow.Ascend | Population.lean | [accessible](Rainbow/Population.lean#L12) · [increase](Rainbow/Population.lean#L43) · [crowded](Rainbow/Population.lean#L47) · [sparseUnion](Rainbow/Population.lean#L74) · [room](Rainbow/Population.lean#L86) · [nearTeam](Rainbow/Population.lean#L100) |
| Rainbow.Ascend | Teams.lean | [limit80](Rainbow/Teams.lean#L15) · [selectTeam](Rainbow/Teams.lean#L61) · [different](Rainbow/Teams.lean#L86) |
| Rainbow.Ascend | Witnesses.lean | [force7](Rainbow/Witnesses.lean#L13) · [force8](Rainbow/Witnesses.lean#L60) |
