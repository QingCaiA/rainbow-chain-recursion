# 逐项查新与结论边界

查新日期为 2026 年 12 月 13 日。下列公开日期按预印本首版、讲义署期或可定位的仓库记录区分。固定提交用于确定所比较的内容。同日记录的先后不构成独立发现的证明。

**结论。** 在可核对的文献、公开代码和本系列固定版本中，未检出给出相同任意深度上界、七片下界或八片双侧界的先例，也未找到直接包含这些结论的更强定理。下文说明重叠、沿用和检索缺口。未确认全球首证、首次形式化或外部同行评审。

## 1. 哪个问题何时已公开

| 公开依据 | 原始问题或进展 | 和本次工作的关系 |
|---|---|---|
| Gyárfás、Pálvölgyi、Patkós、Wales，[2019-03-11 预印本](https://arxiv.org/abs/1903.04380)及[期刊记录](https://doi.org/10.1016/j.ejc.2020.103087) | 指定每色边数的 Gallai 染色分布，讨论无彩虹三角形的门槛 | 配额模型和通过切分实现颜色数目有明确先例 |
| Feffer、Fu、Yan，[2019-10-30 预印本](https://arxiv.org/abs/1910.13623)及[期刊记录](https://doi.org/10.1016/j.disc.2020.111996) | 改进三角形的上下界 | 困难向量中混合不同大小的颜色已有先例 |
| Yan，[2023-03-19 单作稿](https://arxiv.org/abs/2303.10748) | 三角形精确阶，页面标明 2023-09-12 撤回 | 与合著稿的三角形结果不重复计数 |
| Yan，[Warwick 讲义](https://warwick.ac.uk/fac/sci/maths/people/staff/yan/distribution_of_colours_in_rainbow_h-free_colourings.pdf#page=31)，署期 2023-05-19 | 最后一页问退化度二图的增长阶，第 30 页给出一般上下界 | 可以确认证据的署期，无法由此确定讲义首次上网时间 |
| Wu、Yan，[2023-09-11 合著稿](https://arxiv.org/abs/2309.05606)，[原文第 1 至 2 页](https://arxiv.org/pdf/2309.05606v1#page=2) | 定义 1.3、引理 1.4、问题 1.5、定理 1.9。退化度二的一般界从 $\Omega_H(k)$ 到 $O_H(\sqrt{k^3/\ln k})$ | 主问题的来源。论文未为上述长度分别给出成对指数预测 |

按原文，固定有限 $H$ 和正整数 $k$，对每个 $n\ge N$、每个和为 $\binom n2$ 的非负有序配额向量，分别存在一种完全图边染色实现这些计数并避开全局彩虹 $H$。取最小起点，无解时取无穷。顶点映射单射，目标图上各边异色，允许额外边。论文不要求配额为正。我们的 [Graph.Universal](Rainbow/Graph.lean#L22) 直接使用这一次序。

本系列最接近的[六片版本](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/README.zh-CN.md)于 2026 年 12 月 13 日公开，明确把七片起的精确阶及无限谱留在已证范围之外。七、八片及一般成对预测属于该母题的具体细分。未将这些具体预测追溯到 2019 或 2023 年。

## 2. 固定版本和新增部分

GitHub 官方接口核对了 [rainbow-loose-paths](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) 和 [rainbow-long-chains](https://github.com/QingCaiA/rainbow-long-chains/tree/0877003a3e5f5ca456f42eb518d28d2305a2a0be) 的公开状态和完整提交标识。对照原始核验记录，前者列出的 102 个输入哈希、后者的 131 个输入哈希均逐项匹配。原[四片记录](https://github.com/QingCaiA/rainbow-loose-paths/blob/a0b620428e1d7535c18b69866ccc5b30df1cf04c/verification/check.txt)报告 96 个模块、1,574 项声明，原[五六片记录](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/verification/check.txt)报告 125 个模块、2,061 项声明。本库独立重建实际导入的 120 个前序模块，未重新验收未导入的全部前序文件。[文件清单](verification/upstream.tsv)和[许可及改写说明](NOTICE.md)列明来源。

| 检验项目 | 最接近已有结果 | 新增或继承 | 尚未得到 |
|---|---|---|---|
| [任意深度上界](Rainbow/Recursive.lean#L11) | [四片](https://github.com/QingCaiA/rainbow-loose-paths/blob/a0b620428e1d7535c18b69866ccc5b30df1cf04c/Rainbow/UpperPath.lean)的前缀构造，[六片](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/Rainbow/Limit.lean)的第二层标记。六片对所有更长目标仍是 $8/7$ 次上界 | 用切口序号代替固定个数的内层。统一处理重复宽度，$r-2$ 次内缩，最小起点的系数是 $16r+11$。$r=2,3$ 时幂次已有，$r\ge4$ 时指数继续下降 | 没有证明系数最优 |
| [七片精确阶](Rainbow/Critical.lean#L77) | [六片上界](Rainbow/Orders.lean#L56)已直接给出七片 $O(k^{8/7})$。六片下界用深点间不允许接两片，向两端各接两片仅能保证六片 | 选择第四档共同顶点，同步限制前三组大行，把四层顶点中的三个正高度改成辅助二着色。加入保护共同顶点的禁色表，检查三段保留色互异。得到对所有实现的 $\Omega(k^{8/7})$ | 没有证明六、七片的精确阈值相等 |
| [八片精确阶](Rainbow/Critical.lean#L112) | [六片强迫](Rainbow/SixLow.lean)的三档与两种正状态。子图单调性传递上界，不向更长的图传递下界 | 上界取 $r=4$。下界用四档、三种正高度、顶层排除和任意两档的连接冲突，获得 $\Theta(k^{10/9})$ | 没有由八片下界推出九片下界 |
| [严格分离](Rainbow/Critical.lean#L137) | [六片对五片的比较](https://github.com/QingCaiA/rainbow-long-chains/blob/0877003a3e5f5ca456f42eb518d28d2305a2a0be/Rainbow/Gap.lean) | 用新上下界和幂函数的常规比较，推出八片相对七片、十片起相对八片的统一严格分离。此为推论 | 既未证九片起成对猜想，也未证无穷多个互异阶 |

### 方法的分界

* [任意标签的成批支付](https://github.com/QingCaiA/rainbow-quota-packing/tree/65ba1bdd7866e1f1e13b2dc4117be87e38bd6e1b)、[前缀次序](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81)和单色切分均有先例。本次 [bank](Rainbow/Batches.lean#L10) 用同一个归纳处理增加支付能力和消费前缀两种相反次序。[forbidden](Rainbow/Trim.lean#L30) 只对参加彩虹三角形的边使用切口条件，允许其余内边有多种颜色。
* [两端抽样](Rainbow/Register.lean)、[观察点](Rainbow/Scan.lean)、[矩形](Rainbow/Window.lean)与[保留一个颜色的连接](Rainbow/Run.lean)直接沿用。四层估计新增的部分在 [Height](Rainbow/Height.lean) 和 [FourLevels](Rainbow/FourLevels.lean)。顶点和颜色预算各为 40、30、21。先证明局部表，再在十六个有序层对上用旧估计。
* [共同顶点](Rainbow/Common.lean)及[小色收费](Rainbow/Third.lean)来自五片下界。这里把叶端稀疏要求同时用于三档，并在 [Paths](Rainbow/Paths.lean) 与 [Teams](Rainbow/Teams.lean) 中使一条合格连接的保留色属于低端表、避开高端表和共同表。以此证明辅助二着色。[第四档参数](Rainbow/Population.lean#L86)还需要单独校验根号取整。
* [覆盖宽度](https://github.com/QingCaiA/quota-staircases/tree/6a5905791a0aa7bbe87cc65040032f61ff816db0)与[模板局限](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86)提醒需要区分构造成本和真实强迫。本库两条强迫声明只以配额实现为染色假设。[实验](verification/examples.txt)展示的小图不能替代它们。

### 同系列相近工作

* [逐色删边预算](https://github.com/QingCaiA/rainbow-quota-duality/tree/663359c480dc6cd82744a9a8f7e1d078bd6c97c9)以预先删除的位置和禁色为变量。这里全部边均计数，副本没有删边豁免。
* [分层表示的删块判据](https://github.com/QingCaiA/rainbow-coherent-cores/tree/556e2bab3cccbe0bee821fff1ee0ef7c1fad3c63)处理 $5/4$ 尺度及命中所有环的单点条件，给出一批统一上界。不能由这些上界推得任意深度的指数公式或七、八片的匹配下界。
* [一重细分的挂接判据](https://github.com/QingCaiA/rainbow-interface-stability/tree/1dbd70a7e80ab86d42fc76e1207bafc56f634d1d)要求底图的相邻端点间满足重数条件，再考察指定挂点的同侧性。逐片只有一个共点的松链不从这个判据直接得到本次结论。以上三项均核对了公开版本及其适用范围，没有导入其源码。

## 3. 外部先例与替代术语

| 文献 | 相关概念与差异 |
|---|---|
| Sudakov、Volec，[2015-04-23，定理 7](https://arxiv.org/pdf/1504.06176v3#page=3) | 由两步路径数和全局重复上限保证彩虹嵌入。固定目标补孤点后使用的单色上限随阶数线性增长。这里的全局上限可达 $Rn$，还利用各档的精确总量。 |
| Chen、Ning，[2023-02-02](https://arxiv.org/abs/2302.00851) | 最小颜色度及共点、共边的彩虹三角形。逐色配额不给出每个顶点的最小颜色度。 |
| Liu、Lu、Luo，[2024-11-13](https://arxiv.org/abs/2411.08475) | 友谊图各三角形共享同一中心，反 Ramsey 数以使用的颜色总数为变量。这里每色用量预先指定，割点各不相同。 |
| Grebennikov、Mattos、Szabó，[2025-03-21，后修订](https://arxiv.org/abs/2503.17334) | 研究无两彩虹团共边时的团数。片内各自异色不能自动推出跨片全局异色。 |
| Benevides、Bastos，[2026-09-19](https://arxiv.org/abs/2609.23179) | 研究避开彩虹四点团的染色计数及典型行为，不分别保证任意直方图都有实现。 |

英文组合包括母文原题、作者、colour distribution sequence、prescribed color class sizes、edge multiplicities、Gallai、rainbow H-free、degeneracy two、anti-Ramsey、triangle chains、triangular snake、loose triangle、cactus、quota threshold、8/7 和 10/9，也检查中文“颜色分布、指定每种颜色边数、彩虹子图、三角形链、退化度”。搜索覆盖网页和 arXiv 全文检索。按图名找到的 rainbow connection 问题要求点对间存在彩虹路径，无法直接转换成实现所有配额并避开整条彩虹目标。三角形族看作三元超图仍要保留跨片共用颜色的信息。

## 4. 公开代码与引用链

在 [formal-papers-2023 母文目录](https://github.com/google-deepmind/formal-papers-2023/tree/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606)按固定版本查询了如下文件。

* [Defs.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Defs.lean) 中已有 rainbowColorThreshold，使用扩展自然数。这里在给出有限起点后使用 IsLeast。
* [MinDegreeThree.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/MinDegreeThree.lean) 的 general_lower、[DegeneracyTwo.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/DegeneracyTwo.lean) 的 degen2_threshold_upper 和 [Triangle.lean](https://github.com/google-deepmind/formal-papers-2023/blob/07aeb63067d9f2b6e2e31b0f56f66747f4ec7bfc/arxiv/2309.05606/Papers/arxiv_2309_05606/Triangle.lean) 的 triangle_threshold_theta 分别涉及一般线性下界、退化度二的普遍上界和三角形精确阶。本次只比对源码范围，未导入该库，也未重放其证明。

在 GitHub 官方代码检索使用 rainbowColorThreshold、ChainRate.loose、eight_order 加 rainbow、rainbow H-free、colour distribution sequence、loose triangle 加 rainbow quota 等组合。部分有已知正例的组合返回零，宽泛检索也出现无关代码。故另行对已知仓库直查，不能把零结果解释为没有相同代码。

[OpenAlex 母文记录](https://openalex.org/W4386655748)与标题及 DOI 对应，本次被引查询未返回条目。回查[第一篇前作](https://openalex.org/W2921953080)与[第二篇前作](https://openalex.org/W3034771006)的被引列表，两条链均检回母文。题录计数分别为 12、3，实际返回的题名为 10、1，未把差额当成已排除文献。另检索 [zbMATH](https://zbmath.org/?q=arxiv%3A2309.05606)，返回母文预印本记录。Crossref 按合著稿题名搜索的前 12 条没有匹配的续作。OpenCitations 按预印本 DOI 查询和 Zenodo 短语查询返回空表。Semantic Scholar 母文接口两次返回 HTTP 429。

**检索边界。** 有被引数据库时滞、未收录版本、同名或改题、非英语材料、近日更新、全文访问和代码索引等限制。上述核对不能确立研究优先权。Lean 重放验证给定定义和命题的推导，不能验证数学史或替代独立评审。
