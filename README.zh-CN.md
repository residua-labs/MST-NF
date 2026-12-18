# MST-NF：Minimal Structure Theory Normal Form（最小结构理论范式）

[English](README.md) · **中文**

**一个"做决定的系统"的范式。在 MST-NF 模型里，每个输入所属的类，要么被接受并带有代表元（representative），要么被拒绝并带有具名的残差（residue），所以没有哪一次拒绝是没有理由的（`input_dichotomy`）。**

*MST-NF：Minimal Structure Theory (Normal Form)。* Lean 4（v4.14.0，Mathlib v4.14.0）；见*信任边界*。

## 分层理论

- **第 0 层 · 执行模型。** 决策经商类（`q`）分解。准入（`a`）、代表元选择（`σ`）和有类型残差（`ρ`）共同给出 `ExecModel` 的义务。
- **第 1 层 · 有限超图。** 逻辑端口为节点类命名，带见证的超边对有序前提应用准入规则。边模型和整图构造模型满足第 0 层条件，并报告具名拒绝。
- **第 2 层 · 基底半环不动点。** 布尔、min-plus、max-plus 和有限标记来源追踪在各自声明的定义域上赋予规则求值语义。本层证明经过检查的求值和证书定律、精确的布尔撤回以及投影视图定律。
- **第 3 层 · 通用实例契约。** 实例化把项目声明的语义归约到图与求值器。通用定律覆盖复合、读取订阅、拒绝和恢复。每个项目负责确立自己的绑定与一致性。

[分层理论简述](docs/LAYERS.zh-CN.md)列出定义、定理和 RCC 回放证据，第 1、2、3 层分别有 5、13、7 项条款。

## 为什么

任何接收输入、做出决定的系统，都在暗中回答四个问题，比如编译器、包管理器、CI 门禁、证明检查器，以及 AI agent。

| | 问题 | 隐式回答时的表现 |
|---|---|---|
| **q** | 两个输入什么时候算"同一个东西"？ | 缓存失效、依赖地狱、"在我机器上能跑" |
| **a** | 什么可以进来？ | 规则散落在各处的 `if` 里，没有人能完整说清楚 |
| **σ** | 被接受的输入，它的规范形式是什么？ | 同一个东西有多种写法，比较和去重出错 |
| **ρ** | 被拒绝时，具体原因是什么？ | 输入被悄悄丢掉；报错只有"出了点问题" |

其中最糟的是悄无声息的那种：系统在没有任何依据的地方，给出一个笃定的答案。在语言模型里，这叫幻觉；在任何系统里，这都是一个无法被检查的决定。

MST-NF 把这四个答案显式化为四个角色。针对"决策系统"的几个精确模型，下列各项成立：
- **四个角色足够**表示任何决策函数 `C : E → Option X`（`completeness_theorem`），并且在可容许角色语言之内，一个候选的第五角色都能通过四角色 profile 分解，除非给出它的显式诊断见证（`roleRepresentation_iff_noDiagnostic`）；
- **没有哪一个是多余的**：对每个角色，都存在一个模型，其余三个成立而它不成立（`deleting_each_role_breaks_semantics`）；
- 两个 kernel-exact 且满射的商，**在同构意义下是同一个**（`kernel_exact_iso`），并且在所有合法分解中最粗（`canonical_is_coarsest`）。

所以，按这种方式建模的系统，可以展开成同样的四个部分，逐个检查；这是项目的实践，不是本仓库里的定理。对一个 core object，"它对不对"有封闭形式：当且仅当它的两类残差都为空，它才是 exact 的（`exact_iff_empty_residues`）。合取范式在逻辑里扮演类似的角色（仅是类比）。

## 为什么是范式，而不是设计

MST-NF 不是自上而下设计出来的。在项目的历史里，它起源于项目所有者在构建一门市场叙述描述语言时给出的一条要求（缩写 MST 在历史上指 Market Structure Theory，市场结构理论）：
- 描述必须客观、精准、诚实；
- 必须是纯推理，不容许任何统计上的容差（哪怕是 99.99% 也不接受）；
- 必须递归完备；
- 超出它的部分，必须明确标出：这里开始由人来判断。

项目笔记把开发的每一步都描述为"因为上一步达不到这条要求而被逼出来"，并且每一次用的都是同一条规则：找到残差，要求见证，能用定理吸收就吸收，否则给它命名，并开出最小的新层。把结果和其他领域搭桥时，发现它并不只关乎市场。笔记把这段历史上的推导描述为在人的引导下进行，AI agents 担任实现者和评审者；这段历史没有一条是本仓库的定理，其源仓库也未公开。

在项目自己的对应关系里，四个角色对应那条要求的各个部分：
- 商 `q` 与准入 `a`，对应功能角色"区分"（distinguish）与"约束"（constrain）；
- 精准（被接受的输入有代表元）对应 `σ`；
- 诚实与递归完备（被拒绝的输入有具名残差，绝不悄悄丢掉）对应 `ρ`。

作为一种编码，`σ` 和 `ρ` 可以合并成一个"结果"角色。理论证明的是关于独立诊断的事：合并后的角色不能再同时被独立诊断（`fused_roles_lose_independent_diagnostics`）。把四角色形式当作范式，是因为它让接受与拒绝保持对称；这是由该结果支持的设计决定，而不是一条单独的定理。

## 为什么是 for agents, by agents

**By agents：**AI agents 在人的引导和对抗评审下，参与了这个理论的开发和形式化（见上文）。

**For agents：**一个决定，只有能被检查，对别人才有用。在 MST-NF 模型里，只有被接受的类才有代表元（`representative_only_if_admitted`），每一个活跃（active）但未被接受的类都带有具名残差（`input_dichotomy`）。agent 的实际输出是否与它们绑定，是具体实例自己的义务：模型只要求结果取决于类（`quotientFactorization`）。这样使用时，agent 依然可能出错；模型提供的是：其中每一次拒绝都带有残差（`input_dichotomy`）。

旁边还有两个研究立场，它们不是本仓库的定理：洞见来自对已知信息的重分类，用 MST-NF 的话说，重分类就是残差吸收；以及，把该理论用在它自己的过程上，它永不封闭。对于后者，有一个关于抽象模型的形式陈述：没有任何 `GodelFramework` 能到达终止基（`T1_parametric_in_framework`）。哥德尔第二不完备定理只是以该结构的一个字段（`godel2`）进入，本仓库并没有重新证明它。

## 证明了什么，详情在哪里

### 有限超图分层

导入 `MSTNF.Layers` 即可使用抽象图和不动点理论。第 1 层用
`LogicalCarrier` 保证每个节点类 `q` 对应唯一公开端口，同一个边 `q`
的候选项得到一致的准入结论。边保留有序的前提出现项及见证，拒绝定理给出
未满足的检查或类前提。
单边准入和整图构造都满足 `hasMSTNFProfile`。它们的商保留有序的逻辑边键
和端口绑定。整图代表同时保留准入边与各候选项的拒绝原因。重复的逻辑
端口产生有类型的整图拒绝。

第 2 层定义基于半环的迭代、最小不动点、并集与投影视图。布尔闭包有有限
轮次上界，并支持经过检查的强连通分量分解、精确的撤回更新、肯定证书及
限定范围的否定证书。收敛定理适用于非负权的 min-plus、有秩无环图上的
max-plus，以及有限标记的溯源半环。单前提的前驱规则给出 max-plus
引擎计算并行关键路径的特例。投影截断保留读者的观察结果，重新求值
仍会刷新读依赖。

经过检查的求值模型也满足 `hasMSTNFProfile`。边权重只依赖逻辑边键。
每个模型固定其代数和步进语义，其商标识准入规则、种子和检查轮次。
准入时，代表给出最小不动点。拒绝时，残差记录指定轮次尚未稳定。
有限溯源模型按包含的单项式集合识别行列表。

组件结构与成员和规则的枚举顺序无关。求值请求还标识所读的观察、代数、
语义和参数。组件分裂或合并时，导出端口沿用成员的逻辑名称。

这些接口接受有限的逻辑输入及其证明前提。字节存储、运行来源和项目实际
输入的正确性由对应项目实例说明。分层定理的审计记录见
`evidence/rcc/instance_axiom_audit.txt`。

第 3 层定义通用实例契约。绑定将实例声明的输入关联到共享的超图和不动点求值。
Lean 证明了生产者一致性、跨实例复合、依据实际读取刷新订阅，以及具名拒绝与恢复的定律。
RCC 闭合证书存在，当且仅当 7 项实例条款全部成立。各项目提供自己的解释、绑定证明和一致性证据。

*Intents* 中登记的每一条陈述，都对应本仓库里的一条 Lean 4 定理（`evidence/claims_check.txt`）；公理和适用范围见 *Intents* 和 *What this does NOT claim*。完整的论证、每一条定理名，以及怀疑者会问的问题，见 [`docs/RATIONALE.md`](docs/RATIONALE.md)（中文：[`docs/RATIONALE.zh-CN.md`](docs/RATIONALE.zh-CN.md)）。

关于那条最初的要求本身，有三个问题仍未解决，本仓库不作宣称：
- 只从这条要求出发，自动化地重跑一遍，能否得到同一个范式；
- 这条要求本身是否最小；
- MST-NF 是否是它唯一能逼出的结构。

---

## 一段话说明理论

MST-NF 用四个结构角色来描述一个决策系统：商 **q**、准入谓词 **a**、代表元选择 **σ** 和有类型的残差 **ρ**。分层理论以这一执行模型为第 0 层，并在第 1 至 3 层分别定义有限超图、基底半环不动点和通用实例契约。Lean 开发中定义了四个角色的义务（`ExecModel`、`hasMSTNFProfile`），并证明了 *Intents* 中列出的陈述：每个决策函数都有四部分分解（`completeness_theorem`）；没有哪个角色是多余的（`deleting_each_role_breaks_semantics`）；这四个角色作为独立诊断基是最小的（`standard_basis_is_minimal_independent_diagnostic_basis`）；两个 kernel-exact 且满射的商是同构的（`kernel_exact_iso`）；一个 core object 是 exact 的，当且仅当它的两类残差都为空（`exact_iff_empty_residues`）。带 profile 的模型可以组合：tagged sum、product 与顺序复合都保持 MST-NF profile（`sum_profile`、`prod_profile`、`seq_profile`）。两个模型之间的翻译（hop）本身也是一个模型，它的正确性就是该模型上没有残差（`hopCorrect_iff_exact`）；这种正确性沿顺序复合、sum 与 product 组合（`hop_seq_correct`、`hop_sum_correct_iff`、`hop_prod_correct`），可以带时钟和具名的资源残差（`clock_hop_seq_correct`），并可在递归结构上由逐节点的交换方块推出（`hopCorrect_of_localSquares`），其中逐节点构造的模型满足 profile（`recModel_profile`）。对带时钟的 hop，资源充分性（`MSTNFResourceAdequateMWE`）要求：每个语义层的源观察，在翻译后的输入上总存在某个目标时钟也给出语义层的观察（H-progress）：其精确（解码）形式更强，两种形式都沿可行域的像条件顺序复合，且其见证将资源充分性与带时钟的 hop 正确性分离（`AdequateWitness.clock_correct_but_not_adequate`）。hop 的正确性也以关系形式陈述：一个关系 hop 见证实际的源代表元、实际翻译出的 raw、目标对它的准入以及两边求值之间的关系，这种形式可复合（`relHopAt_seq`、`relHopOn_seq`、`relHopOn_comp`），与可执行的 Boolean 检查一致（`relHopCorrect_total_bool_iff`，并由此恢复 `hop_seq_correct`：`hop_seq_correct_relational`），且把固定时钟的资源策略读成允许目标 limit 的关系（`clock_resource_relHopAt_iff`）。在对所有源结果都满足前向正确性时，确定的目标给出反向方向（`forward_determinate_backward`、`execModel_forward_backward`、`relHopCorrect_backward_actual`），所需假设也分别被证明是必要的（`target_determinism_needed`、`source_nonempty_needed`、`success_only_forward_insufficient`）。运行时结果把值、具名拒绝与资源上限区分开（`runtimeRefines_trans`、`runtime_refusal_preserved`、`allowed_limit_not_value`、`runtime_limit_chain`），并以具名诊断的实例固定各种缺席形态（`absent_translation_named`、`target_refusal_named`、`absent_middle_no_final_witness`）。对结果的观察按由粗到细排序并商成信息类的格（`quotient_order`、`coarser_iff_quotient_factor`、`join_lub`、`meet_glb`）；hop 正确性可向更粗的视图迁移（`hopCorrect_coarsen`、`relHopOn_coarsen`、`relHopOn_observation_seq`），对带仪表的运行读数按预期比较，而堆计数与步数互不可比（`value_coarsenings`、`heap_steps_incomparable`、`exposing_heap_needs_counts`），且每个观察器都提升到完整运行时结果上并保持拒绝与上限标记（`liftRuntime_agreement`、`runtime_value_coarsenings`）。hop 的正确性还有索引形式（`MSTNFIndexedRunMWE`、`MSTNFIndexedRelationalHopMWE`）：预算序是显式声明的（`BudgetOrder`），目标资源的上界是关于源索引的单调映射（`FuelBound`，由 `FuelBound.comp` 复合），`RunRefines` 要求在上界之上的充分性、反向的值可靠性和每个目标索引处的具名拒绝；它可顺序复合（`RunRefines.seq`），沿声明的视图变换迁移（`source_transport`、`target_transport`），且对原生 Option/Except 解释器恰好就是充分性加安全性这一对条件（`ofOption_ofExcept_iff`），其中两坐标的 fuel-步数形状作为该实例恢复（`stepShape_iff_runRefines`）。具名部分箭头把失败的阶段保留在错误载体的和上（`namedSeq_ok_iff`、`namedSeq_error_left_iff`、`namedSeq_forgetError`），已准入的 raw 通过模型自身的 sigma 被规范地选出，并对拒绝和缺失代表元给出具名拒绝（`selectRaw_ok`、`selectRaw_targetRejected`、`selectRaw_representativeMissing`、`selectRaw_exists`）。索引关系 hop 对每个成功携带自己的单调上界，并经 `namedSeq` 复合（`indexedRelHopAt_seq`、`indexedRelHopOn_seq`、`indexedRelHopOn_comp`）；载体映射与其定律打包即为声明的通路（`DeclaredPassage.comp_laws`）；通路锚定到模型族，其中 raw 视图与类视图由商律一致（`family_raw_class_value`、`family_raw_class_refusal`、`rawPassage_select`、`raw_rep_arrow_ok_iff`）；拒绝上报经声明的名字映射迁移（`report_runtime_refusal`、`refusalTransport_seq`）；原顺序复合律作为特例恢复（`relHopOn_seq_indexed`）。全部内容都针对 Lean 4.14.0 与 Mathlib v4.14.0 做了机器检查；本 README 说明这一点确立了什么、没有确立什么；原始证据见 [`evidence/`](evidence/)。

## 仓库内容、Intents、清单与许可

"仓库内容"、"Intents"（定理表）、"来源"和"清单"这几节只提供英文版，见 [README.md](README.md)。其余各节的中文翻译如下。

## 信任边界

* **工具链：**`leanprover/lean4:v4.14.0` 与 Mathlib `v4.14.0`（rev `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`，固定在 `lake-manifest.json` 中）。`MSTNFDefsPred` 不导入任何东西。
* **公理画像**（`scripts/AxiomAudit.lean`，`evidence/axiom_audit.txt`）覆盖 127 个模块中的 3068 条定理。用户公理、`sorry` 定理和 `native_decide` 定理均为零。1678 条定理不使用公理，668 条使用 `propext`，632 条使用 `propext` 与 `Quot.sound`，43 条使用 `Quot.sound`，**47 条使用 `Classical.choice`**（44 条同时使用 `propext` 与 `Quot.sound`，2 条单独使用，1 条同时使用 `Quot.sound`）。
* **`native_decide`：**本仓库中没有。`MSTNFConcreteAbstractEquivMWE` 的开发源码最初对三条桥接定理使用 `native_decide`；开发仓库现已改用 `decide`，因此由内核检查，陈述不变（`evidence/native_decide.txt`）。
* **内核复核**（`evidence/`）：
  * `lean4checker`（标签 `v4.14.0`，提交 `bee437b`）把 1.0 版的这 27 个模块的每个常量重放到全新环境中，使用 Lean 内核：**27/27 通过**（`evidence/kernel_replay_per_module.txt`）。此后加入的模块（`MSTNF/r2/`、`MSTNFFiniteInstanceMWE`、组合、hop、递归、资源充分性、关系 hop、前向/反向、运行时精化、观察序与索引运行模块）由构建时的 Lean 内核检查（`lake build`，或 `evidence/build.txt` 记录的逐模块编译），不在这些重放中，也不在 Nanoda 的导出中。对 `MSTNFConcreteAbstractEquivMWE`、`MSTNFT1BridgeClosureMWE`、`MSTNF3Form4FormEquivMWE` 的 `--fresh` 重放（把它导入的全部常量，包括 Mathlib，重放到空环境中）退出码为 0。 对 `MSTNF3FormOmegaForcedProbeMWE`（它导入整个 `Mathlib.Tactic`）的 `--fresh` 重放因内核确定性超时（kernel deterministic timeout）而中止；这是资源上限，不是类型错误，对该模块的逐模块重放与 Nanoda 检查均通过。 它使用的是*同一个*内核；它能发现环境篡改和不可重放的声明，但它不是第二个内核。
  * **Nanoda**（`nanoda_lib` `v0.3.2`，提交 `66cca78`）是独立的 Rust 内核实现，它检查这 27 个模块的 1077 个定理和定义常量及其全部依赖的导出：**`Checked 3908 declarations with no errors`**（无错误），只允许 `propext`、`Classical.choice`、`Quot.sound`（`evidence/nanoda/`）。导出器是 `lean4export`（格式 2.0.0），带一个小补丁（限定 `HashMap`）以便在 Lean 4.14.0 上编译。
  * 反例对照：较早版本的 `MSTNFConcreteAbstractEquivMWE`（含 `native_decide`）被两个工具拒绝（`lean4checker`：`unknown declaration …_nativeDecide_1`；Nanoda：`unpermitted axiom "Lean.ofReduceBool"`）。
* **分层定理审计**（`scripts/LayersAudit.lean`，`evidence/rcc/instance_axiom_audit.txt`）覆盖 67 个模块和 1713 条定理。该回执还记录了对通用实例及回放模块中 221 条定理的专项审计。两项审计只允许 `propext` 与 `Quot.sound`。
* **断言闸门**（`evidence/CLAIMS.json`，`evidence/rcc/claims_*`）：注册表列出 README 与 `docs/RATIONALE.md`（英文和中文）中陈述性质的句子及其引用的定理；检查程序确认每条被引用的定理都存在于本仓库，且陈述哈希与允许的公理与记录一致。它不检查句子是否不超出其定理；那一评审记录在 `evidence/audit/`。RCC 可执行程序对该断言图的结果是 **Closed**。对每条断言与其定理的独立评审记录在 `evidence/audit/`。RCC 运行与该评审覆盖 1.0 版的断言（C01–C25）；之后的断言（C26–C49）由 `scripts/ClaimsCheck.lean` 检查（`evidence/claims_check.txt`）。
* **对 intents 的 RCC 闭合判定**（`evidence/rcc/`）：这些 intents 还在"intent 定理 → 假设 → 生产者"的义务图上运行过 RCC 可执行程序。非空洞读法（存在一个生产者表明假设可满足）：**11/11 Closed**。严格读法（生产者必须是泛型的）：**7 个 Closed，4 个 Await**。

## 本仓库不宣称什么

* **不宣称 Lean 4.14.0、Mathlib 或内核是正确的。**Nanoda 用第二个实现复核了内核的判定；两者实现的是同一套类型论，也都不检查一个陈述是否表达了它的文字描述。断言闸门只检查每个陈述性质的句子点名了陈述已被固定的定理；它不能代替人去读这些定理。
* **导出范围**是本仓库的 1077 个常量及其依赖，由一个为在 Lean 4.14.0 上运行而打过补丁的导出器生成；导出器或检查器自身的缺陷不在这里验证的范围内。
* **充分性是有边界的。**无第五角色的陈述，在其模块的可容许角色语言之内成立。它的封闭实例（`noIndependentFifth_for_coreProfile`）按定义成立，`MSTNoFifthRoleIntegrationMWE` 只覆盖 profile 已经蕴含的候选。两者都不证明将来不会有理论加入一个独立维度。
* **最小性是相对的。**它是独立诊断能力的最小性，不是任意编码的最小性。该定理的签名里有一个 `complete B` 假设，证明并没有使用它。
* **profile 不是安全性保证。**`hasMSTNFProfile` 并不蕴含每个类至多有一个原始输入被接受（`AtMostOneAdmit`，一个单独的条件），也不把系统的输出与代表元或残差绑定。
* **有条件的、针对特定模型的陈述。**`sameClass_sameOutcome` 需要 `quotientFactorization`；exactness 定理针对 `CoreObject`，完备性陈述针对决策函数 `C : E → Option X`，profile 陈述针对 `ExecModel`。本仓库没有给出这三个模型之间的单一映射。
* **哥德尔墙结果针对的是抽象模型。**哥德尔定理以 `GodelFramework` 的字段 `godel2` 进入，没有被重新证明；对每个自应用算子都成立的形式不作宣称；弱框架的情形是一个恒为假的步关系。
* **fixture 是有限的。**conformance 和 concrete↔abstract 定理检查的是有限 fixture，并不说明某个运行时实现是正确的。一些模块注释中提到的 Python 与 OCaml 适配器不属于本仓库。
* **RCC 判定是一致性证据，不是独立证明。**提取器与实例数据由与该理论相同的一方产生；复现它们需要 RCC 库，本仓库不含它。
* **历史与研究立场不是定理。**起源故事、幻觉分类、"重分类即收敛"、"这个形式让任何系统都能展开成四个部分并用同一种证明形状"的说法，以及关于 Residua 的陈述，都是项目自己的，这里没有一条被检查。
* **组合定律关于模型，而不是关于某个具体的翻译器。**hop、时钟与递归定理对满足其假设的每个 `ExecModel` 成立。`bootstrap_instance` 把逐 hop 的带时钟正确性和不动点证据作为假设，并不为任何具体编译器确立这些假设。
* **资源充分性只是 realization，且是通用的。**`resourceAdequate` 断言存在某个目标时钟避开资源停止；它不要求目标观察等于（解码后的）源观察——那个更强的精确形式（`resourceAdequateExact`）单独陈述与证明，且没有任何具体翻译被证明是充分的。顺序复合需要可行域的像条件；没有它复合律不成立（`AdequateWitness.image_needed`）。
* **关系化、前向/反向、运行时精化与观察序的定律都是关于 `ExecModel` 的通用定律。**没有证明任何具体翻译器、观察映射或仪表实现满足它们；前向/反向结果是结果层面的陈述，并不构造 small-step 反向模拟；`runtimePoint`、`refusalPoint` 与 `Run` 读数是该接口形状的有限见证，不是编译器集成测试。
* **索引 hop 与通路定律是契约，不是某个编译器实例。**没有证明任何具体程序、fuel 上界或预算族满足它们；`stepBound`、`singletonRelation`、`selectRaw` 与族视图是声明接口上的适配器，`stepShape_iff_runRefines` 是精确的量词适配器，不是关于某个具体编译器的证明。
* **应用不在范围内**（市场结构、缠论、DeFi、CRT/IET 接缝模块、自动生长），较早的 pre-NF 表述也不在范围内。
* **整体理论的 `closure_claim = 0`。** RCC 回放覆盖所列的分层条款。各项目证明自身实例的一致性。

## 复现

```sh
# 安装 elan: https://github.com/leanprover/elan
lake exe cache get                # Mathlib oleans（可选；否则 Mathlib 从源码构建）
lake build                        # 构建 MSTNFDefsPred 和 MSTNF；预期退出码 0
lake env lean scripts/PrintAxioms.lean   # 各 intents 的公理
lake env lean scripts/AxiomAudit.lean    # 全部定理：用户公理、sorry、native_decide、Classical.choice
lake env lean scripts/LayersAudit.lean   # 分层定理只依赖 propext 和 Quot.sound
CLAIMS=evidence/CLAIMS.json lake env lean scripts/ClaimsCheck.lean   # 每条断言都能解析；预期 failures = 0
# 内核重放（同一个内核，能发现环境篡改）：
git clone --branch v4.14.0 https://github.com/leanprover/lean4checker && (cd lean4checker && lake build)
for m in $(cat scripts/modules.txt); do lake env lean4checker/.lake/build/bin/lean4checker "$m"; done
# 独立内核（Nanoda）：见 evidence/nanoda/README.md
sha256sum -c MANIFEST.sha256      # 内容寻址清单
```

（在某些 macOS 版本上，编译好的 `lake exe cache get` / `lean4checker` 二进制会在 `dyld` 中中止；可以解释执行，例如 `lake env lean --run lean4checker/Main.lean <模块>`。）

三层 RCC 条款的回放命令见[证据说明](evidence/README.md#replay-the-layer-obligations)。

## 更新日志

每次发布均见 `CHANGELOG.zh-CN.md`（英文为 `CHANGELOG.md`）。2026-12-16 版加入复合与增量图定律；2026-12-11 版加入了通用实例理论。[RCC 回放](evidence/rcc/instance_intent_closure.txt)覆盖第 1 层 5 项、第 2 层 13 项和第 3 层 7 项条款。

## 许可

仓库采用 Apache-2.0（LICENSE），第三方声明见 NOTICES.md。
