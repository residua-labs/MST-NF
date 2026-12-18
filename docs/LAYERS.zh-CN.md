# MST-NF 分层理论

[English](LAYERS.md) · 简体中文

MST-NF 从一次决策的四种结构角色出发。有限超图把这些决策组织成规则，代数赋予规则不动点语义，实例把这一语义连接到项目定义的输入和观察。导入 `MSTNF.Layers` 可使用超图、不动点与实例接口。
[Lean 入口](../MSTNF/Layers.lean)

## 第 0 层 · 执行模型

对原始输入，**q** 给出其商类，**a** 判定该类的准入，**σ** 给出准入类的代表元，**ρ** 给出拒绝类的有类型残差。`ExecModel` 和 `hasMSTNFProfile` 定义模型及其义务。原始输入的结果经商类分解。`input_dichotomy` 证明，满足该条件的模型对每个输入给出代表元或具名残差。`deleting_each_role_breaks_semantics` 给出四种角色各自不可缺少的见证。
[执行模型](../MSTNF/algorithms/MSTNecessityExecModelMWE.lean) ·
[输入二分](../MSTNF/algorithms/MSTNFProfileDichotomyMWE.lean) ·
[角色必要性](../MSTNF/algorithms/MSTNecessityRoleAblationMWE.lean)

上层通过图构造模型和求值模型归约到这一基座。上述条件由给定的抽象模型满足，适用于有原始输入映入的类。全仓构建和公理审计覆盖这些基础模块。
[构建回执](../evidence/build.txt) · [公理审计](../evidence/axiom_audit.txt)

## 第 1 层 · 有限超图

节点具备逻辑类和端口，并在满足模型条件且准入时拥有代表元。候选超边是从有序前提出现项到规则头部的准入规则，附带一个见证。准入检查规则、规则头部的类和见证的类。图保留准入边，并为被拒绝的候选边记录有类型的原因。`Carrier.checkLogicalIdentity_iff` 刻画逻辑身份检查，`mem_admissionCauses_iff` 刻画报告的拒绝原因。`graphEdgeExecModel_hasMSTNFProfile` 和 `graphConstructionModel_hasMSTNFProfile` 分别把边准入和整图构造归约到第 0 层。若准入图的逻辑身份与按逻辑键给出的权重一致，`LogicalCarrier.quotientWeightedRules_congr` 保证加权规则经商保持。有限排列核精确枚举有限局部重标号，其字节序和有限最小元定律支撑图规范化。
[图核心](../MSTNF/Layers/Graph/GraphLayerCore.lean) ·
[边模型](../MSTNF/Layers/Graph/GraphExecModel.lean) ·
[图模型](../MSTNF/Layers/Graph/GraphConstructionExecModel.lean) ·
[加权商](../MSTNF/Layers/Graph/GraphWeightedQuotient.lean) ·
[有限排列](../MSTNF/Layers/Graph/FinitePermutation.lean)

定律适用于具备所声明的身份条件和准入检查的有限逻辑输入。**5 项 RCC 条款**覆盖身份、准入、边模型、图模型和向加权规则的传递。
[条款陈述](../rcc-replay/LayerIntentClosure.lean) ·
[回放回执](../evidence/rcc/instance_intent_closure.txt)

## 第 2 层 · 基底半环不动点

代数规定如何组合前提和备选推导。在所述假设下，从种子迭代得到最小不动点。经过检查的加权求值满足第 0 层条件（`GraphEvaluation.model_hasMSTNFProfile`），其准入代表元表示最小不动点（`GraphEvaluation.representative_is_least`）。`boolean_bound_exact` 给出布尔情形的有限迭代界，`checkedMinPlusRound_exists` 覆盖非负 min-plus，`checkedWeightedRound_dag_bound` 覆盖具有秩的无环图上的 max-plus，`checkedProvenanceRound_bound` 覆盖使用有限标记集合的来源追踪。
[求值模型](../MSTNF/Layers/Graph/GraphEvaluationExecModel.lean) ·
[布尔迭代界](../MSTNF/Layers/Boolean/Layer2.lean) ·
[加权迭代界](../MSTNF/Layers/Boolean/WeightedChecked.lean) ·
[来源追踪迭代界](../MSTNF/Layers/Boolean/ProvenanceChecked.lean)

经过检查的布尔分量求值和证书把结果与数学闭包联系起来。正证书见证可推导性，负证书适用于其声明的封闭范围。`withdraw_equals_fresh` 证明增量撤回布尔种子的结果与重新求值一致。`certified_viewChange_unique` 证明从给定旧视图出发，任意经认证的稳定轮次给出相同的投影变化。投影相等时可以保留值，同时由重新求值刷新读取依赖。**13 项 RCC 条款**包含这些定律以及分量身份、并合与并行跨度定律。收敛、证书和增量维护的保证适用于各定理所规定的定义域。
[证书检查](../MSTNF/Layers/Hyper/Certificate.lean) ·
[限定范围的负证书](../MSTNF/Layers/Boolean/ScopedSelectedNegative.lean) ·
[撤回](../MSTNF/Layers/Boolean/SeedWithdrawal.lean) ·
[投影视图](../MSTNF/Layers/Boolean/WeightedView.lean) ·
[条款陈述](../rcc-replay/LayerIntentClosure.lean) ·
[回放回执](../evidence/rcc/instance_intent_closure.txt)

## 第 3 层 · 通用实例契约

项目提供其输入语义、图解释、代数注册与观察，证明语义与解释间的 `Binding`，并在自身输入上确立生产器的一致性。`Interpretation.reduction_sound` 把执行归约到第 1 层的图和第 2 层的求值。`Binding.checked_producer_fact` 由绑定证明及同一输入上与参考求值相符的检查结果推出项目声明的观察性质。`Binding.producer_facts_compose` 使用第一个实例的实际输出作为第二个实例的输入。
[代数接口](../MSTNF/Layers/Instances/Algebra.lean) ·
[解释与一致性](../MSTNF/Layers/Instances/Interpretation.lean)

对兼容的投影，`endpoint_cutoff_refreshes_executed_trace` 在满足截断假设时保持端点的值，并按两个实例的实际读取刷新订阅。`refusal_recovery_changes_observation` 保证保持状态的投影能区分拒绝与成功恢复。`closure_iff_theory` 证明 RCC 闭合包的存在等价于 **7 项必需条款**同时成立，覆盖注册、归约、源绑定、一致性、复合、读取轨迹以及拒绝与恢复。这些是通用定律。每个项目负责确立自己的绑定、生产器一致性和采用情况。
[复合、订阅和状态](../MSTNF/Layers/Instances/Cutoff.lean) ·
[闭合定理](../rcc-replay/InstanceIntentClosure.lean) ·
[回放回执](../evidence/rcc/instance_intent_closure.txt)

`MSTNF.Instances.RCCObligation` 是 RCC 的参考实例。其正义务图是第 1 层带见证超图；其语义判定是第 2 层布尔最小不动点中的成员关系，或一个命名的输入残余；带残留分支的固定 RCC 归一器就是生产器。该实例证明了同一输入上的受检生产器事实；植入的说谎、错误种子和遗漏候选生产器都会被拒绝。
[RCC 义务实例](../MSTNF/Layers/Instances/RCCObligation.lean)

## 验证

发布回执将分层验证绑定到 MST-NF 源码 `41f9e0697926ce639e8bee59078af772209b7e4f`。全仓构建通过，公理审计检查了 127 个模块中的 3,068 条定理，断言检查的 492 个条目全部通过。独立的分层审计覆盖 67 个模块中的 1,713 条定理，实例和回放专项审计覆盖 5 个模块中的 221 条定理。两项专项审计只允许 `propext` 和 `Quot.sound`。RCC 回放检查了 5、13、7 项条款，实例一致性的对照用例也通过了检查。验证针对抽象的有限结构。各项目负责确立自己的采用情况以及有关存储、执行来源和性能的声明。
[构建](../evidence/build.txt) · [全仓审计](../evidence/axiom_audit.txt) ·
[断言检查](../evidence/claims_check.txt) ·
[专项审计](../evidence/rcc/instance_axiom_audit.txt) ·
[RCC 回放](../evidence/rcc/instance_intent_closure.txt)

回放使用独立的 Relative Closure Calculus，版本见[上游固定记录](../rcc-replay/RCC/UPSTREAM) [1]。

## 参考文献

1. Residua Labs 贡献者。*Relative Closure Calculus*。Lean 4 形式化，2026。
   [固定版本源码](https://github.com/residua-labs/RCC/tree/463031b4e885ace84978d3e8bbeda08ae11f45c1)。
