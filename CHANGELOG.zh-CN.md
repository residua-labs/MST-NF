# 更新日志

本仓库的每一次发布，按时间倒序。日期为 UTC；每条注明它在 `main` 上的提交。声明编号见 `evidence/CLAIMS.json`。

## 2026-12-16 · 复合与增量图定律

- 增加一般连接树、调度和权限定律，以及通往 RCC 实例的桥接。
- 增加增量求值一致性、重算锥范围和重算轨迹的依赖优先顺序。
- 增加键控合并的回放分区、逐键冲突、规范插入顺序，以及 Q 一致日志重排下的九项语义观察定律。

`closure_claim = 0`。本版在层模型上给出九字段定律。以下生产对应的进展决定了哪些结论可以移植到 Trellis。

### 证据

- 全仓构建通过。仓库公理审计覆盖 127 个模块和 3,068 条定理：无用户公理、无 `sorry`、无 `native_decide`，使用 `Classical.choice` 的定理仍为 47 条。断言检查的 492 个条目全部通过。[构建](evidence/build.txt) · [仓库审计](evidence/axiom_audit.txt) · [断言检查](evidence/claims_check.txt)
- 分层定理审计覆盖 67 个模块和 1,713 条定理，只允许 `propext` 与 `Quot.sound`。RCC 回放对照 RCC `463031b4e885`，通过了第 1 层 5 项、第 2 层 13 项和第 3 层 7 项条款以及实例一致性对照用例。[回执](evidence/rcc/instance_axiom_audit.txt)
- 12-11 的内核回放和 Nanoda 导出覆盖 1.0 版的 27 个模块，本次未对新增模块重跑；新增模块由 `lake build` 经 Lean 内核检查。

### 普查剩余条目

- `production_merge_semantic_state_eq_of_inputPerm_qConsistent`。Trellis 有原生相等性定理。实际成员归约、顺序归约、失效读取和准入时钟到层模型的逐字段对应尚未齐全。
- `(cluster: 84 shortlisted)`。逐声明对照识别了可复用的库定律、层定律和 31 条生产器方程。该汇总行的归类仍待验收。
- `(cluster: 118 shortlisted)`。逐声明对照识别了 15 条生产精化。回放分区覆盖其中一个边界，其余精化仍需生产读取和后续阶段的证据。

## 2026-12-15 · 许可证声明

### 变更

- 仓库仍为 Apache-2.0（LICENSE）。第三方声明见 NOTICES.md。NOTICE 在 cedar-spec 的 Apache-2.0 声明下加入 Copyright Cedar Contributors，并把 evidence/nanoda/lean4export_414.patch 标为 leanprover/lean4export 的 Apache-2.0 材料。evidence/rcc/GraphGeneric.lean.txt、evidence/rcc/Inst.lean.txt 与 evidence/rcc/InstJson.lean.txt 标明为 Residua Labs 自己的作品，采用 Apache-2.0。定理和证明没有改动。

## 2026-12-11 · 第 3 层实例理论

### 新增

- 将项目输入解释为有限图和不动点请求的通用契约，并在同一输入上比较生产器观察与参考结果。
- 源绑定、实例化和跨实例复合定律。订阅定律使用实际读取轨迹。结果定律保持具名拒绝，并区分成功恢复。

### 变更

- 公共入口 `MSTNF.Layers` 现同时提供实例接口、超图和不动点理论。各项目提供自己的解释、绑定及生产器一致性证明。[分层理论简述](docs/LAYERS.zh-CN.md)

### 证据

- RCC 回放通过第 1 层 5 项、第 2 层 13 项、第 3 层 7 项条款，实例一致性对照也通过检查。回放使用独立 RCC 的 `463031b4e885` 版本。[回放回执](evidence/rcc/instance_intent_closure.txt) · [上游固定记录](rcc-replay/RCC/UPSTREAM)
- 分层审计覆盖 57 个模块中的 1,327 条定理。实例和回放专项审计覆盖 5 个模块中的 221 条定理。两项审计只允许 `propext` 和 `Quot.sound`。[专项审计](evidence/rcc/instance_axiom_audit.txt)
- 全仓构建通过。全仓公理审计覆盖 117 个模块中的 2,780 条定理，断言检查的 492 个条目全部通过。[构建](evidence/build.txt) · [全仓审计](evidence/axiom_audit.txt) · [断言检查](evidence/claims_check.txt)

## 2026-12-10 · 有限超图与不动点理论

### 新增

- 第 1 层定义有限逻辑图、带见证的规则准入、有类型的拒绝，以及对求值保持准入规则的商。
- 第 2 层定义基底半环迭代和最小不动点。新增经过检查的布尔分量求值和证书、精确的种子撤回，以及所述加权定义域上的收敛与视图定律。

### 变更

- `MSTNF.Layers` 通过同一入口提供有限超图和不动点接口。图构造与求值模型满足共同的执行条件。[分层理论简述](docs/LAYERS.zh-CN.md)

### 证据

- 首次分层审计覆盖 52 个模块中的 1,152 条定理，至多使用 `propext` 和 `Quot.sound`。RCC 回放覆盖第 1 层 5 项和第 2 层 13 项条款。[分层审计](evidence/layer_check.txt) · [回放回执](evidence/rcc/intent_closure.txt)

## 2026-11-26：索引关系 hop、具名通路、步数索引形状
提交 `9ec3d06`、`3e3a312`。`MSTNF/algorithms/` 新增模块：`MSTNFIndexedRunMWE`、`MSTNFNamedPassageMWE`、`MSTNFIndexedRelationalHopMWE`、`MSTNFModelRunPassageMWE`、`MSTNFIndexedStepShapeMWE`、`MSTNFIndexedLegacyMWE`。
- C56 带声明式单调 fuel 上界的索引运行：RunRefines 契约及其定律。
- C57 具名部分箭头保留按阶段标记的拒绝；规范 raw 选择只使用模型自身的 sigma 与准入。
- C58 索引关系 hop 对每个成功携带单调上界并可复合；声明的载体通路像编译阶段一样复合。
- C59 锚定到模型族的载体通路：raw 视图与类视图由商律一致。
- C60 原生 fuel-步数充分性形状与运行精化一致。
- C61 未索引的关系 hop 定律由索引复合恢复。
共 57 条定理；原顺序复合律仅由索引复合重新证明。没有新增 `Classical.choice`。

## 2026-11-26：关系型 hop、观察序、运行时结果
提交 `a0500ee`、`e40d3f1`。`MSTNF/algorithms/` 新增模块：`MSTNFRelationalHopMWE`、`MSTNFForwardBackwardMWE`、`MSTNFRuntimeRefinementMWE`、`MSTNFObservationMWE`、`MSTNFObservationHopMWE`、`MSTNFObservationRuntimeMWE`。
- C50 ExecModel 上的关系型 hop：以结果关系表述的正确性、它的组合、布尔桥。
- C51 对全部结果的前向正确性，在目标确定时给出后向方向。
- C52 运行时结果把值、拒绝原因和资源上限区分开。
- C53 观察序：投影按商构成信息类的格。
- C54 hop 正确性可以迁移到更粗的观察类。
- C55 观察者可以提升到完整的运行时结果。
共 58 条定理；等式组合律 `hop_seq_correct` 作为关系型组合律的特例推出。没有新增 `Classical.choice`。

## 2026-11-24：资源充分性
提交 `76d15f0`、`2d7a7de`。`MSTNFResourceAdequateMWE`。
- C49 带时钟 hop 的资源充分性（H-progress）：精确形式更强，两种形式都能经可行域像条件顺序组合，见证给出 H-witness 的形状。

## 2026-11-24：组合、hop 与递归
提交 `e2f0640`、`65e0cfd`、`996f353`、`921f434`。ExecModel 上的和、积、顺序与至多一次组合（`MSTNFComposition*`）；hop 正确性、它的组合以及递归组合律（`MSTNFHop*`、`MSTNFRecComposeMWE`）；审计、声明检查和公理清单扩展到这些模块。

## 2026-11-22：R2
提交 `3aee6a2`。活跃类剖面、定律 P1 至 P9、PreKey 与 Reason 两层、有限实例、Cedar 桥（`MSTNF/r2/`）。

## 2026-10-30：choice 普查
提交 `11afc15`、`780f25b`、`559f693`、`9cf3fda`。P1-B 分解改为在内核商上陈述；从 6 个声明中去掉附带的 `Classical.choice`（其余 19 个 choice 定理列在公理普查中）。

## 2026-10-24：1.0
提交 `a142e6a`、`1ee4043`。决策系统的四角色规范形（Lean 4.14.0）。
