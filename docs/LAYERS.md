# MST-NF layered theory

English · [简体中文](LAYERS.zh-CN.md)

MST-NF starts from four roles for a decision. A finite hypergraph organizes those
decisions into rules. An algebra gives the rules a fixed-point meaning. An
instance connects that meaning to inputs and observations defined by a project.
Import `MSTNF.Layers` for the graph, fixed-point and instance interfaces.
[Lean imports](../MSTNF/Layers.lean)

## Layer 0 · Execution model

For a raw input, **q** gives its quotient class, **a** decides admission of that
class, **σ** supplies a representative of an admitted class, and **ρ** gives a
typed residue for a refused class. `ExecModel` and `hasMSTNFProfile` state the
model and its obligations. The raw outcome factors through the class.
`input_dichotomy` gives a representative or a named residue for each input of
a model with the profile. `deleting_each_role_breaks_semantics` gives witnesses
for the necessity of the four roles.
[Execution model](../MSTNF/algorithms/MSTNecessityExecModelMWE.lean) ·
[Input dichotomy](../MSTNF/algorithms/MSTNFProfileDichotomyMWE.lean) ·
[Role necessity](../MSTNF/algorithms/MSTNecessityRoleAblationMWE.lean)

The upper layers reduce to this base through the graph and evaluation models.
The profile is an obligation on the supplied abstract model and concerns its
active classes. The repository build and axiom audit cover the foundational
modules.
[Build receipt](../evidence/build.txt) · [Axiom audit](../evidence/axiom_audit.txt)

## Layer 1 · Finite hypergraph

A node has a logical class and port, and an admitted node has a representative under the model's profile.
A candidate hyperedge is a rule from an ordered list of premise occurrences to
a head, with a witness. Admission checks the rule and the classes of the head and witness.
The graph keeps admitted edges and records typed causes for refused candidates.
`Carrier.checkLogicalIdentity_iff` characterizes the identity check, and
`mem_admissionCauses_iff` characterizes the reported causes. The
`graphEdgeExecModel_hasMSTNFProfile` and
`graphConstructionModel_hasMSTNFProfile` theorems reduce edge admission and graph
construction to Layer 0. `LogicalCarrier.quotientWeightedRules_congr` preserves
the weighted rules across the quotient when the admitted logical graph and
key-indexed weights agree. The finite permutation kernel enumerates finite local
relabelings exactly, and its byte order and finite-minimum laws support graph
canonicalization.
[Graph core](../MSTNF/Layers/Graph/GraphLayerCore.lean) ·
[Edge model](../MSTNF/Layers/Graph/GraphExecModel.lean) ·
[Graph model](../MSTNF/Layers/Graph/GraphConstructionExecModel.lean) ·
[Weighted quotient](../MSTNF/Layers/Graph/GraphWeightedQuotient.lean) ·
[Finite permutation](../MSTNF/Layers/Graph/FinitePermutation.lean)

These laws concern finite logical inputs with their declared identity and
admission checks. The **5 RCC clauses** cover identity, admission, the edge and
graph models, and passage to weighted rules.
[Clause statements](../rcc-replay/LayerIntentClosure.lean) ·
[Replay receipt](../evidence/rcc/instance_intent_closure.txt)

## Layer 2 · Ground-semiring fixed points

The algebra specifies how to combine premises and alternative derivations.
Iteration from seeds gives a least fixed point under the stated hypotheses.
The checked weighted evaluation has the Layer 0 profile
(`GraphEvaluation.model_hasMSTNFProfile`). Its accepted representative denotes
the least fixed point (`GraphEvaluation.representative_is_least`).
`boolean_bound_exact` gives the finite Boolean bound,
`checkedMinPlusRound_exists` covers nonnegative min-plus,
`checkedWeightedRound_dag_bound` covers max-plus on ranked acyclic graphs, and
`checkedProvenanceRound_bound` covers finite-token provenance.
[Evaluation model](../MSTNF/Layers/Graph/GraphEvaluationExecModel.lean) ·
[Boolean bound](../MSTNF/Layers/Boolean/Layer2.lean) ·
[Weighted bounds](../MSTNF/Layers/Boolean/WeightedChecked.lean) ·
[Provenance bound](../MSTNF/Layers/Boolean/ProvenanceChecked.lean)

Checked Boolean component evaluation and certificates relate results to the
mathematical closure. Positive certificates witness derivability and negative
certificates apply to their declared closed scope.
`withdraw_equals_fresh` equates incremental Boolean seed withdrawal with fresh
evaluation. `certified_viewChange_unique` shows that the change from a prior view is the same at any certified stabilization round. Projected equality can
preserve the value while reevaluation refreshes the read dependencies. The
**13 RCC clauses** include these laws and the component identity, union and
parallel span laws. The convergence, certificate and maintenance guarantees
apply on the domains specified by the respective theorems.
[Certificate checker](../MSTNF/Layers/Hyper/Certificate.lean) ·
[Scoped negative checker](../MSTNF/Layers/Boolean/ScopedSelectedNegative.lean) ·
[Withdrawal](../MSTNF/Layers/Boolean/SeedWithdrawal.lean) ·
[Projected views](../MSTNF/Layers/Boolean/WeightedView.lean) ·
[Clause statements](../rcc-replay/LayerIntentClosure.lean) ·
[Replay receipt](../evidence/rcc/instance_intent_closure.txt)

## Layer 3 · Generic instance contract

A project supplies its input semantics, graph interpretation, algebra
registration, and observation. It proves a `Binding` between these semantics
and the interpretation and establishes conformance of its producer on the
inputs it uses. `Interpretation.reduction_sound` relates execution to the
Layer 1 graph and Layer 2 evaluation.
`Binding.checked_producer_fact` derives the project's stated observation
from its binding and a successful same-input comparison with the reference.
`Binding.producer_facts_compose` uses the actual output of the first instance
as the input to the second.
[Algebra interface](../MSTNF/Layers/Instances/Algebra.lean) ·
[Interpretation and conformance](../MSTNF/Layers/Instances/Interpretation.lean)

For compatible projections, `endpoint_cutoff_refreshes_executed_trace`
preserves the endpoint value under the cutoff hypothesis and refreshes
subscriptions from the actual reads of both instances.
`refusal_recovery_changes_observation` ensures a status-preserving projection
distinguishes a refusal from a successful recovery.
`closure_iff_theory` characterizes an RCC closure packet by the **7 mandatory
clauses** for registration, reduction, source binding, conformance, composition,
read traces, and refusals and recovery. These are generic laws. Each project
establishes its own binding, producer conformance and adoption.
[Composition, subscriptions and status](../MSTNF/Layers/Instances/Cutoff.lean) ·
[Closure theorem](../rcc-replay/InstanceIntentClosure.lean) ·
[Replay receipt](../evidence/rcc/instance_intent_closure.txt)

`MSTNF.Instances.RCCObligation` is the reference RCC instance. Its positive
obligation graph is a witnessed Layer-1 hypergraph, its semantic verdict is
membership in the Layer-2 Boolean least fixed point or a named input residue,
and the pinned residue-aware RCC normalizer is the producer. The instance
proves the same-input checked producer fact; planted lying, wrong-seed and
omitted-candidate producers are refused.
[RCC obligation instance](../MSTNF/Layers/Instances/RCCObligation.lean)

## Verification

The release receipts bind the layer verification to MST-NF source
`41f9e0697926ce639e8bee59078af772209b7e4f`. The repository build succeeded, the
axiom audit inspected 3,068 theorems in 127 modules, and the claims checker
passed all 492 entries. The separate layer audit covered 1,713 theorems in 67
modules. The targeted instance and replay audit covered 221 theorems in five
modules. Both scoped audits allow only `propext` and `Quot.sound`. The RCC replay
checked the 5, 13 and 7 clauses and passed the instance conformance controls.
The verification concerns abstract finite structures. Each concrete project
establishes its own adoption and its claims about storage, execution provenance
and performance.
[Build](../evidence/build.txt) · [Repository audit](../evidence/axiom_audit.txt) ·
[Claims check](../evidence/claims_check.txt) ·
[Scoped audits](../evidence/rcc/instance_axiom_audit.txt) ·
[RCC replay](../evidence/rcc/instance_intent_closure.txt)

The replay uses the independent Relative Closure Calculus at the version
in the [upstream pin](../rcc-replay/RCC/UPSTREAM) [1].

## Reference

1. Residua Labs contributors. *Relative Closure Calculus*. Lean 4 formalization,
   2026. [Pinned source](https://github.com/residua-labs/RCC/tree/463031b4e885ace84978d3e8bbeda08ae11f45c1).
