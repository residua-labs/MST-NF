# MST-NF: Minimal Structure Theory Normal Form

English · [中文](README.zh-CN.md)

**A normal form for systems that decide. In an MST-NF model, every input falls in a class that is either admitted, with a representative, or refused, with a named residue, so no refusal is without a reason (`input_dichotomy`).**

*MST-NF: Minimal Structure Theory (Normal Form).* Lean 4 (v4.14.0, Mathlib v4.14.0); see *Trust boundary*.

## Layered theory

- **Layer 0 · Execution model.** A decision factors through its quotient class (`q`). Admission (`a`), representative choice (`σ`) and typed residue (`ρ`) give the obligations of `ExecModel`.
- **Layer 1 · Finite hypergraph.** Logical ports name node classes, and witnessed hyperedges apply admission rules to ordered premises. The edge and graph construction models satisfy the Layer 0 profile and report named refusals.
- **Layer 2 · Ground-semiring fixed points.** Boolean, min-plus, max-plus and finite-token provenance give the rules a meaning on their stated domains. The theory proves checked evaluation and certificate laws, exact Boolean withdrawal and projected view laws.
- **Layer 3 · Generic instance contract.** Instantiation reduces a project's declared semantics to the graph and evaluator. The generic laws cover composition, read subscriptions, refusals and recovery. Each project establishes its own binding and conformance.

The [layered theory overview](docs/LAYERS.md) links the definitions and theorems to the RCC replay of 5, 13 and 7 clauses for Layers 1, 2 and 3, respectively.

## Why

Every system that takes inputs and decides answers four questions, usually without saying so. This is true of a compiler, a package manager, a CI gate, a proof checker, and an AI agent.

| | Question | When it is left implicit |
|---|---|---|
| **q** | When are two inputs the same thing? | stale caches, dependency hell, "works on my machine" |
| **a** | What is allowed in? | rules scattered across `if` statements that nobody can state in full |
| **σ** | What is the canonical form of an admitted input? | many spellings of one thing; comparison and deduplication break |
| **ρ** | If an input is refused, why exactly? | inputs dropped silently; "something went wrong" |

The worst of these failures is the silent one: a system that produces a confident answer where nothing warrants one. In a language model this is called hallucination. In any system it is a decision that cannot be checked.

MST-NF makes the four answers explicit as four roles. For precise models of a decision system, the following hold:
- **the four roles suffice** to represent any decision function `C : E → Option X` (`completeness_theorem`), and, inside the admissible role language, a candidate fifth role factors through the four-role profile unless an explicit diagnostic witness for it is exhibited (`roleRepresentation_iff_noDiagnostic`);
- **none is redundant**: for each role there is a model where the other three hold and it fails (`deleting_each_role_breaks_semantics`);
- **the decomposition is unique up to isomorphism among kernel-exact surjective quotients** (`kernel_exact_iso`), and coarsest among valid ones (`canonical_is_coarsest`).

So a system modelled this way can be unfolded into the same four parts and checked part by part, which is the project's practice, not a theorem here. For a core object, "is it correct?" has a closed form: it is exact if and only if its two residues are empty (`exact_iff_empty_residues`). Conjunctive normal form plays a similar role in logic (an analogy only).

## Why a normal form, and not a design

MST-NF was not designed top-down. In the project's history it started from one requirement, given by the project owner when building a description language for market narratives (the abbreviation MST historically referred to Market Structure Theory):
- the description must be objective, precise and honest;
- it must be pure reasoning, with no statistical tolerance (even 99.99% is not accepted);
- it must be recursively complete;
- anything outside it must be named as the point where human judgment begins.

The project's notes describe each step of the development as forced because the previous one fell short of that requirement, and the same rule applied every time: find the residue, demand a witness, absorb it by a theorem if possible, and otherwise name it and open the smallest new layer. Bridging the result to other domains showed that it was not specific to markets. The notes describe the historical derivation as carried out under human guidance, with AI agents working as implementers and reviewers; none of this history is a theorem of this repository, and the source repositories are not published.

The four roles correspond, in the project's mapping, to parts of that requirement:
- the quotient `q` and admission `a` correspond to the functional roles "distinguish" and "constrain";
- precision (an admitted input gets a representative) corresponds to `σ`;
- honesty and recursive completeness (a refused input gets a named residue, never silently dropped) correspond to `ρ`.

`σ` and `ρ` can be merged into one "outcome" role as an encoding. What the theory proves is about independent diagnosis: merged roles can no longer both be independently diagnosed (`fused_roles_lose_independent_diagnostics`). Taking the four-role form as the normal form, because it keeps acceptance and refusal symmetric, is a design decision supported by that result, not a separate theorem.

## Why for agents, by agents

**By agents:** AI agents took part in developing and formalising the theory, under human guidance and adversarial review (see above).

**For agents:** a decision is useful to others only if it can be checked. In an MST-NF model, a representative exists only for an admitted class (`representative_only_if_admitted`), and every active class that is not admitted carries a named residue (`input_dichotomy`). Whether an agent's actual outputs are tied to them is the instance's own obligation: the model requires only that outcomes depend on the class (`quotientFactorization`). Used that way, an agent can still be wrong; what the model gives is that every refusal in it carries a residue (`input_dichotomy`).

Two research positions sit next to this and are not theorems of this repository: that insight comes from reclassifying what is already known, which in MST-NF terms is residue absorption; and that, applied to its own process, the theory never closes. For the second there is a formal statement about an abstract model: no `GodelFramework` reaches a terminal basis (`T1_parametric_in_framework`). Gödel's second incompleteness theorem enters only as a field of that structure (`godel2`); it is not re-proved here.

## What is proved, and where to read more

### Finite hypergraph layers

Import `MSTNF.Layers` for the abstract graph and fixed-point theory. Layer 1
uses `LogicalCarrier` to give each node class `q` one public port and require
consistent admission for candidate occurrences with the same edge `q`.
An edge retains its ordered premise occurrences and its witness. The refusal
theorems state which check or class premise failed.
The edge and whole-graph construction models satisfy `hasMSTNFProfile`.
Their quotient preserves the ordered logical edge keys and port bindings.
The graph representative retains admitted edges and per-candidate diagnostic
causes. Duplicate logical ports give a typed graph refusal.

Layer 2 defines the ground-semiring iteration, least fixed points, union, and
projected views. Boolean closure is finite and admits a checked SCC
decomposition, exact withdrawal maintenance, and positive and scoped
negative certificates. Weighted convergence covers the stated domains:
nonnegative min-plus, max-plus on ranked acyclic graphs, and finite-token
provenance. Unary predecessor rules specialize the max-plus engine to
parallel span. Projected cutoff preserves the reader's observation, while
a reevaluation refreshes its read dependencies.

The checked evaluation models also satisfy `hasMSTNFProfile`. Edge weights
depend on logical edge keys. Each model fixes its algebra and step
semantics, and its quotient binds the admitted rules, seeds and round.
An accepted representative denotes the least fixed point. A refusal records
instability at the requested round. The finite-provenance model identifies
row lists by the monomials they contain.

Component structure ignores the enumeration order of members and rules.
The evaluation request also identifies the reads, algebra, semantics and
parameters. Exported ports use the member's logical name across splits and
merges.

The interfaces take finite logical inputs and their proof hypotheses.
Accounts of stored bytes, execution provenance, and correctness of a
project's own inputs belong to that project's instance. The layer theorems
have a separate audit in `evidence/rcc/instance_axiom_audit.txt`.

Layer 3 defines a generic instance contract. A binding relates its declared
inputs to the shared graph and fixed-point evaluators. Lean proves producer
conformance, composition between instances, refresh of subscriptions from actual
reads, and the laws for named refusals and recovery. An RCC closure packet
exists exactly when the seven instance clauses hold. Each project supplies
its own interpretation, binding proof and conformance evidence.

Each statement registered under *Intents* resolves to a Lean 4 theorem in this repository (`evidence/claims_check.txt`); axioms and scope are under *Intents* and *What this does NOT claim*. The full argument, with every theorem named and the questions a skeptic would ask, is in [`docs/RATIONALE.md`](docs/RATIONALE.md).

Three questions about the founding requirement itself remain open, and are not claimed:
- whether an automated run from the requirement alone reproduces the same normal form;
- whether the requirement is minimal;
- whether MST-NF is the only structure it forces.

---

## The theory in one paragraph

MST-NF describes a decision system by four structural roles: a quotient **q**, an admissibility predicate **a**, a representative choice **σ** and a typed residue **ρ**. The layered theory uses this execution model as Layer 0, then defines finite hypergraphs, ground-semiring fixed points and the generic instance contract in Layers 1–3. The Lean development defines the obligations of the four roles (`ExecModel`, `hasMSTNFProfile`) and proves the statements listed under *Intents*: every decision function has a four-part decomposition (`completeness_theorem`); no role is redundant (`deleting_each_role_breaks_semantics`); the roles are minimal as an independent diagnostic basis (`standard_basis_is_minimal_independent_diagnostic_basis`); two kernel-exact surjective quotients are isomorphic (`kernel_exact_iso`); and a core object is exact if and only if its two residues are empty (`exact_iff_empty_residues`). Profiled models compose: tagged sums, products and sequential composites of profiled models again have the profile (`sum_profile`, `prod_profile`, `seq_profile`). A translation between two models (a hop) is itself a model, and its correctness is the absence of residue on it (`hopCorrect_iff_exact`); correctness composes sequentially, over sums and over products (`hop_seq_correct`, `hop_sum_correct_iff`, `hop_prod_correct`), with clocks and a named resource residue (`clock_hop_seq_correct`), and follows from per-node squares over recursive structure (`hopCorrect_of_localSquares`), where a model built node by node has the profile (`recModel_profile`). For clocked hops, resource adequacy (`MSTNFResourceAdequateMWE`) asks that every semantic source observation has some target clock with a semantic observation on the translated input (H-progress): its exact (decoder) form is stronger, both forms compose sequentially through the feasible-domain image condition, and its witnesses separate it from clocked-hop correctness (`AdequateWitness.clock_correct_but_not_adequate`). Hop correctness is also stated relationally: a relational hop witnesses the actual source representative, the actual translated raw, its admission and a relation between the two evaluations, and this form composes (`relHopAt_seq`, `relHopOn_seq`, `relHopOn_comp`), coincides with the executable Boolean check (`relHopCorrect_total_bool_iff`, from which `hop_seq_correct` is recovered: `hop_seq_correct_relational`) and reads the fixed-clock resource policy as a permitted-limit relation (`clock_resource_relHopAt_iff`). With forward correctness on every source outcome, a determinate target gives the backward direction (`forward_determinate_backward`, `execModel_forward_backward`, `relHopCorrect_backward_actual`), and each needed hypothesis is shown necessary (`target_determinism_needed`, `source_nonempty_needed`, `success_only_forward_insufficient`). Runtime outcomes keep values, refusal reasons and resource-limit labels distinct (`runtimeRefines_trans`, `runtime_refusal_preserved`, `allowed_limit_not_value`, `runtime_limit_chain`), with the named-diagnostics fixtures `absent_translation_named`, `target_refusal_named` and `absent_middle_no_final_witness`. Observations of an outcome are ordered from coarser to finer and quotient to a lattice of information classes (`quotient_order`, `coarser_iff_quotient_factor`, `join_lub`, `meet_glb`); hop correctness transports to coarser views (`hopCorrect_coarsen`, `relHopOn_coarsen`, `relHopOn_observation_seq`), instrumented run readings compare as expected while heap and step counts stay incomparable (`value_coarsenings`, `heap_steps_incomparable`, `exposing_heap_needs_counts`), and every observer lifts to full runtime outcomes preserving refusal and limit tags (`liftRuntime_agreement`, `runtime_value_coarsenings`). Hop correctness also has an indexed form (`MSTNFIndexedRunMWE`, `MSTNFIndexedRelationalHopMWE`): budget orders are declared (`BudgetOrder`), target-resource bounds are monotone maps of the source index (`FuelBound`, composed by `FuelBound.comp`), and `RunRefines` demands adequacy above the bound, backward value soundness and named refusals at every target index; it composes sequentially (`RunRefines.seq`), transports along declared view changes (`source_transport`, `target_transport`) and is exactly the adequacy-plus-safety pair for native Option/Except interpreters (`ofOption_ofExcept_iff`), with the two-coordinate fuel-and-step shape recovered as that instance (`stepShape_iff_runRefines`). Named partial arrows keep the failing stage in a sum of error carriers (`namedSeq_ok_iff`, `namedSeq_error_left_iff`, `namedSeq_forgetError`), and an admitted raw is selected canonically through the model's own sigma, with named refusals for rejection and for a missing representative (`selectRaw_ok`, `selectRaw_targetRejected`, `selectRaw_representativeMissing`, `selectRaw_exists`). An indexed relational hop carries its own monotone bound per success and composes through `namedSeq` (`indexedRelHopAt_seq`, `indexedRelHopOn_seq`, `indexedRelHopOn_comp`); a carrier map packaged with its laws is a declared passage (`DeclaredPassage.comp_laws`); passages anchor to a model family, where raw and class views agree by the quotient law (`family_raw_class_value`, `family_raw_class_refusal`, `rawPassage_select`, `raw_rep_arrow_ok_iff`); refusal reporting transports by declared name maps (`report_runtime_refusal`, `refusalTransport_seq`); and the original sequential law is recovered as a special case (`relHopOn_seq_indexed`). Everything is machine-checked against Lean 4.14.0 and Mathlib v4.14.0; this README states what that does and does not establish, and raw evidence is in [`evidence/`](evidence/).

## What is in the repository

112 theory modules, including 52 for the finite hypergraph layers.

| Directory | Contents |
|---|---|
| `MSTNF/Layers/` | logical hypergraphs and admission, semiring fixed points, checked Boolean certificates and updates, and logical component identities |
| `MSTNF/l1/`, `MSTNF/methodology/` | the generic residue skeleton and residue-exhaustion schema (set level) |
| `MSTNF/core/` | the MST-NF core object (set form, `CoreObject`, `Sound/Complete/Exact`) and the **authorization bridge** relating the predicate form to the set form |
| `MSTNFDefsPred/` | the zero-import, Mathlib-free predicate form of the core object (a vendorable projection; its faithfulness is certified by the bridge) |
| `MSTNF/algorithms/` | the execution model and role ablation, the diagnostic-basis modules, the no-fifth-role modules, the canonical decomposition, quotient-before-execution (QBE), partition and residue-typology modules, `runNF`, the per-input dichotomy, the 3-form modules (`MSTNF3Form*`), the Gödel-wall model (`MSTNFResidueAbsorptionWellFoundedMWE`, `MSTNFT1BridgeClosureMWE`), the finite instance of paper v0.2 (`MSTNFFiniteInstanceMWE`), the composition modules (`MSTNFComposition*`: tagged-sum, product, sequential, observed and at-most-once composites of profiled models), the hop modules (`MSTNFHopMWE`, `MSTNFHopComposeMWE`, `MSTNFHopWitnessMWE`: a translation between models as a model, the composition of its correctness, clocks and the bootstrap instance, and one witness per hypothesis) and recursive composition (`MSTNFRecComposeMWE`), resource adequacy for clocked hops (`MSTNFResourceAdequateMWE`: H-progress, its sequential composition, the H-witness shape), and the relational-hop, forward/backward, runtime-refinement and observation-order modules (`MSTNFRelationalHopMWE`, `MSTNFForwardBackwardMWE`, `MSTNFRuntimeRefinementMWE`, `MSTNFObservationMWE`, `MSTNFObservationHopMWE`, `MSTNFObservationRuntimeMWE`), and the indexed-run, named-passage, indexed relational-hop, model-passage, step-shape and legacy modules (`MSTNFIndexedRunMWE`, `MSTNFNamedPassageMWE`, `MSTNFIndexedRelationalHopMWE`, `MSTNFModelRunPassageMWE`, `MSTNFIndexedStepShapeMWE`, `MSTNFIndexedLegacyMWE`) |
| `MSTNF/r2/` | revision 2 (namespace `MSTNFR2`): the active-class profile, laws P1–P9, the PreKey and Reason tiers, a finite six-input base with mutants, and the Cedar bridge |
| `MSTNF/algorithms/*Conformance*`, `MSTNFConcreteAbstractEquivMWE` | the Lean side of executed conformance: concrete finite fixtures and bridges between a computable Boolean mirror and the abstract definitions |

Why the conformance modules are here: `MSTNFConcreteAbstractEquivMWE` imports `MSTNFVSoundnessConformanceMWE` and `MSTNFKernelConformanceMWE`. They are included for that reason only. No other conformance module, no CRT/IET seam module, no application and no archived pre-NF module is included, because nothing in the modules above imports them.

Module names follow the directory layout (`MSTNF.algorithms.*`). Lean namespaces are the original ones. The questions a skeptic would ask, with the exact scope of each answer, are in [`docs/RATIONALE.md`](docs/RATIONALE.md).

## Intents

Generated from `evidence/CLAIMS.json`: every row is a claim that resolves to a theorem in this repository, with its statement hash and axioms checked by `scripts/ClaimsCheck.lean`.

| Theorem | Module | Axioms (`#print axioms`) |
|---|---|---|
| `completeness_theorem` — every decision function `C : E → Option X` has a faithful (q, a, σ) decomposition (by construction) | `MSTNF/algorithms/MSTNFCompletenessRepresentationMWE.lean` | none |
| `canonical_decomposition_faithful` — `C e = σ (q e)` for the canonical decomposition (by `rfl`) | `MSTNF/algorithms/MSTNFCompletenessRepresentationMWE.lean` | none |
| `admitted_rejected_partition` — admitted xor rejected: `a (q e) = !ρ e` | `MSTNF/algorithms/MSTNFCompletenessRepresentationMWE.lean` | propext |
| `residue_totality` — `C e = none` implies the refusal indicator ρ holds at `e` | `MSTNF/algorithms/MSTNFCompletenessRepresentationMWE.lean` | propext |
| `roleRepresentation_iff_noDiagnostic` — a candidate role factors through the profile iff it has no explicit diagnostic witness | `MSTNF/algorithms/MSTNFExecutionNoFifthRoleMWE.lean` | Classical.choice, Quot.sound, propext |
| `noIndependentFifth_iff_noExplicitDiagnosticWitness` — no independent fifth role iff no explicit diagnostic witness | `MSTNF/algorithms/MSTNFExecutionNoFifthRoleMWE.lean` | Classical.choice, Quot.sound, propext |
| `noIndependentFifth_iff_allRolesRepresented` — no independent fifth role iff every role is represented | `MSTNF/algorithms/MSTNFExecutionNoFifthRoleMWE.lean` | Classical.choice, Quot.sound, propext |
| `noIndependentFifth_for_coreProfile` — closed instance: the core execution roles are represented (holds by definition) | `MSTNF/algorithms/MSTNFExecutionNoFifthRoleMWE.lean` | none |
| `profileWithFifth_iff_profile` — adding a dependent fifth role does not change the profile | `MSTNF/algorithms/MSTNoFifthRoleIntegrationMWE.lean` | none |
| `no_independent_deletion_countermodel_for_dependent_fifth` — a dependent fifth role has no deletion countermodel | `MSTNF/algorithms/MSTNoFifthRoleIntegrationMWE.lean` | none |
| `extended_basis_complete` — the basis extended by a dependent fifth role is complete | `MSTNF/algorithms/MSTNoFifthRoleIntegrationMWE.lean` | none |
| `execModel_with_all_roles_has_mstnf_profile` — the four role properties give the MST-NF execution profile | `MSTNF/algorithms/MSTNecessityExecModelMWE.lean` | none |
| `deleting_each_role_breaks_semantics` — for each role, a model satisfying the other three and failing it | `MSTNF/algorithms/MSTNecessityRoleAblationMWE.lean` | propext |
| `standard_basis_is_minimal_independent_diagnostic_basis` — a basis diagnosing all four roles independently has at least four role positions | `MSTNF/algorithms/MSTMinimalityRoleBasisMWE.lean` | none |
| `fused_roles_lose_independent_diagnostics` — two merged roles cannot both be independently diagnosed | `MSTNF/algorithms/MSTMinimalityRoleBasisMWE.lean` | none |
| `noninjective_simulation_requires_role_fusion` — a non-injective simulation fuses two roles | `MSTNF/algorithms/MSTMinimalityRoleBasisMWE.lean` | Classical.choice, Quot.sound, propext |
| `kernel_exact_unique_up_to_map` — kernel-exact quotients identify the same inputs | `MSTNF/algorithms/MSTNFCanonicalDecompositionMWE.lean` | propext |
| `kernel_exact_iso` — two kernel-exact surjective quotients are isomorphic | `MSTNF/algorithms/MSTNFCanonicalDecompositionMWE.lean` | Classical.choice |
| `canonical_is_coarsest` — a valid decomposition never merges inputs the function separates | `MSTNF/algorithms/MSTNFCanonicalDecompositionMWE.lean` | none |
| `agree_iff_same_canonical` — functions agree on every input iff their canonical forms are equal | `MSTNF/algorithms/MSTNFCanonicalDecompositionMWE.lean` | Quot.sound |
| `sameClass_sameOutcome` — given `quotientFactorization`, same class implies same outcome | `MSTNF/algorithms/MSTNecessityExecModelMWE.lean` | none |
| `exact_iff_empty_residues` — a core object is exact iff its soundness and completeness residues are empty | `MSTNF/core/MSTNFObjectMWE.lean` | Classical.choice, Quot.sound, propext |
| `exact_agrees` — predicate-form exactness agrees with the set form | `MSTNF/core/MSTNFPredBridgeMWE.lean` | Quot.sound, propext |
| `minimal_complete_basis` — completeness half only; its minimality half is the proposition `True` | `MSTNF/algorithms/MSTNFCompletenessRepresentationMWE.lean` | none |
| `input_dichotomy` — under the profile, each input's class is admitted with a representative, or refused with a residue and no representative | `MSTNF/algorithms/MSTNFProfileDichotomyMWE.lean` | none |
| `representative_only_if_admitted` — under the profile, an input's class has a representative only if it is admitted | `MSTNF/algorithms/MSTNFProfileDichotomyMWE.lean` | none |
| `admissibilitySound_derived` — in the 3-form, `admissibilitySound` holds by typing | `MSTNF/algorithms/MSTNF3FormMWE.lean` | none |
| `residueTotality_derived` — in the 3-form, `residueTotality` holds by typing | `MSTNF/algorithms/MSTNF3FormMWE.lean` | none |
| `representativePrecision_derived` — in the 3-form, `representativePrecision` holds by typing | `MSTNF/algorithms/MSTNF3FormMWE.lean` | none |
| `toExecModel_fromExecModel` — `toExecModel ∘ fromExecModel = id` on profile models (all classes active, λ-partitioned) | `MSTNF/algorithms/MSTNF3Form4FormEquivMWE.lean` | Quot.sound |
| `hasMSTNFProfile_iff_3form_section` — under all classes active and lambdaPartition, a 4-form has the profile iff it is the projection of a 3-form with its profile | `MSTNF/algorithms/MSTNF3Form4FormEquivMWE.lean` | Quot.sound |
| `fromExecModel_toExecModel_admissible` — operational round trip on `admissible` | `MSTNF/algorithms/MSTNF3Form4FormEquivMWE.lean` | none |
| `fromExecModel_toExecModel_sigma` — operational round trip on `sigma` | `MSTNF/algorithms/MSTNF3Form4FormEquivMWE.lean` | none |
| `fromExecModel_toExecModel_rho` — operational round trip on `rho` | `MSTNF/algorithms/MSTNF3Form4FormEquivMWE.lean` | none |
| `tag_is_omega_forced` — a Boolean classifier with the same true-fibre as `admissible` equals `admissible` | `MSTNF/algorithms/MSTNF3FormOmegaForcedProbeMWE.lean` | Quot.sound, propext |
| `two_Lambdas_same_tag_distinct_witnesses` — two 3-forms with the same `admissible` and different `sigma true` | `MSTNF/algorithms/MSTNF3FormOmegaForcedProbeMWE.lean` | Quot.sound |
| `godelStep_no_terminal` — no `GodelFramework` is terminal (`¬ InBasis godelStep F`) | `MSTNF/algorithms/MSTNFResidueAbsorptionWellFoundedMWE.lean` | Quot.sound, propext |
| `godelStep_flip_not_wellFounded` — the successor relation is not well-founded | `MSTNF/algorithms/MSTNFResidueAbsorptionWellFoundedMWE.lean` | Quot.sound, propext |
| `T1_parametric_in_framework` — no `GodelFramework` reaches a terminal basis | `MSTNF/algorithms/MSTNFT1BridgeClosureMWE.lean` | Quot.sound, propext |
| `T1_closure` — conjunction of the Gödel-wall facts for the model | `MSTNF/algorithms/MSTNFT1BridgeClosureMWE.lean` | Quot.sound, propext |
| `antiFiatChain_each_detects_prior_fiat` — the next level's fiat is not in the previous level's detected list (decide on concrete data) | `MSTNF/algorithms/MSTNFT1BridgeClosureMWE.lean` | Quot.sound, propext |
| `weakStep_wellFounded` — the weak-framework step relation is well-founded (it is constantly false) | `MSTNF/algorithms/MSTNFResidueAbsorptionWellFoundedMWE.lean` | none |
| `weak_horn_redescriptive_but_nonuniversal` — for the constantly-False step relation: all residues represented and the flipped step is well-founded (non-universality is a comment, not a theorem) | `MSTNF/algorithms/MSTNFResidueAbsorptionWellFoundedMWE.lean` | none |
| `mstnf_backend_le_classic` — QBE counting bound: attempts after quotienting ≤ attempts without | `MSTNF/algorithms/MSTNFQuotientBeforeExecutionNFMWE.lean` | propext |
| `v_concrete_eq_abstract_on_all_fixtures` — V bridge: concrete mirror equals abstract definition on all fixtures | `MSTNF/algorithms/MSTNFConcreteAbstractEquivMWE.lean` | none |
| `core_concrete_eq_abstract_on_all_fixtures` — core bridge on all fixtures | `MSTNF/algorithms/MSTNFConcreteAbstractEquivMWE.lean` | none |
| `residue_concrete_eq_abstract_on_all_fixtures` — residue bridge on all fixtures | `MSTNF/algorithms/MSTNFConcreteAbstractEquivMWE.lean` | none |
| `parts_profile` — the four obligation fields of a `Parts` model give the MST-NF profile | `MSTNF/algorithms/MSTNFCompositionBasicMWE.lean` | none |
| `sum_profile`, `sum_active_iff` — the tagged dependent sum of profiled models has the MST-NF profile; a sum class is active iff its component class is | `MSTNF/algorithms/MSTNFCompositionSumMWE.lean` | propext |
| `prod_profile`, `prod_active_iff` — the product of two profiled models has the MST-NF profile; a product class is active iff both component classes are | `MSTNF/algorithms/MSTNFCompositionProdMWE.lean` | propext |
| `seq_profile`, `seqObserve_profile`, `observe_no_respects` — sequential and observed composites of profiled models have the MST-NF profile; the observed form needs a class-respecting feed, and the fixture has none | `MSTNF/algorithms/MSTNFCompositionSeqMWE.lean` | propext |
| `sum_atMost_iff`, `prod_atMost`, `seq_atMost_of_stage1`, `prod_atMost_while_left_fails` — at-most-once admission through sums (iff), products and stage-1 sequences, with fixtures where a component fails it and the composite does not | `MSTNF/algorithms/MSTNFCompositionAtMostOneMWE.lean` | propext |
| `hopModel_profile`, `hopCorrect_iff_exact` — a translation between two profiled models, packaged as a model (`hopModel`), has the MST-NF profile; it is correct iff every active admissible source class is admitted by it | `MSTNF/algorithms/MSTNFHopMWE.lean` | propext |
| `hop_seq_correct`, `hopSeq_correct_iff` — hop correctness composes sequentially; the hop-of-a-hop form equals the direct form plus the first hop | `MSTNF/algorithms/MSTNFHopComposeMWE.lean` | Quot.sound, propext |
| `hop_sum_correct_iff`, `hop_prod_correct` — a hop on a sum is correct iff every component hop is; a hop on a product is correct when both component hops are | `MSTNF/algorithms/MSTNFHopComposeMWE.lean` | Quot.sound, propext |
| `clock_hop_seq_correct`, `clock_const_iff`, `bootstrap_instance` — clocked hop correctness, with a named resource residue, composes sequentially and is `hopCorrect` on clock-free layers; from per-hop clocked correctness and fixpoint evidence, the chain image of a source behaves as the source up to the resource residue | `MSTNF/algorithms/MSTNFHopComposeMWE.lean` | Quot.sound, propext |
| `direct_needs_hAB`, `clock_needs_heqB`, `boot_needs_hfix`, `clock_lim_minimal` — for each hypothesis of each hop law, a model where the others hold and the conclusion fails (18 witnesses); the composite resource predicate cannot be weakened | `MSTNF/algorithms/MSTNFHopWitnessMWE.lean` | Quot.sound, propext |
| `recModel_profile`, `recModel_rho_path`, `fold_fusion` — local per-node laws give the MST-NF profile of the recursive model; its residue names a failing node by its path; fold uniqueness and fusion | `MSTNF/algorithms/MSTNFRecComposeMWE.lean` | Quot.sound, propext |
| `hopCorrect_of_localSquares`, `hopCorrect_of_fusion`, `clockHopCorrect_of_stepRel` — per-node commuting squares give hop correctness; the same in fold-fusion form; a step-indexed form for clocked hops | `MSTNF/algorithms/MSTNFRecComposeMWE.lean` | Quot.sound, propext |
| `sq_needed`, `qkids_needed`, `step_loc_needed` — for each hypothesis of the recursion laws, a model where the others hold, the dropped one fails at one constructor, and the conclusion fails | `MSTNF/algorithms/MSTNFRecComposeMWE.lean` | Quot.sound, propext |
| `resourceAdequateExact_stronger`, `resourceAdequate_seq`, `resourceAdequateExact_seq` — H-progress (`resourceAdequate`) for clocked hops: the exact decoder form is stronger; both forms compose sequentially through the feasible-domain image condition `∀ x, D1 x → D2 (h1 x)` | `MSTNF/algorithms/MSTNFResourceAdequateMWE.lean` | none |
| `resourceAdequate_of_empty`, `all_resource_not_adequate`, `AdequateWitness.clock_correct_but_not_adequate`, `AdequateWitness.vacuous_adequate_example`, `AdequateWitness.image_needed` — the H-witness shape (`nondegenerate`): H-progress is vacuous on an empty feasible domain, refuted by an all-resource target on any nondegenerate domain, independent of clocked-hop correctness, and the image condition is necessary | `MSTNF/algorithms/MSTNFResourceAdequateMWE.lean` | Quot.sound, propext (one); none (the rest) |
| `relHopAt_seq`, `relHopOn_seq`, `relHopOn_comp`, `relHopCorrect_total_bool_iff`, `hop_seq_correct_relational` — a relational hop witnesses the actual representative, the translated raw, admission and an outcome relation; it composes, coincides with the Boolean check, and recovers `hop_seq_correct` | `MSTNF/algorithms/MSTNFRelationalHopMWE.lean` | Quot.sound, propext |
| `forward_determinate_backward`, `execModel_forward_backward`, `relHopCorrect_backward_actual`, `target_determinism_needed`, `source_nonempty_needed` — forward correctness on every source outcome plus target determinism yields the backward direction at the actual raw; each hypothesis is necessary | `MSTNF/algorithms/MSTNFForwardBackwardMWE.lean` | propext |
| `runtime_refusal_preserved`, `allowed_limit_not_value`, `runtime_limit_chain`, `success_only_forward_insufficient` — runtime outcomes keep values, named refusals and limits distinct; a permitted limit is not a value and success-only coverage does not suffice | `MSTNF/algorithms/MSTNFRuntimeRefinementMWE.lean` | propext |
| `quotient_order`, `coarser_iff_quotient_factor`, `join_lub`, `meet_glb`, `value_coarsenings`, `heap_steps_incomparable`, `exposing_heap_needs_counts` — outcome views ordered coarse-to-fine quotient to a lattice of information classes (join is relation intersection, meet the generated equivalence); run readings order as expected and heap and step counts are incomparable | `MSTNF/algorithms/MSTNFObservationMWE.lean` | Quot.sound, propext |
| `relHopOn_coarsen`, `infoCompatible_comp`, `relHopOn_observation_seq`, `postcompose_coarser` — relational hop correctness transports to every coarser information class; compatibility composes and survives outer coarsening | `MSTNF/algorithms/MSTNFObservationHopMWE.lean` | propext |
| `liftRuntime_agreement`, `liftRuntime_mono`, `runtime_value_coarsenings` — every observer lifts to full runtime outcomes, distinguishing all three tags and their payloads, and preserves the observation order | `MSTNF/algorithms/MSTNFObservationRuntimeMWE.lean` | propext |
| `RunRefines.seq`, `RunRefines.bound_mono`, `RunRefines.source_transport`, `RunRefines.target_transport`, `RunRefines.safe`, `RunRefines.ofOption_ofExcept_iff` — declared budget orders and monotone fuel bounds; run refinement composes sequentially, transports along declared view changes, and is exactly the adequacy-plus-safety pair for native Option/Except interpreters | `MSTNF/algorithms/MSTNFIndexedRunMWE.lean` | none |
| `namedSeq_ok_iff`, `namedSeq_error_left_iff`, `namedSeq_forgetError`, `selectRaw_ok`, `selectRaw_targetRejected`, `selectRaw_representativeMissing`, `selectRaw_forget_rep`, `selectRaw_exists` — error-named arrows compose keeping stage tags in a sum, and an admitted raw is selected canonically through the model's own sigma with named refusals for rejection and missing representatives | `MSTNF/algorithms/MSTNFNamedPassageMWE.lean` | Quot.sound, propext |
| `indexedRelHopAt_seq`, `indexedRelHopOn_seq`, `indexedRelHopOn_comp`, `DeclaredPassage.comp_laws`, `refusalTransport_seq` — an indexed relational hop witnesses its own monotone fuel bound and composes through namedSeq; a declared passage pairs a carrier map with its laws; refusal transport composes by name-map composition | `MSTNF/algorithms/MSTNFIndexedRelationalHopMWE.lean` | propext |
| `family_raw_class_value`, `family_raw_class_refusal`, `rawPassage_select`, `raw_rep_arrow_ok_iff` — raw and class views of a model family agree by the quotient law; canonical selection lifts a raw run passage to a representative passage; the downstream arrow consumes the actual representative | `MSTNF/algorithms/MSTNFModelRunPassageMWE.lean` | Quot.sound, propext |
| `stepShape_iff_runRefines` — the two-coordinate fuel-and-step adequacy-and-named-safety shape is exactly a RunRefines over independent Nat budgets, with a singleton-value payload relation | `MSTNF/algorithms/MSTNFIndexedStepShapeMWE.lean` | none |
| `indexedRelHopAt_constant_iff`, `relHopAt_indexed_iff`, `relHopCorrect_indexed_raw`, `relHopOn_seq_indexed` — on constant runs the indexed pointwise assertion is exactly the original one, and the original sequential composition law is re-proved from indexed composition alone | `MSTNF/algorithms/MSTNFIndexedLegacyMWE.lean` | Quot.sound, propext |

Source: `evidence/intent_axioms.txt` (`lake env lean scripts/PrintAxioms.lean`) and `evidence/claims_check.txt`.

## Trust boundary

* **Toolchain:** `leanprover/lean4:v4.14.0` and Mathlib `v4.14.0` (rev `4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84`, pinned in `lake-manifest.json`). `MSTNFDefsPred` imports nothing.
* **Axiom profile** (`scripts/AxiomAudit.lean`, `evidence/axiom_audit.txt`) covers 3068 theorems in 127 modules. It finds zero user axioms, `sorry` theorems or `native_decide` theorems. 1678 theorems use no axiom, 668 use `propext`, 632 use `propext` and `Quot.sound`, 43 use `Quot.sound`, and **47 use `Classical.choice`** (44 with `propext` and `Quot.sound`, 2 alone, 1 with `Quot.sound`).
* **`native_decide`:** none in this repository. The development source of `MSTNFConcreteAbstractEquivMWE` originally used `native_decide` for three bridge theorems; the development repository now uses `decide`, so the kernel checks them, statements unchanged (`evidence/native_decide.txt`).
* **Kernel re-checks** (`evidence/`):
  * `lean4checker` (tag `v4.14.0`, commit `bee437b`) replays every constant of each of the 27 modules of release 1.0 into a fresh environment with the Lean kernel: **27/27 pass** (`evidence/kernel_replay_per_module.txt`). The modules added since then (`MSTNF/r2/`, `MSTNFFiniteInstanceMWE`, the composition, hop, recursion, resource-adequacy, relational-hop, forward/backward, runtime-refinement, observation and indexed-run modules) are checked by the Lean kernel when built (`lake build`, or the per-module compilation recorded in `evidence/build.txt`) and are not in these replays or in the Nanoda export. `--fresh` replays (all imported constants, Mathlib included, into an empty environment) of `MSTNFConcreteAbstractEquivMWE`, `MSTNFT1BridgeClosureMWE`, `MSTNF3Form4FormEquivMWE` exit 0. The `--fresh` replay of `MSTNF3FormOmegaForcedProbeMWE` (which imports all of `Mathlib.Tactic`) aborts with a kernel deterministic timeout, a resource limit and not a type error; the per-module replay and the Nanoda check of that module pass. This uses the *same* kernel; it detects environment tampering and non-replayable declarations, it is not a second kernel.
  * **Nanoda** (`nanoda_lib` `v0.3.2`, commit `66cca78`), an independent Rust implementation of the kernel, checks an export of the 1077 theorem and definition constants of the 27 modules and all their dependencies: **`Checked 3908 declarations with no errors`**, with only `propext`, `Classical.choice`, `Quot.sound` permitted (`evidence/nanoda/`). The exporter is `lean4export` (format 2.0.0) with a small patch (qualifying `HashMap`) to compile on Lean 4.14.0.
  * Negative control: the earlier version of `MSTNFConcreteAbstractEquivMWE` (with `native_decide`) is rejected by both tools (`lean4checker`: `unknown declaration …_nativeDecide_1`; Nanoda: `unpermitted axiom "Lean.ofReduceBool"`).
* **Layer audit** (`scripts/LayersAudit.lean`, `evidence/rcc/instance_axiom_audit.txt`) covers 1713 theorems in 67 modules. The same receipt records the separate audit of 221 theorems in the generic instance and replay modules. Both audits allow only `propext` and `Quot.sound`.
* **Claims gate** (`evidence/CLAIMS.json`, `evidence/rcc/claims_*`): the registry lists the property sentences of the README and `docs/RATIONALE.md` (English and Chinese) with the theorem each cites, and the checker confirms that every cited theorem exists here with the recorded statement hash and allowed axioms. It does not check that a sentence says no more than its theorem; that review is in `evidence/audit/`. The RCC executable returns **Closed** on the claims graph. An independent review of each claim against its theorem is recorded in `evidence/audit/`. The RCC run and that review cover the claims of release 1.0 (C01–C25); later claims (C26–C49) are checked by `scripts/ClaimsCheck.lean` (`evidence/claims_check.txt`).
* **RCC closure verdicts on the intents** (`evidence/rcc/`): the intents were also run through the RCC executable over the obligation graph *intent theorem → hypotheses → producers*. Non-vacuity reading (a producer showing the hypothesis is satisfiable): **11/11 Closed**. Strict reading (a producer must be generic): **7 Closed, 4 Await**.

## What this does NOT claim

* **Not a claim that Lean 4.14.0, Mathlib, or the kernel are correct.** Nanoda re-checks the kernel's judgments with a second implementation; both implement the same type theory, and neither checks that a statement says what its prose says. The claims gate checks that each property sentence names theorems whose statements are pinned; it does not replace reading them.
* **The export is of the 1077 constants of this repository and their dependencies**, produced by an exporter patched to run on Lean 4.14.0; a defect in exporter or checker is outside what is verified here.
* **Sufficiency is bounded.** The no-fifth-role statement holds inside the admissible role language of its module. Its closed instance (`noIndependentFifth_for_coreProfile`) holds by definition, and `MSTNoFifthRoleIntegrationMWE` covers only candidates the profile already entails. Neither proves that no future theory could add an independent dimension.
* **Minimality is relative.** It is minimality of independent diagnostic capacity, not of an arbitrary encoding. The theorem's signature carries a `complete B` hypothesis that its proof does not use.
* **The profile is not a safety guarantee.** `hasMSTNFProfile` does not imply at most one admitted raw input per class (`AtMostOneAdmit`, a separate condition), and it does not tie a system's outputs to representatives or residues.
* **Conditional and model-specific statements.** `sameClass_sameOutcome` needs `quotientFactorization`; the exactness theorem is about `CoreObject`, the completeness statements about decision functions `C : E → Option X`, and the profile statements about `ExecModel`. This repository gives no single map between these three models.
* **The Gödel-wall result is about an abstract model.** Gödel's theorem enters as the field `godel2` of `GodelFramework` and is not re-proved; the form quantified over every self-application operator is not claimed; the weak-framework case is a constantly-false step relation.
* **Fixtures are finite.** The conformance and concrete↔abstract theorems check only finite fixtures. They do not say a runtime implementation is correct. The Python and OCaml adapters named in some module comments are not part of this repository.
* **The RCC verdicts are consistency evidence, not independent proof.** The extractor and instance data were produced by the same party as the theory; reproducing them needs the RCC library, which this repository does not contain.
* **History and research positions are not theorems.** The origin story, the hallucination taxonomy, reclassification as convergence, the claim that the form lets any system be unfolded into four parts with one proof shape, and the statements about Residua are the project's, and none is checked here.
* **Composition laws are about models, not about any particular translator.** The hop, clock and recursion theorems hold for every `ExecModel` that satisfies their hypotheses. `bootstrap_instance` takes per-hop clocked correctness and the fixpoint evidence as hypotheses; it does not establish them for any concrete compiler.
* **Resource adequacy is realization only, and generic.** `resourceAdequate` asserts that some target clock avoids the resource stop; it does not require the target observation to equal (a decode of) the source's — that stronger, exact form (`resourceAdequateExact`) is stated and proved separately, and no concrete translation is shown to be adequate. Sequential composition needs the feasible-domain image condition; the composition law does not hold without it (`AdequateWitness.image_needed`).
* **The relational, forward/backward, runtime-refinement and observation laws are generic over `ExecModel`.** No concrete translator, observation map or instrumentation is shown to satisfy them; the forward/backward results are outcome-level statements, not a small-step backward-simulation construction; `runtimePoint`, `refusalPoint` and the `Run` readings are finite witnesses of the interface, not compiler integration tests.
* **The indexed-hop and passage laws are contracts, not a compiler instance.** No concrete program, fuel bound or budget family is shown to satisfy them; `stepBound`, `singletonRelation`, `selectRaw` and the family views are adapters over the declared interfaces, and `stepShape_iff_runRefines` is an exact quantifier adapter, not a proof about a specific compiler.
* **Applications are out of scope** (market-structure, Chanlun, DeFi, CRT/IET seam modules, auto-growth) as are earlier pre-NF formulations.
* **`closure_claim = 0` for the theory as a whole.** The RCC verdict covers the listed layer clauses. Each project proves conformance for its own instance.

## Reproduce

```sh
# install elan: https://github.com/leanprover/elan
lake exe cache get                # Mathlib oleans (optional; otherwise Mathlib builds from source)
lake build                        # builds MSTNFDefsPred and MSTNF; expect exit 0
lake env lean scripts/PrintAxioms.lean   # axioms of the intents
lake env lean scripts/AxiomAudit.lean    # all theorems: user axioms, sorry, native_decide, Classical.choice
lake env lean scripts/LayersAudit.lean   # the layer theorems use at most propext and Quot.sound
CLAIMS=evidence/CLAIMS.json lake env lean scripts/ClaimsCheck.lean   # every claim resolves; expect failures = 0
# kernel replay (same kernel, detects environment tampering):
git clone --branch v4.14.0 https://github.com/leanprover/lean4checker && (cd lean4checker && lake build)
for m in $(cat scripts/modules.txt); do lake env lean4checker/.lake/build/bin/lean4checker "$m"; done
# independent kernel (Nanoda): see evidence/nanoda/README.md
sha256sum -c MANIFEST.sha256      # content-addressed manifest
```

(On some macOS versions the compiled `lake exe cache get` / `lean4checker` binaries abort in `dyld`; run them interpreted, e.g. `lake env lean --run lean4checker/Main.lean <module>`.)

Replay the three layers' RCC checks using the commands in [Evidence](evidence/README.md#replay-the-layer-obligations).

## Changelog

Every publication is listed in `CHANGELOG.md` (Chinese `CHANGELOG.zh-CN.md`). The 2026-12-16 publication adds the composition and incremental graph laws; the 2026-12-11 publication added the generic instance theory. The [RCC replay](evidence/rcc/instance_intent_closure.txt) covers 5 layer-1, 13 layer-2 and 7 layer-3 clauses.

## Provenance

Sources are the development repository at the commits recorded in `provenance/SOURCE.md`, with the blob of every source file. Published files equal their sources byte for byte except for rewritten `import` lines (`import X` becomes `import MSTNF.X`). Nothing is edited at publication time: comment scrubs and the `native_decide` to `decide` change were made in the development repository before publication. The composition, hop and recursion modules (`MSTNFComposition*`, `MSTNFHop*`, `MSTNFRecComposeMWE`) are the exception: their statements and proofs are unchanged from the development source (`evidence/SOURCE_PIN.md`), while module names, imports and doc comments were adapted here, and the witnesses of `MSTNFHopWitnessMWE` were split out of the hop-composition source into their own module. `MSTNFResourceAdequateMWE` was written for this repository and has no development-source counterpart. The relational-hop, forward/backward, runtime-refinement and observation-order modules (`MSTNFRelationalHopMWE`, `MSTNFForwardBackwardMWE`, `MSTNFRuntimeRefinementMWE`, `MSTNFObservationMWE`, `MSTNFObservationHopMWE`, `MSTNFObservationRuntimeMWE`) and the indexed-run modules (`MSTNFIndexedRunMWE`, `MSTNFNamedPassageMWE`, `MSTNFIndexedRelationalHopMWE`, `MSTNFModelRunPassageMWE`, `MSTNFIndexedStepShapeMWE`, `MSTNFIndexedLegacyMWE`) are handled like the composition modules: statements and proofs unchanged from the development source (`evidence/SOURCE_PIN.md`); module names, imports and doc comments were adapted, and their inline check markers moved to `scripts/PrintAxioms.lean`. The step-shape adapter additionally renames its bound and adapter identifiers to neutral names (`evidence/SOURCE_PIN.md`).

## Manifest

`MANIFEST.sha256` lists `sha256  path` for every file in the repository except itself.

## License

The repository is licensed under Apache-2.0 (LICENSE), with third-party notices in NOTICES.md.
