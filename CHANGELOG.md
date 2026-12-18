# Changelog

Every publication of this repository, newest first. Dates are UTC; each entry names its commits on `main`. Claims refer to `evidence/CLAIMS.json`.

## 2026-12-16 · Composition and incremental graph laws

- Add general join-tree laws, schedule and authority laws, and a bridge to RCC instances.
- Add incremental evaluation parity, a bound on the recomputation cone, and dependency-first ordering of the recomputation trace.
- Add keyed-merge laws for replay partitioning, per-key conflicts, canonical insertion order, and the nine semantic observations under permutation of a Q-consistent journal.

`closure_claim = 0`. The nine-field result in this release is stated over the layer model. The production correspondence below determines which of its conclusions can be carried over to Trellis.

### Evidence

- The full build succeeded. The repository audit covered 127 modules and 3,068 theorems: no user axiom, no `sorry`, no `native_decide`, and 47 theorems use `Classical.choice` as before. All 492 claims check entries passed. [Build](evidence/build.txt) · [Repository audit](evidence/axiom_audit.txt) · [Claims](evidence/claims_check.txt)
- The layer audit covered 67 modules and 1,713 theorems and allows only `propext` and `Quot.sound`. The RCC replay passed the 5 Layer 1, 13 Layer 2 and 7 Layer 3 clauses and the instance conformance controls against RCC `463031b4e885`. [Receipts](evidence/rcc/instance_axiom_audit.txt)
- The kernel replay and Nanoda export of 12-11 cover the 27 modules of release 1.0 and are not re-run for the new modules; `lake build` checks them with the Lean kernel.

### Remaining census rows

- `production_merge_semantic_state_eq_of_inputPerm_qConsistent` — Trellis has a native equality theorem. The correspondence from the actual member and order reducers, invalidation reads, and admitted clock to the layer model still needs to cover every field.
- `(cluster: 84 shortlisted)` — The declaration comparison identifies reusable library and layer laws and 31 producer equations. The grouped census row still awaits acceptance of that classification.
- `(cluster: 118 shortlisted)` — The comparison identifies 15 production refinements. The replay partition covers one boundary. The remaining refinements need evidence for the production reads and continuations.

## 2026-12-15 · Licence notices

### Changed

- The repository stays Apache-2.0 (LICENSE). Third-party notices are in NOTICES.md. NOTICE adds Copyright Cedar Contributors under the cedar-spec Apache-2.0 notice, and attributes evidence/nanoda/lean4export_414.patch to leanprover/lean4export under Apache-2.0. evidence/rcc/GraphGeneric.lean.txt, evidence/rcc/Inst.lean.txt, and evidence/rcc/InstJson.lean.txt are marked as Residua Labs' own work under Apache-2.0. No theorem or proof changed.

## 2026-12-11 · Layer 3 instance theory

### Added

- A generic contract for interpreting project inputs as a finite graph and a fixed-point request, with a check that compares a producer's observation with the reference on the same input.
- Laws for source binding, instantiation and cross-instance composition. The subscription laws use actual read traces. The outcome laws preserve named refusals and distinguish successful recovery.

### Changed

- The public `MSTNF.Layers` import now exposes the instance interfaces alongside the graph and fixed-point theory. Projects supply their own interpretation, binding and producer conformance. [Layered theory overview](docs/LAYERS.md)

### Evidence

- The RCC replay passed the 5 Layer 1, 13 Layer 2 and 7 Layer 3 clauses, together with the instance conformance controls. It uses the independent RCC revision `463031b4e885`. [Replay receipt](evidence/rcc/instance_intent_closure.txt) · [Upstream pin](rcc-replay/RCC/UPSTREAM)
- The layer audit covered 57 modules and 1,327 theorems. The targeted instance and replay audit covered 221 theorems in five modules. Both allow only `propext` and `Quot.sound`. [Scoped audits](evidence/rcc/instance_axiom_audit.txt)
- The full build succeeded. The repository audit covered 117 modules and 2,780 theorems, and all 492 claims check entries passed. [Build](evidence/build.txt) · [Repository audit](evidence/axiom_audit.txt) · [Claims check](evidence/claims_check.txt)

## 2026-12-10 · Finite hypergraph and fixed-point theory

### Added

- Layer 1 defines finite logical graphs, witnessed rule admission, typed refusal and a quotient that preserves admitted rules for evaluation.
- Layer 2 defines ground-semiring iteration and least fixed points. It adds checked Boolean component evaluation and certificates, exact seed withdrawal, and convergence and view laws for the stated weighted domains.

### Changed

- `MSTNF.Layers` exposes the finite graph and fixed-point interfaces through one import. Their graph construction and evaluation models satisfy the shared execution profile. [Layered theory overview](docs/LAYERS.md)

### Evidence

- The initial layer audit covered 52 modules and 1,152 theorems, using at most `propext` and `Quot.sound`. The RCC replay covered 5 Layer 1 and 13 Layer 2 clauses. [Layer audit](evidence/layer_check.txt) · [Replay receipt](evidence/rcc/intent_closure.txt)

## 2026-11-26: indexed relational hops, named passages, the step-indexed shape
Commits `9ec3d06`, `3e3a312`. New modules in `MSTNF/algorithms/`: `MSTNFIndexedRunMWE`, `MSTNFNamedPassageMWE`, `MSTNFIndexedRelationalHopMWE`, `MSTNFModelRunPassageMWE`, `MSTNFIndexedStepShapeMWE`, `MSTNFIndexedLegacyMWE`.
- C56 Indexed runs with declared monotone fuel bounds: the RunRefines contract and its laws.
- C57 Named partial arrows keep stage-tagged refusals; canonical raw selection uses only the model's own sigma and admission.
- C58 Indexed relational hops carry a monotone bound per success and compose; declared carrier passages compose like compiler stages.
- C59 Carrier passages anchored to the model family: raw and class views agree by the quotient law.
- C60 The native fuel-and-step adequacy shape coincides with run refinement.
- C61 The unindexed relational-hop laws are recovered from indexed composition.
57 theorems; the original sequential composition law is re-proved from indexed composition alone. No new `Classical.choice`.

## 2026-11-26: relational hops, observation order, runtime outcomes
Commits `a0500ee`, `e40d3f1`. New modules in `MSTNF/algorithms/`: `MSTNFRelationalHopMWE`, `MSTNFForwardBackwardMWE`, `MSTNFRuntimeRefinementMWE`, `MSTNFObservationMWE`, `MSTNFObservationHopMWE`, `MSTNFObservationRuntimeMWE`.
- C50 Relational hops over ExecModel: correctness as an outcome relation, composition, the Boolean bridge.
- C51 Forward correctness over all outcomes gives the backward direction under target determinism.
- C52 Runtime outcomes keep values, refusal reasons and resource limits distinct.
- C53 Observation order: projections quotient to a lattice of information classes.
- C54 Hop correctness transports to coarser observation classes.
- C55 Observers lift to full runtime outcomes.
58 theorems; the equality composition law `hop_seq_correct` is derived as a special case of the relational one. No new `Classical.choice`.

## 2026-11-24: resource adequacy
Commits `76d15f0`, `2d7a7de`. `MSTNFResourceAdequateMWE`.
- C49 Resource adequacy (H-progress) for clocked hops: the exact form is stronger, both forms compose sequentially through the feasible-domain image condition, and the witnesses give the H-witness shape.

## 2026-11-24: composition, hops and recursion
Commits `e2f0640`, `65e0cfd`, `996f353`, `921f434`. Sum, product, sequential and at-most-once composition over ExecModel (`MSTNFComposition*`); hop correctness, its composition and the recursive composition law (`MSTNFHop*`, `MSTNFRecComposeMWE`); the audit, claims check and axiom listing extended to these modules.

## 2026-11-22: R2
Commit `3aee6a2`. Active-class profile, laws P1 to P9, PreKey and Reason tiers, finite instance, Cedar bridge (`MSTNF/r2/`).

## 2026-10-30: choice census
Commits `11afc15`, `780f25b`, `559f693`, `9cf3fda`. P1-B factorization restated over the kernel quotient; incidental `Classical.choice` removed from 6 declarations (19 choice theorems remain, listed in the axiom census).

## 2026-10-24: 1.0
Commits `a142e6a`, `1ee4043`. The four-role normal form for decision systems (Lean 4.14.0).
