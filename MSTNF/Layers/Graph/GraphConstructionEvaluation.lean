import MSTNF.Layers.Graph.GraphConstructionExecModel
import MSTNF.Layers.Graph.GraphProvenanceExecModel

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Weighted Round2.Layer2

variable {M : ExecModel} {n : Nat}

/-- The construction quotient determines the logical graph received by the
    evaluators, including ordered occurrences and their port bindings. -/
theorem GraphInput.logicalCarrier_sameAdmittedGraph [DecidableEq M.Class]
    (check : GraphEdgeKey M → Bool) {left right : GraphInput M n}
    (same : left.key = right.key) (admitted : left.key.admissible = true) :
    (left.logicalCarrier check admitted).SameAdmittedGraph
      (right.logicalCarrier check (same ▸ admitted)) := by
  have reports : left.rawReport check = right.rawReport check := by
    rw [left.rawReport_eq, right.rawReport_eq, same]
  exact ⟨fun i => congrArg (fun report => report.ports i) reports,
    congrArg GraphReport.admitted reports⟩

/-- Equal construction keys give equal checked weighted evaluations for the
    same algebra, logical weights, seeds and round, including typed refusal. -/
theorem GraphEvaluation.same_construction_key_same_result
    {A : Type} [DecidableEq A] [DecidableEq M.Class]
    (R : OrderedSemiring A) (check : GraphEdgeKey M → Bool) (weight : EdgeWeight M A)
    (seed : M.Class → A) (rounds : Nat) {left right : GraphInput M n}
    (same : left.key = right.key) (admitted : left.key.admissible = true) :
    (model R weight n).evalRaw ⟨left.logicalCarrier check admitted, seed, rounds⟩ =
      (model R weight n).evalRaw ⟨right.logicalCarrier check (same ▸ admitted), seed, rounds⟩ := by
  have graph := GraphInput.logicalCarrier_sameAdmittedGraph check same admitted
  apply same_key_same_result R weight
  exact GraphEvaluationInput.key_eq weight graph (fun i => congrArg seed (graph.nodeQ_eq i)) rfl

/-- The same construction quotient is sufficient for the canonical
    finite-provenance evaluator. -/
theorem GraphProvenanceEvaluation.same_construction_key_same_result
    {k : Nat} [DecidableEq M.Class]
    (check : GraphEdgeKey M → Bool) (weight : EdgeWeight M (ProvRows k))
    (seed : M.Class → ProvRows k) (rounds : Nat) {left right : GraphInput M n}
    (same : left.key = right.key) (admitted : left.key.admissible = true) :
    (model weight n).evalRaw ⟨left.logicalCarrier check admitted, seed, rounds⟩ =
      (model weight n).evalRaw ⟨right.logicalCarrier check (same ▸ admitted), seed, rounds⟩ := by
  let leftInput : GraphEvaluationInput M n (ProvRows k) :=
    ⟨left.logicalCarrier check admitted, seed, rounds⟩
  let rightInput : GraphEvaluationInput M n (ProvRows k) :=
    ⟨right.logicalCarrier check (same ▸ admitted), seed, rounds⟩
  have graph := GraphInput.logicalCarrier_sameAdmittedGraph check same admitted
  have keys : leftInput.key weight = rightInput.key weight :=
    GraphEvaluationInput.key_eq weight (left := leftInput) (right := rightInput)
      graph (fun i => congrArg seed (graph.nodeQ_eq i)) rfl
  apply same_key_same_result weight (left := leftInput) (right := rightInput)
  simp only [key, keys]

end NfCompose.GraphLayer
