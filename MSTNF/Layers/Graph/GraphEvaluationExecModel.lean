import MSTNF.Layers.Graph.GraphWeightedQuotient
import MSTNF.Layers.Boolean.FixedPointExecModel

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Hypergraph Round2.Weighted
open Round2.Layer2.FixedPointExecModel (Request)

variable {M : ExecModel} {n : Nat} {A : Type}

structure GraphEvaluationInput (M : ExecModel) (n : Nat) (A : Type) where
  graph : LogicalCarrier M n
  seed : M.Class → A
  rounds : Nat

structure GraphEvaluationKey (M : ExecModel) (n : Nat) (A : Type) where
  ports : Fin n → M.Class
  admitted : List (GraphEdgeKey M)
  request : Request n A

def GraphEvaluationInput.key (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A) :
    GraphEvaluationKey M n A :=
  let G := input.graph
  ⟨G.carrier.nodeQ, G.carrier.edges.map G.carrier.edgeQ,
    ⟨G.quotientWeightedRules weight, input.seed ∘ G.carrier.nodeQ, input.rounds⟩⟩

theorem GraphEvaluationInput.key_eq (weight : EdgeWeight M A)
    {left right : GraphEvaluationInput M n A}
    (graph : left.graph.SameAdmittedGraph right.graph)
    (seed : ∀ i : Fin n, left.seed (left.graph.carrier.nodeQ i) =
      right.seed (right.graph.carrier.nodeQ i)) (rounds : left.rounds = right.rounds) :
    left.key weight = right.key weight := by
  dsimp only [GraphEvaluationInput.key]
  rw [graph.admittedKeys_eq, LogicalCarrier.quotientWeightedRules_congr graph weight, rounds]
  have nodes : left.graph.carrier.nodeQ = right.graph.carrier.nodeQ := funext graph.nodeQ_eq
  have bases : left.seed ∘ left.graph.carrier.nodeQ = right.seed ∘ right.graph.carrier.nodeQ :=
    funext seed
  rw [bases, nodes]

namespace GraphEvaluation

open Round2.Layer2.FixedPointExecModel

/-- The raw input still comes from the admitted witnessed carrier. Only a
    weight function on logical edge keys can enter the Layer 2 model. -/
def model [DecidableEq A] (R : OrderedSemiring A) (weight : EdgeWeight M A) (n : Nat) : ExecModel :=
  checkedModel (GraphEvaluationInput.key (n := n) weight)
    (fun input => input.graph.checkedQuotientWeighted R weight
      (input.seed ∘ input.graph.carrier.nodeQ) input.rounds)
    (fun key => evaluate R key.request)
    (fun key => .unstableAtFuel key.request.rounds)

theorem model_hasMSTNFProfile [DecidableEq A]
    (R : OrderedSemiring A) (weight : EdgeWeight M A) :
    hasMSTNFProfile (model R weight n) :=
  checkedModel_profile _ _ _ _ (fun _ => rfl)

theorem agrees_with_checked_evaluation [DecidableEq A]
    (R : OrderedSemiring A) (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A) :
    (model R weight n).evalRaw input = run R (input.key weight).request := rfl

theorem same_key_same_result [DecidableEq A]
    (R : OrderedSemiring A) (weight : EdgeWeight M A)
    {left right : GraphEvaluationInput M n A} (h : left.key weight = right.key weight) :
    (model R weight n).evalRaw left = (model R weight n).evalRaw right :=
  sameClass_sameOutcome _ (model_hasMSTNFProfile R weight).1 h

theorem representative_is_least [DecidableEq A]
    (R : OrderedSemiring A) (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A)
    (answer : Fin n → A) (accepted : (model R weight n).sigma (input.key weight) = some answer) :
    let r := (input.key weight).request
    wStep R r.rules r.seed answer = answer ∧
      ∀ t, VLe R (wStep R r.rules r.seed t) t → VLe R answer t :=
  representative_sound_least R (input.key weight).request answer accepted

theorem refusal_means_unstable_at_round [DecidableEq A]
    (R : OrderedSemiring A) (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A) :
    (model R weight n).evalRaw input = .error (.unstableAtFuel input.rounds) ↔
      let r := (input.key weight).request
      wStep R r.rules r.seed (wNaive R r.rules r.seed r.rounds) ≠
        wNaive R r.rules r.seed r.rounds :=
  run_refusal_iff R (input.key weight).request

section Controls

open WeightedQuotientControl

private def primaryInput (rounds : Nat) : GraphEvaluationInput witnessModel 2 Bool :=
  ⟨primaryGraph, fun _ => true, rounds⟩

private def duplicateInput (rounds : Nat) : GraphEvaluationInput witnessModel 2 Bool :=
  ⟨duplicateGraph, fun _ => true, rounds⟩

theorem representative_swap_preserves_evaluation (weight : EdgeWeight witnessModel Bool)
    (rounds : Nat) :
    (model boolean weight 2).evalRaw (primaryInput rounds) =
      (model boolean weight 2).evalRaw (duplicateInput rounds) := by
  apply same_key_same_result boolean weight
  exact GraphEvaluationInput.key_eq weight representative_same_graph (fun _ => rfl) rfl

theorem seed_not_reached_at_round_zero :
    (model boolean (fun _ : GraphEdgeKey witnessModel => true) 2).evalRaw (primaryInput 0) =
      .error (.unstableAtFuel 0) := rfl

theorem same_seed_accepted_at_round_one :
    (model boolean (fun _ : GraphEdgeKey witnessModel => true) 2).evalRaw (primaryInput 1) =
      .ok (fun _ => true) := rfl

end Controls

end GraphEvaluation
end NfCompose.GraphLayer
