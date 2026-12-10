import MSTNF.Layers.Graph.GraphEvaluationExecModel
import MSTNF.Layers.Graph.GraphLayerProvenance

namespace NfCompose.GraphLayer.GraphProvenanceEvaluation

open MSTNecessityExecModelMWE
open Round2.Weighted Round2.Layer2 Round2.Layer2.FixedPointExecModel

variable {M : ExecModel} {n k : Nat}

/-- The graph identity retains the witnessed edge keys. The finite
    provenance data in the evaluation request is identified by support. -/
def key (weight : EdgeWeight M (ProvRows k))
    (input : GraphEvaluationInput M n (ProvRows k)) :
    GraphEvaluationKey M n (ProvRows k) :=
  let q := input.key weight
  { q with request :=
      ⟨q.request.rules.map (fun (edge, rows) => (edge, canonicalRows rows)),
        canonicalRows ∘ q.request.seed, q.request.rounds⟩ }

def rawCheck (weight : EdgeWeight M (ProvRows k))
    (input : GraphEvaluationInput M n (ProvRows k)) :
    Option (Fin n → ProvRows k) :=
  canonicalProvenanceResult
    (input.graph.carrier.checkedProvenance
      (fun e => weight (input.graph.carrier.edgeQ e))
      (input.seed ∘ input.graph.carrier.nodeQ) input.rounds)

def classCheck (q : GraphEvaluationKey M n (ProvRows k)) : Option (Fin n → ProvRows k) :=
  canonicalProvenanceResult (checkedProvenanceRound q.request.rules q.request.seed q.request.rounds)

theorem rawCheck_factors (weight : EdgeWeight M (ProvRows k))
    (input : GraphEvaluationInput M n (ProvRows k)) :
    rawCheck weight input = classCheck (key weight input) := by
  let r := (input.key weight).request
  change canonicalProvenanceResult (checkedProvenanceRound r.rules r.seed r.rounds) =
    canonicalProvenanceResult (checkedProvenanceRound
      (r.rules.map (fun (edge, rows) => (edge, canonicalRows rows)))
      (canonicalRows ∘ r.seed) r.rounds)
  apply canonicalProvenanceResult_congr
  · unfold rowsWeights
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨edge, rows⟩ _
    simp [Function.comp_def]
  · funext i
    exact (canonicalRows_denotes (r.seed i)).symm

def model (weight : EdgeWeight M (ProvRows k)) (n : Nat) : ExecModel :=
  checkedModel (key (n := n) weight) (rawCheck weight) classCheck
    (fun q => .unstableAtFuel q.request.rounds)

theorem model_hasMSTNFProfile (weight : EdgeWeight M (ProvRows k)) :
    hasMSTNFProfile (model weight n) :=
  checkedModel_profile _ _ _ _ (rawCheck_factors weight)

theorem same_key_same_result (weight : EdgeWeight M (ProvRows k))
    {left right : GraphEvaluationInput M n (ProvRows k)}
    (h : key weight left = key weight right) :
    (model weight n).evalRaw left = (model weight n).evalRaw right :=
  sameClass_sameOutcome _ (model_hasMSTNFProfile weight).1 h

theorem representative_is_least (q : GraphEvaluationKey M n (ProvRows k))
    (answer : Fin n → ProvRows k) (accepted : classCheck q = some answer) :
    let r := q.request
    wStep (provenance k) (rowsWeights r.rules) (rowsDenote ∘ r.seed) (rowsDenote ∘ answer) =
      rowsDenote ∘ answer ∧
    ∀ t, VLe (provenance k) (wStep (provenance k) (rowsWeights r.rules)
      (rowsDenote ∘ r.seed) t) t → VLe (provenance k) (rowsDenote ∘ answer) t := by
  unfold classCheck at accepted
  cases result : checkedProvenanceRound q.request.rules q.request.seed q.request.rounds with
  | none => simp [canonicalProvenanceResult, result] at accepted
  | some raw =>
    have same : canonicalRows ∘ raw = answer := by
      simpa [canonicalProvenanceResult, result] using accepted
    have denoted : rowsDenote ∘ answer = rowsDenote ∘ raw := by
      rw [← same]
      funext i
      exact canonicalRows_denotes (raw i)
    change wStep (provenance k) (rowsWeights q.request.rules)
        (rowsDenote ∘ q.request.seed) (rowsDenote ∘ answer) = rowsDenote ∘ answer ∧ _
    rw [denoted]
    exact checkedProvenanceRound_least q.request.rules q.request.seed q.request.rounds raw result

theorem refusal_means_unstable_at_round (weight : EdgeWeight M (ProvRows k))
    (input : GraphEvaluationInput M n (ProvRows k)) :
    (model weight n).evalRaw input = .error (.unstableAtFuel input.rounds) ↔
      let r := (input.key weight).request
      let x := rowsDenote ∘ rowsNaive r.rules r.seed r.rounds
      wStep (provenance k) (rowsWeights r.rules) (rowsDenote ∘ r.seed) x ≠ x := by
  let r := (input.key weight).request
  have result : ((model weight n).evalRaw input = .error (.unstableAtFuel input.rounds)) ↔
      checkedProvenanceRound r.rules r.seed r.rounds = none := by
    change outcome (.unstableAtFuel input.rounds)
      (canonicalProvenanceResult (checkedProvenanceRound r.rules r.seed r.rounds)) =
      .error (.unstableAtFuel input.rounds) ↔ checkedProvenanceRound r.rules r.seed r.rounds = none
    cases checkedProvenanceRound r.rules r.seed r.rounds <;> simp [canonicalProvenanceResult, outcome]
  exact result.trans (checkedProvenanceRound_none_iff r.rules r.seed r.rounds)

end NfCompose.GraphLayer.GraphProvenanceEvaluation
