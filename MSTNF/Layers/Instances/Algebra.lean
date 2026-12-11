import MSTNF.Layers.Graph.GraphProvenanceExecModel

namespace MSTNF.Instances

open MSTNecessityExecModelMWE NfCompose.GraphLayer
open Round2.Hypergraph Round2.Weighted Round2.Layer2
open Round2.Layer2.FixedPointExecModel (Request)

variable {M : ExecModel} {n : Nat} {V A : Type}

/-- Give semantic values to the exact ordered rules and seed of a graph request. -/
def denotedRequest (weight : EdgeWeight M V) (denote : V → A)
    (input : GraphEvaluationInput M n V) : Request n A :=
  let request := (input.key weight).request
  ⟨request.rules.map (fun rule => (rule.1, denote rule.2)),
    denote ∘ request.seed, request.rounds⟩

/-- A fixed point below every pre-fixed vector. -/
def IsLeast (R : OrderedSemiring A) (request : Request n A) (answer : Fin n → A) : Prop :=
  wStep R request.rules request.seed answer = answer ∧
    ∀ candidate, VLe R (wStep R request.rules request.seed candidate) candidate →
      VLe R answer candidate

/-- The iterate at the requested round is fixed by another step. -/
def StableAt (R : OrderedSemiring A) (request : Request n A) : Prop :=
  let answer := wNaive R request.rules request.seed request.rounds
  wStep R request.rules request.seed answer = answer

structure Algebra (M : ExecModel) (n : Nat) (V A : Type) where
  semiring : OrderedSemiring A
  denote : V → A
  weight : EdgeWeight M V
  check : GraphEvaluationInput M n V → Option (Fin n → V)
  check_sound : ∀ input answer, check input = some answer →
    StableAt semiring (denotedRequest weight denote input) ∧
      IsLeast semiring (denotedRequest weight denote input) (denote ∘ answer)
  check_refused : ∀ input, check input = none ↔
    ¬ StableAt semiring (denotedRequest weight denote input)

theorem denotedRequest_id (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A) :
    denotedRequest weight id input = (input.key weight).request := by
  have rule_id : (fun rule : Edge n × A => (rule.1, id rule.2)) = id := by
    funext rule
    cases rule
    rfl
  simp [denotedRequest, rule_id, Function.comp_def]

/-- Use the existing checked weighted evaluator with identity denotation. -/
def Algebra.weighted [DecidableEq A] (R : OrderedSemiring A) (weight : EdgeWeight M A) :
    Algebra M n A A where
  semiring := R
  denote := id
  weight := weight
  check := fun input => FixedPointExecModel.evaluate R (input.key weight).request
  check_sound := by
    intro input answer accepted
    let request := (input.key weight).request
    obtain ⟨atRound, fixed⟩ :=
      (checkedWeightedRound_some_iff R request.rules request.seed request.rounds answer).mp accepted
    rw [denotedRequest_id]
    refine ⟨?_, FixedPointExecModel.representative_sound_least R request answer accepted⟩
    rw [atRound] at fixed
    exact fixed
  check_refused := by
    intro input
    let request := (input.key weight).request
    simpa only [denotedRequest_id] using
      checkedWeightedRound_none_iff R request.rules request.seed request.rounds

private theorem canonicalRules_denote {k : Nat} (rules : List (Edge n × ProvRows k)) :
    rowsWeights (rules.map (fun (edge, rows) => (edge, canonicalRows rows))) =
      rules.map (fun rule => (rule.1, rowsDenote rule.2)) := by
  unfold rowsWeights
  rw [List.map_map]
  apply congrArg (fun f => rules.map f)
  funext rule
  rcases rule with ⟨edge, rows⟩
  exact congrArg (Prod.mk edge) (canonicalRows_denotes rows)

/-- The canonical provenance request has the same semantic rules, seed, and round. -/
theorem provenance_denotedRequest {k : Nat} (weight : EdgeWeight M (ProvRows k))
    (input : GraphEvaluationInput M n (ProvRows k)) :
    let request := (GraphProvenanceEvaluation.key weight input).request
    (⟨rowsWeights request.rules, rowsDenote ∘ request.seed, request.rounds⟩ : Request n (Prov k)) =
      denotedRequest weight rowsDenote input := by
  let request := (input.key weight).request
  change
    (⟨rowsWeights (request.rules.map (fun (edge, rows) => (edge, canonicalRows rows))),
      rowsDenote ∘ (canonicalRows ∘ request.seed), request.rounds⟩ : Request n (Prov k)) =
    ⟨request.rules.map (fun rule => (rule.1, rowsDenote rule.2)),
      rowsDenote ∘ request.seed, request.rounds⟩
  have seed_eq : rowsDenote ∘ (canonicalRows ∘ request.seed) = rowsDenote ∘ request.seed := by
    funext i
    exact canonicalRows_denotes (request.seed i)
  rw [canonicalRules_denote, seed_eq]

/-- Use the canonical finite-provenance evaluator and denote rows by their monomials. -/
def Algebra.provenance {k : Nat} (weight : EdgeWeight M (ProvRows k)) :
    Algebra M n (ProvRows k) (Prov k) where
  semiring := Round2.Weighted.provenance k
  denote := rowsDenote
  weight := weight
  check := GraphProvenanceEvaluation.rawCheck weight
  check_sound := by
    intro input answer accepted
    let key := GraphProvenanceEvaluation.key weight input
    have accepted' : GraphProvenanceEvaluation.classCheck key = some answer :=
      (GraphProvenanceEvaluation.rawCheck_factors weight input).symm.trans accepted
    rw [← provenance_denotedRequest weight input]
    refine ⟨?_, GraphProvenanceEvaluation.representative_is_least key answer accepted'⟩
    let r := key.request
    change canonicalProvenanceResult (checkedProvenanceRound r.rules r.seed r.rounds) =
      some answer at accepted'
    cases evaluated : checkedProvenanceRound r.rules r.seed r.rounds with
    | none => simp [canonicalProvenanceResult, evaluated] at accepted'
    | some raw =>
      obtain ⟨atRound, fixed⟩ :=
        (checkedProvenanceRound_some_iff r.rules r.seed r.rounds raw).mp evaluated
      rw [atRound, rowsNaive_refines] at fixed
      exact fixed
  check_refused := by
    intro input
    have raw_refusal : GraphProvenanceEvaluation.rawCheck weight input = none ↔
        (GraphProvenanceEvaluation.model weight n).evalRaw input =
          .error (.unstableAtFuel input.rounds) := by
      change GraphProvenanceEvaluation.rawCheck weight input = none ↔
        FixedPointExecModel.outcome (.unstableAtFuel input.rounds)
          (GraphProvenanceEvaluation.rawCheck weight input) = .error (.unstableAtFuel input.rounds)
      cases (GraphProvenanceEvaluation.rawCheck weight input) <;>
        simp [FixedPointExecModel.outcome]
    let request := (input.key weight).request
    have unstable := GraphProvenanceEvaluation.refusal_means_unstable_at_round weight input
    change (GraphProvenanceEvaluation.model weight n).evalRaw input =
        .error (.unstableAtFuel input.rounds) ↔
      wStep (Round2.Weighted.provenance k) (rowsWeights request.rules) (rowsDenote ∘ request.seed)
        (rowsDenote ∘ rowsNaive request.rules request.seed request.rounds) ≠
        rowsDenote ∘ rowsNaive request.rules request.seed request.rounds at unstable
    rw [rowsNaive_refines request.rules request.seed request.rounds] at unstable
    exact raw_refusal.trans unstable

end MSTNF.Instances
