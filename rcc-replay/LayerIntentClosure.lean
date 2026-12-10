import MSTNF.Layers
import MSTNF.Layers.Boolean.SCCScheduleExistence
import MSTNF.Layers.Graph.GraphConstructionEvaluation
import RCC.IntentSnapshotBinding

/-!
RCC closure of the declared, pure Layer 1 and Layer 2 theory. The semantic
statements below are Lean propositions. A receipt, theorem name, or other
evidence label cannot inhabit them.

The scope comprises graph construction and quotienting, finite evaluation and
its certificates. Project-instance bindings and resource measurements are
outside this theory. SCC schedule existence is independent of the particular
algorithm used to propose a schedule.
-/

namespace MSTNF.LayerIntentClosure

open MSTNecessityExecModelMWE
open NfCompose.GraphLayer
open Round2 Round2.Hypergraph Round2.Weighted Round2.Layer2
open MSTNF.Boolean.Materialize MSTNF.Boolean.WithdrawalHistory
open MSTNF.Boolean.NamedCone (Reach)
open MSTNF.Boolean.RankedSelection (Program Cells)
open Residua.RCC Residua.RCC.FacetSnapshot Residua.RCC.IntentSnapshotBinding

inductive Layer where
  | one
  | two
  deriving DecidableEq

inductive Clause where
  | identity | admission | edgeModel | graphModel | weightedPassage
  | weightedModel | provenanceModel | booleanBound | minPlusBound | maxPlusBound
  | provenanceBound | union | views | components | componentIdentity
  | withdrawal | certificates | span
  deriving DecidableEq

namespace Clause

def layer : Clause → Layer
  | .identity | .admission | .edgeModel | .graphModel | .weightedPassage => .one
  | .weightedModel | .provenanceModel | .booleanBound | .minPlusBound | .maxPlusBound
  | .provenanceBound | .union | .views | .components | .componentIdentity
  | .withdrawal | .certificates | .span => .two

def statement : Clause → Prop
  | .identity =>
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (g : Carrier M n),
        g.checkLogicalIdentity = true ↔ g.LogicalIdentity) ∧
      (∀ {M : ExecModel} {n : Nat} {A : Type} (g : LogicalCarrier M n)
        (value : Fin n → A) {i j : Fin n},
        g.carrier.nodeQ i = g.carrier.nodeQ j → value i = value j) ∧
      (∀ {M : ExecModel} {n : Nat} (g : LogicalCarrier M n)
        {e f : WitnessedRule M n}, e ∈ g.carrier.candidates → f ∈ g.carrier.candidates →
        g.carrier.edgeQ e = g.carrier.edgeQ f → g.carrier.admitted e = g.carrier.admitted f) ∧
      (∀ {M : ExecModel} {n : Nat} (g : Carrier M n) (edge : Edge n), edge ∈ g.hyperedges →
        ∃ e ∈ g.edges, edge.head = e.rule.target ∧
          edge.prem = [e.rule.source, e.rule.evidence, e.rule.checker] ++ e.rule.extra ∧
          g.premiseQs e = edge.prem.map g.nodeQ)
  | .admission =>
      (∀ {M : ExecModel} {n : Nat} (g : Carrier M n) (e : WitnessedRule M n),
        e ∈ g.edges → e ∈ g.candidates ∧ g.check e = true) ∧
      (∀ {M : ExecModel} {n : Nat} (g : Carrier M n),
        hasMSTNFProfile M → ∀ e : WitnessedRule M n,
        e ∈ g.edges ↔ e ∈ g.candidates ∧ g.admissionCauses e = []) ∧
      (∀ {M : ExecModel} {n : Nat} (g : Carrier M n) (e : WitnessedRule M n)
        (cause : AdmissionCause M),
        cause ∈ g.admissionCauses e ↔ g.refutesAdmission e cause)
  | .edgeModel =>
      (∀ {M : ExecModel}, hasMSTNFProfile M → ∀ check : GraphEdgeKey M → Bool,
        hasMSTNFProfile (graphEdgeExecModel M check)) ∧
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (g : LogicalCarrier M n)
        (e : WitnessedRule M n), e ∈ g.carrier.candidates →
        (graphEdgeExecModel M g.graphChecker).evalRaw (g.carrier.witnessedRaw e) =
          if g.carrier.admitted e then .ok (g.carrier.edgeQ e)
          else .error (g.carrier.admissionCauses e))
  | .graphModel =>
      (∀ (M : ExecModel) (n : Nat) [DecidableEq M.Class] (check : GraphEdgeKey M → Bool),
        hasMSTNFProfile (graphConstructionModel M n check)) ∧
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (key : GraphKey M n)
        (check : GraphEdgeKey M → Bool),
        (graphConstructionModel M n check).rho key = some GraphRefusal.duplicateLogicalNode ↔
          ¬ key.validPorts) ∧
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (raw : GraphInput M n)
        (check : GraphEdgeKey M → Bool),
        (raw.carrier check).LogicalIdentity ↔ raw.key.admissible = true) ∧
      (∀ {M : ExecModel} {n : Nat} (raw : GraphInput M n) (check : GraphEdgeKey M → Bool),
        raw.rawReport check = raw.key.report check) ∧
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (raw : GraphInput M n)
        (check : GraphEdgeKey M → Bool),
        (graphConstructionModel M n check).sigma raw.key =
          (if raw.key.admissible then some (raw.rawReport check) else none) ∧
        (graphConstructionModel M n check).evalRaw raw =
          (if raw.key.admissible then .ok (raw.rawReport check) else .error .duplicateLogicalNode)) ∧
      (∀ {M : ExecModel} {n : Nat} [DecidableEq M.Class] (check : GraphEdgeKey M → Bool)
        {left right : GraphInput M n} (same : left.key = right.key)
        (admitted : left.key.admissible = true),
        (left.logicalCarrier check admitted).SameAdmittedGraph
          (right.logicalCarrier check (same ▸ admitted)))
  | .weightedPassage =>
      ∀ {M : ExecModel} {n : Nat} {A : Type} {g h : LogicalCarrier M n},
        LogicalCarrier.SameAdmittedGraph g h → ∀ weight : EdgeWeight M A,
        g.quotientWeightedRules weight = h.quotientWeightedRules weight
  | .weightedModel =>
      (∀ {M : ExecModel} {n : Nat} {A : Type} [DecidableEq A]
        (R : OrderedSemiring A) (weight : EdgeWeight M A),
        hasMSTNFProfile (GraphEvaluation.model R weight n)) ∧
      (∀ {M : ExecModel} {n : Nat} {A : Type} [DecidableEq A]
        (R : OrderedSemiring A) (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A),
        (GraphEvaluation.model R weight n).evalRaw input =
          FixedPointExecModel.run R (input.key weight).request) ∧
      (∀ {n : Nat} {A : Type} [DecidableEq A] (R : OrderedSemiring A)
        (edges : List (Edge n × A)) (base : Fin n → A) (r s : Nat) (x y : Fin n → A),
        checkedWeightedRound R edges base r = some x →
        checkedWeightedRound R edges base s = some y → x = y) ∧
      (∀ {M : ExecModel} {n : Nat} {A : Type} [DecidableEq A] [DecidableEq M.Class]
        (R : OrderedSemiring A) (check : GraphEdgeKey M → Bool) (weight : EdgeWeight M A)
        (seed : M.Class → A) (rounds : Nat) {left right : GraphInput M n}
        (same : left.key = right.key) (admitted : left.key.admissible = true),
        (GraphEvaluation.model R weight n).evalRaw ⟨left.logicalCarrier check admitted, seed, rounds⟩ =
          (GraphEvaluation.model R weight n).evalRaw
            ⟨right.logicalCarrier check (same ▸ admitted), seed, rounds⟩) ∧
      (∀ {M : ExecModel} {n : Nat} {A : Type} [DecidableEq A]
        (R : OrderedSemiring A) (weight : EdgeWeight M A)
        (input : GraphEvaluationInput M n A) (answer : Fin n → A),
        (GraphEvaluation.model R weight n).sigma (input.key weight) = some answer →
        let r := (input.key weight).request
        wStep R r.rules r.seed answer = answer ∧
          ∀ t, VLe R (wStep R r.rules r.seed t) t → VLe R answer t) ∧
      (∀ {M : ExecModel} {n : Nat} {A : Type} [DecidableEq A]
        (R : OrderedSemiring A) (weight : EdgeWeight M A) (input : GraphEvaluationInput M n A),
        (GraphEvaluation.model R weight n).evalRaw input = .error (.unstableAtFuel input.rounds) ↔
          let r := (input.key weight).request
          wStep R r.rules r.seed (wNaive R r.rules r.seed r.rounds) ≠
            wNaive R r.rules r.seed r.rounds)
  | .provenanceModel =>
      (∀ {M : ExecModel} {n k : Nat} (weight : EdgeWeight M (ProvRows k)),
        hasMSTNFProfile (GraphProvenanceEvaluation.model weight n)) ∧
      (∀ {M : ExecModel} {n k : Nat} (weight : EdgeWeight M (ProvRows k))
        (input : GraphEvaluationInput M n (ProvRows k)),
        GraphProvenanceEvaluation.rawCheck weight input =
          GraphProvenanceEvaluation.classCheck (GraphProvenanceEvaluation.key weight input)) ∧
      (∀ {M : ExecModel} {n k : Nat} [DecidableEq M.Class]
        (check : GraphEdgeKey M → Bool) (weight : EdgeWeight M (ProvRows k))
        (seed : M.Class → ProvRows k) (rounds : Nat) {left right : GraphInput M n}
        (same : left.key = right.key) (admitted : left.key.admissible = true),
        (GraphProvenanceEvaluation.model weight n).evalRaw
          ⟨left.logicalCarrier check admitted, seed, rounds⟩ =
          (GraphProvenanceEvaluation.model weight n).evalRaw
            ⟨right.logicalCarrier check (same ▸ admitted), seed, rounds⟩) ∧
      (∀ {k : Nat} {xs ys : ProvRows k},
        canonicalRows xs = canonicalRows ys ↔ rowsDenote xs = rowsDenote ys) ∧
      (∀ {M : ExecModel} {n k : Nat} (q : GraphEvaluationKey M n (ProvRows k))
        (answer : Fin n → ProvRows k), GraphProvenanceEvaluation.classCheck q = some answer →
        let r := q.request
        wStep (provenance k) (rowsWeights r.rules) (rowsDenote ∘ r.seed) (rowsDenote ∘ answer) =
          rowsDenote ∘ answer ∧
        ∀ t, VLe (provenance k) (wStep (provenance k) (rowsWeights r.rules)
          (rowsDenote ∘ r.seed) t) t → VLe (provenance k) (rowsDenote ∘ answer) t) ∧
      (∀ {M : ExecModel} {n k : Nat} (weight : EdgeWeight M (ProvRows k))
        (input : GraphEvaluationInput M n (ProvRows k)),
        (GraphProvenanceEvaluation.model weight n).evalRaw input = .error (.unstableAtFuel input.rounds) ↔
          let r := (input.key weight).request
          let x := rowsDenote ∘ rowsNaive r.rules r.seed r.rounds
          wStep (provenance k) (rowsWeights r.rules) (rowsDenote ∘ r.seed) x ≠ x)
  | .booleanBound =>
      (∀ {n : Nat} (edges : Graph n) (base : BVec n),
        wNaive boolean (weightedTrue edges) base n = closure edges base) ∧
      (∀ {n : Nat} (edges : Graph n) (base : BVec n),
        let answer := wNaive boolean (weightedTrue edges) base n
        wStep boolean (weightedTrue edges) base answer = answer ∧
          ∀ t, VLe boolean (wStep boolean (weightedTrue edges) base t) t →
            VLe boolean answer t) ∧
      (∀ {n : Nat} (edges : Graph n) (base : BVec n) (rounds : Nat),
        let answer := wNaive boolean (weightedTrue edges) base rounds
        wStep boolean (weightedTrue edges) base answer = answer →
        wNaive boolean (weightedTrue edges) base n = answer)
  | .minPlusBound =>
      ∀ {n : Nat} (edges : List (Edge n × Option Nat)) (base : Fin n → Option Nat),
        ∃ r, checkedWeightedRound minPlus edges base r = some (wNaive minPlus edges base r)
  | .maxPlusBound =>
      (∀ {n : Nat} (edges : List (Edge n × Option Nat)) (base : Fin n → Option Nat)
        (rank : Fin n → Nat) (rounds : Nat),
        (∀ e ∈ edges, ∀ p ∈ e.1.prem, rank p < rank e.1.head) →
        (∀ v, rank v < rounds) →
        checkedWeightedRound maxPlus edges base rounds = some (wNaive maxPlus edges base rounds)) ∧
      (∀ x : Option Nat, positiveCycle x ≠ x)
  | .provenanceBound =>
      (∀ {n k : Nat} (edges : List (Edge n × ProvRows k)) (base : Fin n → ProvRows k),
        checkedProvenanceRound edges base (n * 2 ^ k) = some (rowsNaive edges base (n * 2 ^ k))) ∧
      (∀ {n k : Nat} (edges : List (Edge n × ProvRows k)) (base : Fin n → ProvRows k)
        (rounds : Nat) (answer : Fin n → ProvRows k),
        checkedProvenanceRound edges base rounds = some answer →
        wStep (provenance k) (rowsWeights edges) (rowsDenote ∘ base) (rowsDenote ∘ answer) =
          rowsDenote ∘ answer ∧
        ∀ t, VLe (provenance k) (wStep (provenance k) (rowsWeights edges)
          (rowsDenote ∘ base) t) t → VLe (provenance k) (rowsDenote ∘ answer) t)
  | .union =>
      ∀ {n : Nat} {A : Type} (R : OrderedSemiring A) (_hadd : ∀ a, R.add a a = a)
        (edges extra : List (Edge n × A)) (base : Fin n → A) (rounds : Nat),
        let answer := wNaive R (edges ++ extra) base rounds
        wStep R (edges ++ extra) base answer = answer →
        (VLe R (wStep R edges base answer) answer ∧ VLe R (wStep R extra base answer) answer) ∧
        ∀ t, VLe R (wStep R edges base t) t → VLe R (wStep R extra base t) t → VLe R answer t
  | .views =>
      (∀ {n : Nat} {B : Type} [DecidableEq B] (old : Fin n → B)
        (change : Fin n → Option (B × B)) (current : Fin n → B),
        checkedApplyViewChange old change = some current ↔
          (∀ i, viewChangePriorMatches old change i = true) ∧
          applyViewChange old change = current) ∧
      (∀ {n : Nat} {A B : Type} [DecidableEq B] (R : OrderedSemiring A)
        (edges : List (Edge n × A)) (base : Fin n → A) (observe : A → B)
        (old : Fin n → B) (r s : Nat),
        wStep R edges base (wNaive R edges base r) = wNaive R edges base r →
        wStep R edges base (wNaive R edges base s) = wNaive R edges base s →
        viewChange old (projectView observe (wNaive R edges base r)) =
          viewChange old (projectView observe (wNaive R edges base s)))
  | .components =>
      (∀ {n : Nat} (rules : Graph n),
        ∃ (label : Fin n → Nat) (rank : Nat → Nat) (count : Nat),
          MSTNF.Boolean.SCCScheduleBridge.checkBridge rules label rank count = true) ∧
      (∀ {n : Nat} {rules : Graph n} {label : Fin n → Nat} {rank : Nat → Nat} {count : Nat},
        MSTNF.Boolean.SCCScheduleBridge.checkBridge rules label rank count = true →
        ∀ i j, label i = label j ↔
          Reach (MSTNF.Boolean.SCCScheduleBridge.premiseArcs rules) [i] j ∧
          Reach (MSTNF.Boolean.SCCScheduleBridge.premiseArcs rules) [j] i) ∧
      (∀ {n : Nat} {rules : Graph n} {label : Fin n → Nat} {rank : Nat → Nat} {count : Nat}
        (base : BVec n), MSTNF.Boolean.SCCScheduleBridge.checkBridge rules label rank count = true →
        ∃ answer : Bits n,
          MSTNF.Boolean.ComponentSolve.checkedSolve rules base (fun v => rank (label v)) count =
            some answer ∧ answer.read = closure rules base ∧ Saturated rules base answer.read ∧
          ∀ t, Saturated rules base t → Included answer.read t) ∧
      (∀ {n : Nat} {rules : Graph n} {label : Fin n → Nat} {rank : Nat → Nat} {count : Nat}
        {certificate : MSTNF.Boolean.NamedSCCForest.Certificate n
          (MSTNF.Boolean.SCCScheduleBridge.premiseArcs rules).toArray.size},
        MSTNF.Boolean.SCCScheduleBridge.checkBridgeForest rules label rank count certificate = true →
        ∀ i j, label i = label j ↔
          Reach (MSTNF.Boolean.SCCScheduleBridge.premiseArcs rules) [i] j ∧
          Reach (MSTNF.Boolean.SCCScheduleBridge.premiseArcs rules) [j] i)
  | .componentIdentity =>
      (∀ {Port Witness : Type} (left right : ComponentIdentity.Presentation Port Witness),
        left.structureId = right.structureId ↔ left.members.Perm right.members ∧
          left.rules.Perm right.rules) ∧
      (∀ {Port Witness Projection Observation Algebra Semantics Parameters : Type}
        (left right : ComponentIdentity.EvaluationRequest
          Port Witness Projection Observation Algebra Semantics Parameters),
        left = right ↔ left.structureId = right.structureId ∧
          (∀ projection port, left.directReads projection port = right.directReads projection port) ∧
          left.algebra = right.algebra ∧ left.semantics = right.semantics ∧
          left.parameters = right.parameters) ∧
      (∀ {Port Projection Observation : Type}
        (left right : ComponentIdentity.PortExport Port Projection Observation),
        left = right ↔ left.projection = right.projection ∧ ∀ port, left.atPort port = right.atPort port) ∧
      (∀ {Port Projection Observation : Type} [DecidableEq Port] (projection : Projection)
        {left right : List Port} {observeLeft observeRight : Port → Observation} {port : Port},
        port ∈ left → port ∈ right → observeLeft port = observeRight port →
        (ComponentIdentity.PortExport.onMembers projection left observeLeft).atPort port =
          (ComponentIdentity.PortExport.onMembers projection right observeRight).atPort port)
  | .withdrawal =>
      (∀ {n : Nat} (rules : Graph n) (old drops : List (Fin n)) (previous : BVec n),
        previous = MSTNF.Boolean.SeedWithdrawal.fresh rules old →
        MSTNF.Boolean.SeedWithdrawal.withdraw rules previous old drops =
          MSTNF.Boolean.SeedWithdrawal.fresh rules (MSTNF.Boolean.SeedWithdrawal.survivors old drops)) ∧
      (∀ {Key Obs : Type} [DecidableEq Key] [DecidableEq Obs]
        (prior : PrefixState Key Obs) (edits : List (Update Key Obs)),
        observedPrefixes prior edits = freshPrefixes prior edits) ∧
      (∀ {n m : Nat} {Key Reader : Type} [DecidableEq Key] [DecidableEq Reader]
        {old : Selection n Key (List Key)}
        (prior : MSTNF.Boolean.WithdrawalSubscriptions.Bound n Key Reader old)
        (next : Selection m Key (List Key)) (target : Reader) (project : BVec m → Bool) (key : Key),
        let refreshed := MSTNF.Boolean.WithdrawalSubscriptions.step prior next target project
        refreshed.model.bits.read = next.truth ∧
          refreshed.readers.value target = project next.truth ∧
          refreshed.readers.index.reverse key target = decide (key ∈ next.observations)) ∧
      (∀ {n m : Nat} {Key Reader : Type} [DecidableEq Key] [DecidableEq Reader]
        {old : Selection n Key (List Key)}
        (prior : MSTNF.Boolean.WithdrawalSubscriptions.Bound n Key Reader old)
        (next : Selection m Key (List Key)) (target : Reader) (project : BVec m → Bool) (key : Key),
        prior.readers.value target = project next.truth →
        let refreshed := MSTNF.Boolean.WithdrawalSubscriptions.step prior next target project
        refreshed.readers.value target = prior.readers.value target ∧
          refreshed.readers.index.reverse key target = decide (key ∈ next.observations))
  | .certificates =>
      (∀ {n : Nat} (edges : Graph n) (base : BVec n) (v : Fin n),
        (∃ cert, Round2.Hypergraph.check edges base cert v = true) ↔ closure edges base v = true) ∧
      (∀ {n : Nat} {Key Obs : Type} [DecidableEq Key] (s : Selection n Key Obs)
        (rules : List (Key × Edge n)) (seeds : List (Fin n)) (scope model : BVec n) (v : Fin n),
        MSTNF.Boolean.ScopedSelectedNegative.check s rules seeds scope model v = true →
          s.truth v = false) ∧
      (∀ {n : Nat} {Key Obs : Type} [DecidableEq Key] (s : Selection n Key Obs)
        (scope : BVec n) (v : Fin n),
        scope v = true → (∀ e ∈ s.graph, scope e.head = true → ∀ p ∈ e.prem, scope p = true) →
        s.truth v = false →
        MSTNF.Boolean.ScopedSelectedNegative.check s
          (MSTNF.Boolean.ScopedSelectedNegative.rulesIn s scope)
          (MSTNF.Boolean.ScopedSelectedNegative.seedsIn s scope) scope s.truth v = true) ∧
      (∀ {n : Nat} {Key FullKey : Type} [DecidableEq Key]
        (captured : Program n Key) (full : Program n FullKey) (cells : Cells n Key) (v : Fin n),
        Included captured.seed full.seed →
        (∀ e ∈ captured.graph, e ∈ full.graph) →
        MSTNF.Boolean.RankedCheck.positive captured cells v = true →
        Derives full.graph full.seed v)
  | .span =>
      (∀ {n : Nat} (duration : Fin n → Nat) (arcs : List (Span.Arc n))
        (time : Fin n → Nat) (v : Fin n),
        wStep maxPlus (Span.rules duration arcs) (Span.base duration) (fun u => some (time u)) v =
          some (Span.step duration arcs time v)) ∧
      (∀ {n : Nat} (duration rank : Fin n → Nat) (arcs : List (Span.Arc n)) (rounds : Nat),
        (∀ a ∈ arcs, rank a.predecessor < rank a.task) → (∀ v, rank v < rounds) →
        let answer := wNaive maxPlus (Span.rules duration arcs) (Span.base duration) rounds
        let times := fun v => (answer v).getD 0
        (∀ v, answer v = some (times v) ∧ times v = Span.step duration arcs times v) ∧
          ∀ other : Fin n → Nat, (∀ v, Span.step duration arcs other v ≤ other v) →
            ∀ v, times v ≤ other v)

end Clause

theorem statement_proved (clause : Clause) : clause.statement := by
  cases clause with
  | identity =>
      exact ⟨@Carrier.checkLogicalIdentity_iff, @LogicalCarrier.node_value_eq,
        @LogicalCarrier.admitted_eq, @emitted_port_order⟩
  | admission =>
      exact ⟨@emitted_is_checked, @mem_edges_iff_admissionCauses_eq_nil, @mem_admissionCauses_iff⟩
  | edgeModel =>
      exact ⟨@graphEdgeExecModel_hasMSTNFProfile, @LogicalCarrier.graphEdgeModel_eval⟩
  | graphModel =>
      refine ⟨fun M n _ check => graphConstructionModel_hasMSTNFProfile (M := M) (n := n) check,
        @graphConstruction_refusal_iff, @GraphInput.carrier_logical_identity,
        @GraphInput.rawReport_eq, ?_, @GraphInput.logicalCarrier_sameAdmittedGraph⟩
      intro M n _ raw check
      constructor
      · change (if raw.key.admissible then some (raw.key.report check) else none) =
          (if raw.key.admissible then some (raw.rawReport check) else none)
        rw [GraphInput.rawReport_eq]
      · rfl
  | weightedPassage =>
      exact @LogicalCarrier.quotientWeightedRules_congr
  | weightedModel =>
      exact ⟨@GraphEvaluation.model_hasMSTNFProfile, @GraphEvaluation.agrees_with_checked_evaluation,
        fun R e b r s x y hx hy => checkedWeightedRound_unique R e b r s x y hx hy,
        @GraphEvaluation.same_construction_key_same_result,
        @GraphEvaluation.representative_is_least, @GraphEvaluation.refusal_means_unstable_at_round⟩
  | provenanceModel =>
      exact ⟨@GraphProvenanceEvaluation.model_hasMSTNFProfile, @GraphProvenanceEvaluation.rawCheck_factors,
        @GraphProvenanceEvaluation.same_construction_key_same_result, @canonicalRows_eq_iff,
        @GraphProvenanceEvaluation.representative_is_least,
        @GraphProvenanceEvaluation.refusal_means_unstable_at_round⟩
  | booleanBound =>
      exact ⟨@boolean_bound_exact, @boolean_bound_least, @boolean_bound_unique⟩
  | minPlusBound =>
      exact @checkedMinPlusRound_exists
  | maxPlusBound =>
      exact ⟨fun edges base rank rounds => checkedWeightedRound_dag_bound maxPlus edges base rank rounds,
        positive_cycle_never_fixed⟩
  | provenanceBound =>
      exact ⟨fun e b => checkedProvenanceRound_bound e b,
        fun e b r x h => checkedProvenanceRound_least e b r x h⟩
  | union =>
      exact fun R h e f b r s => stable_union_least_joint R h e f b r s
  | views =>
      exact ⟨fun old change current => checkedApplyViewChange_some_iff old change current,
        fun R e b observe old r s hr hs => certified_viewChange_unique R e b observe old r s hr hs⟩
  | components =>
      exact ⟨@MSTNF.Boolean.SCCScheduleBridge.checkBridge_exists,
        @MSTNF.Boolean.SCCScheduleBridge.accepted_scc_exact,
        @MSTNF.Boolean.SCCScheduleBridge.accepted_least_model,
        @MSTNF.Boolean.SCCScheduleBridge.accepted_scc_exact_forest⟩
  | componentIdentity =>
      exact ⟨@ComponentIdentity.structureId_eq_iff, @ComponentIdentity.evaluationRequest_eq_iff,
        @ComponentIdentity.portExport_eq_iff, @ComponentIdentity.shared_port_observation⟩
  | withdrawal =>
      exact ⟨@MSTNF.Boolean.SeedWithdrawal.withdraw_equals_fresh,
        fun prior edits => prefixes_exact prior edits,
        fun prior next target project key =>
          MSTNF.Boolean.WithdrawalSubscriptions.step_exact prior next target project key,
        fun prior next target project key same =>
          MSTNF.Boolean.WithdrawalSubscriptions.step_equal_value_refreshes prior next target project key same⟩
  | certificates =>
      exact ⟨@Round2.Hypergraph.checker_sound_complete,
        fun v r s scope model target h =>
          MSTNF.Boolean.ScopedSelectedNegative.check_sound v r s scope model target h,
        fun s scope v => MSTNF.Boolean.ScopedSelectedNegative.check_complete s _ _ scope v rfl rfl,
        fun captured full cells v hs hr h =>
          MSTNF.Boolean.RankedCheck.positive_admitted_sound captured full cells v hs hr h⟩
  | span =>
      exact ⟨@Span.wStep_eq_step, @Span.ranked_least⟩

/-- The semantic intent is fixed independently of the registry and packets. -/
def Theory (layer : Layer) : Prop :=
  ∀ clause : Clause, clause.layer = layer → clause.statement

def mandatoryGoals : Layer → List Clause
  | .one => [.identity, .admission, .edgeModel, .graphModel, .weightedPassage]
  | .two => [.weightedModel, .provenanceModel, .booleanBound, .minPlusBound, .maxPlusBound,
      .provenanceBound, .union, .views, .components, .componentIdentity, .withdrawal,
      .certificates, .span]

theorem mandatory_iff_semantic_clause (layer : Layer) (clause : Clause) :
    clause ∈ mandatoryGoals layer ↔ clause.layer = layer := by
  cases layer <;> cases clause <;> decide

/-- A certificate carries the proof itself. The deliberately permissive mutant
accepts a missing certificate, which the real verifier rejects. -/
def goalContract (clause : Clause) : GoalContract where
  History := Unit
  Certificate := Option (PLift clause.statement)
  lawful := fun _ => True
  claim := fun _ => clause.statement
  verify := fun _ certificate => certificate.isSome
  mutantVerify := fun _ _ => true

theorem withheld_certificate_refused (clause : Clause) :
    (goalContract clause).verify () none = false := rfl

def adequacy (clause : Clause) : GoalAdequacy (goalContract clause) :=
  .mutantDivergence () none True.intro (fun _ _ => statement_proved clause) rfl rfl

def criticalGoals : Layer → List Clause
  | .one => [.identity]
  | .two => [.components]

def profile (layer : Layer) : IntentProfile where
  Goal := Clause
  contract := goalContract
  mandatoryGoals := mandatoryGoals layer
  criticalGoals := criticalGoals layer
  adequacy := adequacy
  policy := .requireLoadBearing

def registry : IntentRegistryKernel Layer Layer where
  IntentSpec := Layer
  profile := profile
  currentSpec := id
  addressOf := id
  registeredAddress := id
  registryExact := fun _ => rfl
  addressInjective := fun equal => equal

def observation : IntentObservationKernel Layer Layer Layer registry where
  observe := fun _ _ _ => ()
  verifySound := by
    intro _ _ goal certificate accepted
    change Option (PLift goal.statement) at certificate
    cases certificate with
    | none => cases accepted
    | some proof => exact proof.down

theorem coverage : IntentCoverageContract registry observation (fun layer _ => Theory layer) where
  mandatoryClaimsSuffice layer _ established clause belongs :=
    established clause ((mandatory_iff_semantic_clause layer clause).mpr belongs)

private def layerSeal : SnapshotSeal Layer Unit Unit Layer Unit Unit Unit Unit where
  IsSealed coordinates := coordinates.addressRegistry = coordinates.epoch

def snapshot (layer : Layer) : SealedSnapshot layerSeal where
  coordinates := ⟨layer, (), (), layer, (), (), (), ()⟩
  sealed := rfl

private def projection : CarrierProjection Layer Layer Unit Unit Layer Unit Unit Unit Unit where
  epoch := id
  historyHead := fun _ => ()
  assumptionRoot := fun _ => ()
  addressRegistry := id
  sourceWindow := fun _ => ()
  failureModel := fun _ => ()
  proposalWindow := fun _ => ()
  implementationBundle := fun _ => ()

def carrier (layer : Layer) : SnapshotCarrier projection (snapshot layer) :=
  ⟨layer, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem binding : IntentEpochBinding (sealSpec := layerSeal) registry where
  sameEpochAddress first second same := by
    change first.coordinates.addressRegistry = second.coordinates.addressRegistry
    exact first.sealed.trans (same.trans second.sealed.symm)

private theorem loadBearing (clause : Clause) :
    (adequacy clause).evidence.IsLoadBearing := by
  intro impossible
  cases impossible

private theorem profileAdequate (layer : Layer) : ClosureAdequate (profile layer) := by
  cases layer
  · exact ⟨Or.inr ⟨.identity, by change Clause.identity ∈ mandatoryGoals .one; decide,
        loadBearing .identity⟩,
      ⟨.identity, by change Clause.identity ∈ criticalGoals .one; decide, loadBearing .identity⟩⟩
  · exact ⟨Or.inr ⟨.components, by change Clause.components ∈ mandatoryGoals .two; decide,
        loadBearing .components⟩,
      ⟨.components, by change Clause.components ∈ criticalGoals .two; decide,
        loadBearing .components⟩⟩

abbrev Packet (layer : Layer) :=
  DerivedIntentClosureAt registry observation (snapshot layer) (carrier layer)

theorem closed_implies_theory {layer : Layer} (closed : Packet layer) : Theory layer :=
  DerivedIntentClosureAt.intentSatisfied coverage closed

theorem mandatory_certificate_cannot_be_withheld {layer : Layer} (closed : Packet layer)
    (clause : Clause) (belongs : clause.layer = layer) : closed.certificate clause ≠ none := by
  have accepted := closed.accepted clause ((mandatory_iff_semantic_clause layer clause).mpr belongs)
  change (closed.certificate clause).isSome = true at accepted
  intro withheld
  rw [withheld] at accepted
  cases accepted

def packet (layer : Layer) : Packet layer where
  epochBinding := binding
  observedSnapshot := snapshot layer
  snapshotBound := rfl
  requireLoadBearing := rfl
  closureAdequate := profileAdequate layer
  certificate := fun clause => some ⟨statement_proved clause⟩
  accepted := fun _ _ => rfl

theorem layer1_closed : Theory .one := closed_implies_theory (packet .one)

theorem layer2_closed : Theory .two := closed_implies_theory (packet .two)

theorem layers_closed : Theory .one ∧ Theory .two := ⟨layer1_closed, layer2_closed⟩

end MSTNF.LayerIntentClosure
