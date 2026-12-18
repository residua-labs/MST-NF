import MSTNF.Layers.Instances.Interpretation
import MSTNF.Layers.Instances.RCCBridge
import MSTNF.Layers.Boolean.Layer2

/-! RCC's obligation closure as a Layer-3 instance.

The positive obligation graph is the Layer-1 witnessed hypergraph.  Every
source rule retains the three admission premises required by the graph layer;
the reserved admission port is seeded.  The producer is the pinned RCC
normalizer itself, not a second fixed-point engine. -/

namespace MSTNF.Instances.RCCObligation

open MSTNecessityExecModelMWE NfCompose.GraphLayer
open Round2 Round2.Hypergraph Round2.Weighted Round2.Layer2
open Round2.Layer2.FixedPointExecModel (Request)
open Residua.RCC

/-- One RCC closure request over a finite positive obligation hypergraph.
`epochChanged` and `rootRefuted` are explicit source residues, not extra
proof rules. -/
structure Input (n : Nat) where
  edges : Graph n
  base : BVec n
  root : Fin n
  epochChanged : Bool := false
  rootRefuted : Bool := false

inductive Verdict where
  | closed
  | awaitOpenPremise
  | reepochEpochChanged
  | haltRootRefuted
  | haltLayerRefusal
  deriving DecidableEq, Repr

structure Observation where
  verdict : Verdict
  members : List Nat
  deriving DecidableEq, Repr

/-- Positional classes make the Layer-1 logical identity exact.  Every class
is admitted; refusals of the closure itself are carried by the RCC verdict. -/
def model (n : Nat) : ExecModel where
  Raw := Fin (n + 1)
  Class := Fin (n + 1)
  Rep := Fin (n + 1)
  Residue := Empty
  Outcome := Fin (n + 1)
  q := id
  evalRaw := id
  evalClass := id
  admissible := fun _ => true
  rho := fun _ => none
  sigma := some

instance : DecidableEq (model n).Class := inferInstanceAs (DecidableEq (Fin (n + 1)))

theorem profile (n : Nat) : hasMSTNFProfile (model n) := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro _ _ denied
    contradiction
  · intro _ _ _
    exact Option.some_ne_none _

/-- The reserved last port supplies source, evidence and checker.  It is
seeded and is not part of the source obligation hypergraph. -/
def witnessed (e : Edge n) : WitnessedRule (model n) (n + 1) :=
  ⟨⟨Fin.last n, Fin.last n, Fin.last n, e.head.castSucc, e.prem.map Fin.castSucc⟩,
    Fin.last n⟩

def observedArcs (e : Edge n) : List (ObservedArc (model n) (n + 1)) :=
  e.prem.map fun port => ⟨⟨e.head.castSucc, [port.castSucc]⟩, Fin.last n⟩

def graph (input : Input n) : GraphInput (model n) (n + 1) :=
  ⟨id, input.edges.map witnessed, input.edges.flatMap observedArcs⟩

def sourceRule (e : Edge n) : Edge (n + 1) :=
  ⟨e.head.castSucc, [Fin.last n, Fin.last n, Fin.last n] ++ e.prem.map Fin.castSucc⟩

def sourceEdges (input : Input n) : Graph (n + 1) :=
  input.edges.map sourceRule

def sourceSeed (input : Input n) : BVec (n + 1) :=
  fun port => if lower : port.val < n then input.base ⟨port.val, lower⟩ else true

/-- Ascending finite-port enumeration without the irreducible `Fin.foldr`
loop, so concrete producer controls reduce in the kernel. -/
def finAscending : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (finAscending n).map Fin.castSucc ++ [⟨n, Nat.lt_succ_self n⟩]

def truth (answer : Fin (n + 1) → Bool) : List Nat :=
  ((finAscending n).filter fun port => answer port.castSucc).map Fin.val

def verdictOf (input : Input n) (answer : BVec (n + 1)) : Verdict :=
  if input.epochChanged then
    .reepochEpochChanged
  else if input.rootRefuted then
    .haltRootRefuted
  else if answer input.root.castSucc then
    .closed
  else
    .awaitOpenPremise

def registration (n : Nat) : Registration (model n) (n + 1) Bool Bool where
  algebra := Algebra.weighted boolean (fun _ => true)
  classSupported := fun _ => true
  inDomain := fun _ => true
  stability := fun _ => some (.bounded (n + 1))
  evidence_sound := by
    intro problem evidence _ _ accepted
    cases Option.some.inj accepted
    change StableAt boolean (denotedRequest (fun _ => true) id (problem.atRound (n + 1)))
    rw [denotedRequest_id]
    simpa only [StableAt, GraphEvaluationInput.key, Problem.atRound,
      LogicalCarrier.quotientWeightedRules, Carrier.weightedRules, Carrier.hyperedges,
      weightedTrue, List.map_map, Function.comp_def] using
      boolean_bound_stable problem.graph.carrier.hyperedges
        (problem.seed ∘ problem.graph.carrier.nodeQ)

def interpretation (n : Nat) :
    Interpretation (model n) (n + 1) (Input n) Unit Bool Bool Observation where
  profile := profile n
  graph := graph
  kind := fun _ => ()
  edgeCheck := fun _ _ => true
  registration := registration n
  seed := sourceSeed
  rounds := fun _ => n + 1
  observe := fun input result => match result with
    | .ok (_, .ok answer) => ⟨verdictOf input answer, truth answer⟩
    | _ => ⟨.haltLayerRefusal, []⟩

def sourceRequest (input : Input n) (rounds : Nat) : Request (n + 1) Bool :=
  ⟨weightedTrue (sourceEdges input), sourceSeed input, rounds⟩

/-- The canonical layer-2 Boolean fixed point of the source obligation graph. -/
def rccClosure (input : Input n) : BVec (n + 1) :=
  closure (sourceEdges input) (sourceSeed input)

/-- The public observation determined by that fixed point and the explicit
input residues. -/
def fixedPointObservation (input : Input n) : Observation :=
  ⟨verdictOf input (rccClosure input), truth (rccClosure input)⟩

/-- The semantic verdict: `closed` is exactly membership of the obligation
root in the least Boolean fixed point, while the other public branches are
the named input residues.  The member list is always the least fixed point,
so a correct verdict cannot be detached from the computed closure. -/
def semanticClaim (input : Input n) (observation : Observation) : Prop :=
  ∃ answer : Fin (n + 1) → Bool,
    IsLeast boolean (sourceRequest input (n + 1)) answer ∧
    observation.members = truth answer ∧
    match observation.verdict with
    | .closed =>
      input.epochChanged = false ∧ input.rootRefuted = false ∧
        answer input.root.castSucc = true
    | .awaitOpenPremise =>
      input.epochChanged = false ∧ input.rootRefuted = false ∧
        answer input.root.castSucc = false
    | .reepochEpochChanged => input.epochChanged = true
    | .haltRootRefuted => input.epochChanged = false ∧ input.rootRefuted = true
    | .haltLayerRefusal => False

def semantics (n : Nat) : Semantics (model n) (n + 1) (Input n) Unit Bool Observation where
  ports := fun _ i => ((), i)
  candidates := fun input => input.edges.map fun edge =>
    (sourceRule edge, (edge.head.castSucc, (sourceRule edge).prem, Fin.last n))
  observations := fun input => input.edges.flatMap fun edge => edge.prem.map fun port =>
    (⟨edge.head.castSucc, [port.castSucc]⟩,
      (edge.head.castSucc, [port.castSucc], Fin.last n))
  certified := fun _ _ => True
  request := sourceRequest
  classSupported := fun _ => True
  inDomain := fun _ => True
  claim := semanticClaim

theorem binding (n : Nat) : Binding (interpretation n) (semantics n) where
  ports := fun _ _ => rfl
  candidates := by
    intro input
    simp [Interpretation.candidates, Interpretation.carrier, interpretation, semantics, graph,
      GraphInput.carrier, List.map_map, Function.comp_def, Carrier.edgeQ, Carrier.headQ,
      Carrier.premiseQs, Carrier.witnessQ, Carrier.nodeQ, witnessed, sourceRule,
      Round2.AdmissionGraph.Candidate.edge, model]
  observed := by
    intro input
    simp [Interpretation.observations, Interpretation.carrier, interpretation, semantics, graph,
      GraphInput.carrier, observedArcs, List.map_flatMap, List.map_map, Function.comp_def,
      Carrier.observedArcQ, Carrier.nodeQ, model]
  checker := fun _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  request := by
    intro input admitted rounds
    unfold Problem.denotation
    change denotedRequest (fun _ => true) id
      (((interpretation n).problem input admitted).atRound rounds) = sourceRequest input rounds
    rw [denotedRequest_id]
    simp [sourceRequest, sourceEdges, weightedTrue, Problem.atRound, Interpretation.problem,
      interpretation, GraphInput.logicalCarrier, GraphInput.carrier, GraphEvaluationInput.key,
      LogicalCarrier.quotientWeightedRules, Carrier.weightedRules, Carrier.edges, Carrier.nodeQ,
      model, graph, List.map_map, Function.comp_def, sourceRule,
      Round2.AdmissionGraph.Candidate.edge]
    change List.map _ (List.filter (fun _ => true) (input.edges.map witnessed)) = _
    rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map]
    rfl
  classSupported := fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  inDomain := fun _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  observation := by
    intro input result source meaning
    cases result with
    | error refusal =>
      cases refusal
      have valid : (graph input).key.validPorts := by
        intro i j same
        exact same
      exact False.elim (meaning valid)
    | ok pair =>
      obtain ⟨report, evaluation⟩ := pair
      obtain ⟨admitted, _, evaluated⟩ := meaning
      let problem := (interpretation n).problem input admitted
      cases evaluation with
      | error reason =>
        have registered : (registration n).admit problem = .ok (.bounded (n + 1)) := by
          simp [Registration.admit, registration]
        obtain ⟨_, succeeds⟩ := (registration n).adequate_fuel_accepts
          problem (n + 1) (n + 1) registered (Nat.le_refl _)
        have status := (registration n).meaning_status problem (n + 1) evaluated
        rw [succeeds] at status
        cases status
      | ok answer =>
        have least := evaluated.2.2
        change IsLeast boolean
          (problem.denotation (interpretation n).registration.algebra (n + 1)) answer at least
        dsimp only [problem] at least
        rw [source.request admitted (n + 1)] at least
        have observed_eq : (interpretation n).observe input (.ok (report, .ok answer)) =
            ⟨verdictOf input answer, truth answer⟩ := rfl
        rw [observed_eq]
        refine ⟨answer, least, rfl, ?_⟩
        cases epoch : input.epochChanged <;>
          cases refuted : input.rootRefuted <;>
          cases rootAnswer : answer input.root.castSucc <;>
          simp [verdictOf, epoch, refuted, rootAnswer]

/-! ### The pinned RCC normalizer as the producer -/

def obligationExec (input : Input n) : Exec where
  State := BVec (n + 1)
  measure := fun state => (n + 1) - weight (n + 1) state
  closed := fun state =>
    step (sourceEdges input) (sourceSeed input) state = state ∧
      verdictOf input state = .closed
  closedDecidable := fun _ => inferInstance
  stepOpen := fun state openProof =>
    if fixed : step (sourceEdges input) (sourceSeed input) state = state then
      if epoch : input.epochChanged = true then
        .reepoch "epoch changed"
      else if refuted : input.rootRefuted = true then
        .halt "root refuted"
      else if rootClosed : state input.root.castSucc = true then
        False.elim (openProof ⟨fixed, by
          simp [verdictOf, epoch, refuted, rootClosed]⟩)
      else
        .await "open premise"
    else
      .advanced (step (sourceEdges input) (sourceSeed input) state) (by
        have strict := included_strict_weight
          (step_infl (sourceEdges input) (sourceSeed input) state) fixed
        have bound := weight_bound (step (sourceEdges input) (sourceSeed input) state)
        omega)

def outcomeState {input : Input n} :
    NormalizeResult (BVec (n + 1)) (obligationExec input).closed → BVec (n + 1)
  | .closed state _ => state
  | .await state _ => state
  | .reepoch state _ => state
  | .halt state _ => state

/-- Public observation of the four actual RCC terminal branches. -/
def observationOfResult (input : Input n) :
    NormalizeResult (BVec (n + 1)) (obligationExec input).closed → Observation
  | .closed state _ => ⟨.closed, truth state⟩
  | .await state _ => ⟨.awaitOpenPremise, truth state⟩
  | .reepoch state _ => ⟨.reepochEpochChanged, truth state⟩
  | .halt state _ => ⟨.haltRootRefuted, truth state⟩

/-- At a fixed Boolean state, the residue-aware normalizer exposes exactly the
same public verdict as the Boolean terminal state. -/
theorem fixed_observation (input : Input n) (s : BVec (n + 1))
    (fixed : step (sourceEdges input) (sourceSeed input) s = s) :
    observationOfResult input (normalize (obligationExec input) s) =
      ⟨verdictOf input s, truth s⟩ := by
  rw [normalize]
  by_cases epoch : input.epochChanged = true
  · have notClosed : ¬ (obligationExec input).closed s := by
      intro closed
      have closedVerdict := closed.2
      simp [verdictOf, epoch] at closedVerdict
    simp only [notClosed, ↓reduceDIte]
    simp [obligationExec, fixed, epoch, verdictOf, observationOfResult]
  · by_cases refuted : input.rootRefuted = true
    · have notClosed : ¬ (obligationExec input).closed s := by
        intro closed
        have closedVerdict := closed.2
        simp [verdictOf, epoch, refuted] at closedVerdict
      simp only [notClosed, ↓reduceDIte]
      simp [obligationExec, fixed, epoch, refuted, verdictOf, observationOfResult]
    · by_cases root : s input.root.castSucc = true
      · have closedNow : (obligationExec input).closed s := by
          exact ⟨fixed, by simp [verdictOf, epoch, refuted, root]⟩
        simp only [closedNow, ↓reduceDIte]
        simp [observationOfResult, verdictOf, epoch, refuted, root]
      · have notClosed : ¬ (obligationExec input).closed s := by
          intro closed
          have closedVerdict := closed.2
          simp [verdictOf, epoch, refuted, root] at closedVerdict
        simp only [notClosed, ↓reduceDIte]
        simp [obligationExec, fixed, epoch, refuted, root, verdictOf, observationOfResult]

/-- Structural induction on the first stable iteration avoids choice in the
observable computation theorem. -/
theorem normalize_stable_index (input : Input n) (s : BVec (n + 1)) (m : Nat)
    (stable : iterate (step (sourceEdges input) (sourceSeed input)) s (m + 1) =
      iterate (step (sourceEdges input) (sourceSeed input)) s m) :
    observationOfResult input (normalize (obligationExec input) s) =
      let terminal := iterate (step (sourceEdges input) (sourceSeed input)) s m
      ⟨verdictOf input terminal, truth terminal⟩ := by
  induction m generalizing s with
  | zero =>
      change step (sourceEdges input) (sourceSeed input) s = s at stable
      rw [fixed_observation input s stable]
      rfl
  | succ m ih =>
      by_cases fixed : step (sourceEdges input) (sourceSeed input) s = s
      · rw [fixed_observation input s fixed]
        have terminal : iterate (step (sourceEdges input) (sourceSeed input)) s (m + 1) = s :=
          iterate_fixed _ s fixed _
        rw [terminal]
      · have notClosed : ¬ (obligationExec input).closed s := by
          intro closed
          exact fixed closed.1
        rw [normalize]
        simp only [notClosed, ↓reduceDIte]
        simp only [obligationExec, fixed, ↓reduceDIte]
        change observationOfResult input
          (normalize (obligationExec input) (step (sourceEdges input) (sourceSeed input) s)) =
            let terminal := iterate (step (sourceEdges input) (sourceSeed input)) s (m + 1)
            ⟨verdictOf input terminal, truth terminal⟩
        have iterShift (k : Nat) :
            iterate (step (sourceEdges input) (sourceSeed input))
                (step (sourceEdges input) (sourceSeed input) s) k =
              iterate (step (sourceEdges input) (sourceSeed input)) s (k + 1) := by
          rw [Round2.RCCBridge.iterate_shift]
          rfl
        have stableNext :
            iterate (step (sourceEdges input) (sourceSeed input))
                (step (sourceEdges input) (sourceSeed input) s) (m + 1) =
              iterate (step (sourceEdges input) (sourceSeed input))
                (step (sourceEdges input) (sourceSeed input) s) m := by
          rw [iterShift, iterShift]
          exact stable
        rw [ih (step (sourceEdges input) (sourceSeed input) s) stableNext]
        rw [iterShift]

/-- The residue-aware RCC normalizer computes the same Boolean terminal state
as the layer-2 iterator and tags it with the same public verdict. -/
theorem obligation_normalize_computes (input : Input n) (s : BVec (n + 1)) :
    observationOfResult input (normalize (obligationExec input) s) =
      let terminal := iterate (step (sourceEdges input) (sourceSeed input)) s (n + 1)
      ⟨verdictOf input terminal, truth terminal⟩ := by
  obtain ⟨m, bounded, stable⟩ := ranked_stabilizes
    (step (sourceEdges input) (sourceSeed input)) s (weight (n + 1)) (n + 1)
    (fun x => weight_bound x)
    (fun x notFixed => included_strict_weight
      (step_infl (sourceEdges input) (sourceSeed input) x) notFixed)
  have terminal : iterate (step (sourceEdges input) (sourceSeed input)) s (n + 1) =
      iterate (step (sourceEdges input) (sourceSeed input)) s m :=
    stable_after _ s m (n + 1) stable bounded
  rw [terminal]
  exact normalize_stable_index input s m stable

/-- RCC's actual producer: run the residue-aware pinned normalizer on the
admitted Horn graph and expose its terminal branch. -/
def producer (input : Input n) : Observation :=
  observationOfResult input (normalize (obligationExec input) empty)

theorem registration_evaluate_closure (input : Input n)
    (admitted : (graph input).key.admissible = true) :
    (registration n).evaluate ((interpretation n).problem input admitted) (n + 1) =
      .ok (rccClosure input) := by
  let problem := (interpretation n).problem input admitted
  have registered : (registration n).admit problem = .ok (.bounded (n + 1)) := by
    simp [Registration.admit, registration]
  have keyreq : ((problem.atRound (n + 1)).key
      ((registration n).algebra.weight)).request = sourceRequest input (n + 1) := by
    have requested := ((binding n).request input admitted (n + 1))
    change problem.denotation (registration n).algebra (n + 1) =
      sourceRequest input (n + 1) at requested
    unfold Problem.denotation at requested
    change denotedRequest (registration n).algebra.weight id (problem.atRound (n + 1)) =
      sourceRequest input (n + 1) at requested
    rw [denotedRequest_id] at requested
    exact requested
  have checked : (registration n).algebra.check (problem.atRound (n + 1)) =
      some (rccClosure input) := by
    change FixedPointExecModel.evaluate boolean
      ((problem.atRound (n + 1)).key ((registration n).algebra.weight)).request =
        some (rccClosure input)
    rw [keyreq]
    change checkedWeightedRound boolean (weightedTrue (sourceEdges input))
      (sourceSeed input) (n + 1) = some (rccClosure input)
    apply (checkedWeightedRound_some_iff boolean (weightedTrue (sourceEdges input))
      (sourceSeed input) (n + 1) (rccClosure input)).mpr
    constructor
    · exact (boolean_bound_exact (sourceEdges input) (sourceSeed input)).symm
    · change wStep boolean (weightedTrue (sourceEdges input)) (sourceSeed input)
        (closure (sourceEdges input) (sourceSeed input)) = closure (sourceEdges input) (sourceSeed input)
      rw [← boolean_bound_exact (sourceEdges input) (sourceSeed input)]
      exact boolean_bound_stable (sourceEdges input) (sourceSeed input)
  dsimp [Registration.evaluate]
  rw [registered, checked]

theorem reference_computes_closure (input : Input n) :
    (interpretation n).reference input = fixedPointObservation input := by
  have valid : ((interpretation n).graph input).key.validPorts := by
    intro i j same
    exact same
  have admitted : ((interpretation n).graph input).key.admissible = true := by
    simp only [GraphKey.admissible, decide_eq_true_eq]
    exact valid
  unfold Interpretation.reference Interpretation.run
  rw [dif_pos admitted]
  change (interpretation n).observe input
    (.ok (((interpretation n).graph input).rawReport ((interpretation n).edgeCheck input),
      (registration n).evaluate ((interpretation n).problem input admitted) (n + 1))) =
    fixedPointObservation input
  rw [registration_evaluate_closure input admitted]
  rfl

theorem producer_computes_closure (input : Input n) :
    producer input = fixedPointObservation input := by
  unfold producer fixedPointObservation rccClosure
  rw [obligation_normalize_computes]
  rfl

theorem producer_eq_reference (input : Input n) :
    producer input = (interpretation n).reference input :=
  (producer_computes_closure input).trans (reference_computes_closure input).symm

/-- Same-input conformance of the RCC producer. -/
def checkProducer (input : Input n) : Bool :=
  (interpretation n).check producer input

theorem checked_rcc_producer_fact (input : Input n)
    (accepted : checkProducer input = true) : (semantics n).claim input (producer input) := by
  apply (binding n).checked_producer_fact (interpretation n) (semantics n) producer input
  simpa only [checkProducer] using accepted

theorem checkProducer_accepts (input : Input n) : checkProducer input = true := by
  simp [checkProducer, Interpretation.check, producer_eq_reference]


/-! ### Concrete residue controls -/

def missingPremiseInput : Input 2 where
  edges := [⟨1, [0]⟩]
  base := fun _ => false
  root := 1

def closedInput : Input 2 where
  edges := [⟨1, [0]⟩]
  base := fun port => port.val = 0
  root := 1

def reepochInput : Input 2 where
  edges := [⟨1, [0]⟩]
  base := fun port => port.val = 0
  root := 1
  epochChanged := true

def haltedInput : Input 2 where
  edges := [⟨1, [0]⟩]
  base := fun port => port.val = 0
  root := 1
  rootRefuted := true

theorem missing_premise_control_accepted : checkProducer missingPremiseInput = true :=
  checkProducer_accepts missingPremiseInput

theorem closed_control_accepted : checkProducer closedInput = true :=
  checkProducer_accepts closedInput

theorem reepoch_control_accepted : checkProducer reepochInput = true :=
  checkProducer_accepts reepochInput

theorem halted_control_accepted : checkProducer haltedInput = true :=
  checkProducer_accepts haltedInput

theorem missing_reference_value :
    (interpretation 2).reference missingPremiseInput = ⟨.awaitOpenPremise, []⟩ := by
  rw [reference_computes_closure]
  rfl

theorem closed_reference_value :
    (interpretation 2).reference closedInput = ⟨.closed, [0, 1]⟩ := by
  rw [reference_computes_closure]
  rfl

theorem reepoch_reference_value :
    (interpretation 2).reference reepochInput = ⟨.reepochEpochChanged, [0, 1]⟩ := by
  rw [reference_computes_closure]
  rfl

theorem halted_reference_value :
    (interpretation 2).reference haltedInput = ⟨.haltRootRefuted, [0, 1]⟩ := by
  rw [reference_computes_closure]
  rfl

/-- The planted mutant says `closed` for an obligation whose premise is
missing.  The same-input checker refuses it. -/
def lyingProducer (_input : Input 2) : Observation :=
  ⟨.closed, []⟩

/-- A wrong-seed mutant computes the same shape with every obligation seeded. -/
def wrongSeedProducer (input : Input n) : Observation :=
  producer { input with base := fun _ => true }

/-- An omitted-candidate mutant drops the source obligation hypergraph. -/
def omittedCandidateProducer (input : Input n) : Observation :=
  producer { input with edges := [] }

theorem wrong_seed_output :
    wrongSeedProducer missingPremiseInput = ⟨.closed, [0, 1]⟩ := by
  change producer { missingPremiseInput with base := fun _ => true } = ⟨.closed, [0, 1]⟩
  rw [producer_computes_closure]
  rfl

theorem omitted_candidate_output :
    omittedCandidateProducer closedInput = ⟨.awaitOpenPremise, [0]⟩ := by
  change producer { closedInput with edges := [] } = ⟨.awaitOpenPremise, [0]⟩
  rw [producer_computes_closure]
  rfl

theorem lying_missing_premise_refused :
    (interpretation 2).check lyingProducer missingPremiseInput = false := by
  apply decide_eq_false
  rw [missing_reference_value]
  intro equal
  cases equal

theorem wrong_seed_refused :
    (interpretation 2).check wrongSeedProducer missingPremiseInput = false := by
  apply decide_eq_false
  rw [wrong_seed_output, missing_reference_value]
  intro equal
  cases equal

theorem omitted_candidate_refused :
    (interpretation 2).check omittedCandidateProducer closedInput = false := by
  apply decide_eq_false
  rw [omitted_candidate_output, closed_reference_value]
  intro equal
  cases equal

theorem checked_closed_fact :
    (semantics 2).claim closedInput (producer closedInput) :=
  checked_rcc_producer_fact closedInput closed_control_accepted

#print axioms producer_computes_closure
#print axioms checkProducer_accepts
#print axioms binding
#print axioms checked_rcc_producer_fact
#print axioms checked_closed_fact
#print axioms lying_missing_premise_refused
#print axioms wrong_seed_refused
#print axioms omitted_candidate_refused

end MSTNF.Instances.RCCObligation
