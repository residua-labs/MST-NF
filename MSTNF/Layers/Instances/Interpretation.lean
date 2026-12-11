import MSTNF.Layers.Graph.GraphConstructionExecModel
import MSTNF.Layers.Instances.Algebra
import MSTNF.algorithms.MSTNFObservationRuntimeMWE

/-! A registered instance reduces a source input to the shared witnessed
graph and checked least-fixed-point evaluator. The instance supplies the
meaning of these inputs and of its producer's declared observation. -/

namespace MSTNF.Instances

open MSTNecessityExecModelMWE NfCompose.GraphLayer
open Round2.Weighted Round2.Layer2.FixedPointExecModel

variable {M : ExecModel} {n : Nat} {Input Kind V A Observation : Type}

inductive RegistrationRefusal where
  | unsupportedClass
  | outsideRegisteredDomain
  | missingStabilityEvidence
  deriving DecidableEq
/-- The registered problem retains the exact witnessed graph and seed. Fuel is
    supplied only when the problem is evaluated. -/
structure Problem (M : ExecModel) (n : Nat) (V : Type) where
  graph : LogicalCarrier M n
  seed : M.Class → V

def Problem.atRound (problem : Problem M n V) (rounds : Nat) : GraphEvaluationInput M n V :=
  ⟨problem.graph, problem.seed, rounds⟩

def Problem.denotation (problem : Problem M n V) (algebra : Algebra M n V A) (rounds : Nat) :
    Request n A :=
  denotedRequest algebra.weight algebra.denote (problem.atRound rounds)

inductive StabilityEvidence where
  | bounded (rounds : Nat)
  | unstable

/-- The class and weight checks are independent of fuel. A registration
    supplies a stable round or evidence that no finite round is stable. -/
structure Registration (M : ExecModel) (n : Nat) (V A : Type) where
  algebra : Algebra M n V A
  classSupported : Problem M n V → Bool
  inDomain : Problem M n V → Bool
  stability : Problem M n V → Option StabilityEvidence
  evidence_sound : ∀ problem evidence, classSupported problem = true → inDomain problem = true →
    stability problem = some evidence →
    match evidence with
    | .bounded bound => StableAt algebra.semiring (problem.denotation algebra bound)
    | .unstable => ∀ rounds, ¬ StableAt algebra.semiring (problem.denotation algebra rounds)

inductive EvaluationRefusal where
  | registration (reason : RegistrationRefusal)
  | fuelExhausted (rounds : Nat)
  | witnessedInstability
  deriving DecidableEq

namespace Registration

variable (reg : Registration M n V A) (problem : Problem M n V)

def admit : Except RegistrationRefusal StabilityEvidence :=
  if reg.classSupported problem then
    if reg.inDomain problem then
      match reg.stability problem with
      | none => .error .missingStabilityEvidence
      | some evidence => .ok evidence
    else .error .outsideRegisteredDomain
  else .error .unsupportedClass

def Refutes : RegistrationRefusal → Prop
  | .unsupportedClass => reg.classSupported problem = false
  | .outsideRegisteredDomain => reg.classSupported problem = true ∧ reg.inDomain problem = false
  | .missingStabilityEvidence => reg.classSupported problem = true ∧ reg.inDomain problem = true ∧
    reg.stability problem = none

theorem refusal_iff (reason : RegistrationRefusal) :
    reg.admit problem = .error reason ↔ reg.Refutes problem reason := by
  cases supported : reg.classSupported problem <;> cases inside : reg.inDomain problem <;>
    cases evidence : reg.stability problem <;> cases reason <;>
    simp [admit, Refutes, supported, inside, evidence]

private theorem admitted_evidence (evidence : StabilityEvidence)
    (registered : reg.admit problem = .ok evidence) :
    match evidence with
    | .bounded bound => StableAt reg.algebra.semiring (problem.denotation reg.algebra bound)
    | .unstable => ∀ rounds, ¬ StableAt reg.algebra.semiring (problem.denotation reg.algebra rounds) := by
  have accepted : reg.classSupported problem = true ∧ reg.inDomain problem = true ∧
      reg.stability problem = some evidence := by
    cases supported : reg.classSupported problem <;> cases inside : reg.inDomain problem <;>
      cases evidenceFound : reg.stability problem <;> simp_all [admit]
  cases evidence <;> exact reg.evidence_sound problem _ accepted.1 accepted.2.1 accepted.2.2

theorem stableFrom (bound : Nat) (registered : reg.admit problem = .ok (.bounded bound))
    (fuel : Nat) (enough : bound ≤ fuel) :
    StableAt reg.algebra.semiring (problem.denotation reg.algebra fuel) := by
  have atBound := reg.admitted_evidence problem (.bounded bound) registered
  let R := reg.algebra.semiring
  let r := problem.denotation reg.algebra bound
  let step := wStep R r.rules r.seed
  change step (wNaive R r.rules r.seed bound) = wNaive R r.rules r.seed bound at atBound
  change step (wNaive R r.rules r.seed fuel) = wNaive R r.rules r.seed fuel
  have same : wNaive R r.rules r.seed fuel = wNaive R r.rules r.seed bound :=
    Round2.stable_after step (fun _ => R.zero) bound fuel atBound enough
  rw [same]
  exact atBound

def evaluate (fuel : Nat) : Except EvaluationRefusal (Fin n → V) :=
  match reg.admit problem with
  | .error reason => .error (.registration reason)
  | .ok .unstable => .error .witnessedInstability
  | .ok (.bounded _) =>
    match reg.algebra.check (problem.atRound fuel) with
    | none => .error (.fuelExhausted fuel)
    | some answer => .ok answer

/-- An accepted result identifies a stable requested round and its least fixed
    point. A bounded refusal identifies the failed round of a problem known to
    stabilize. Witnessed instability requires registration and failure at every round. -/
def Meaning (fuel : Nat) : Except EvaluationRefusal (Fin n → V) → Prop
  | .error (.registration reason) => reg.Refutes problem reason
  | .error (.fuelExhausted rounds) =>
    ∃ bound, reg.admit problem = .ok (.bounded bound) ∧ rounds = fuel ∧ rounds < bound ∧
      ¬ StableAt reg.algebra.semiring (problem.denotation reg.algebra fuel)
  | .error .witnessedInstability =>
    reg.admit problem = .ok .unstable ∧
      ∀ rounds, ¬ StableAt reg.algebra.semiring (problem.denotation reg.algebra rounds)
  | .ok answer =>
    (∃ bound, reg.admit problem = .ok (.bounded bound)) ∧
      StableAt reg.algebra.semiring (problem.denotation reg.algebra fuel) ∧
      IsLeast reg.algebra.semiring (problem.denotation reg.algebra fuel) (reg.algebra.denote ∘ answer)

theorem evaluation_sound (fuel : Nat) : reg.Meaning problem fuel (reg.evaluate problem fuel) := by
  unfold evaluate
  cases registered : reg.admit problem with
  | error reason => exact (reg.refusal_iff problem reason).mp registered
  | ok evidence =>
    cases evidence with
    | unstable => exact ⟨registered, reg.admitted_evidence problem .unstable registered⟩
    | bounded bound =>
      cases checked : reg.algebra.check (problem.atRound fuel) with
      | none =>
        have unstable := (reg.algebra.check_refused (problem.atRound fuel)).mp checked
        exact ⟨bound, registered, rfl,
          Nat.lt_of_not_ge (fun enough => unstable (reg.stableFrom problem bound registered fuel enough)),
          unstable⟩
      | some answer =>
        exact ⟨⟨bound, registered⟩, reg.algebra.check_sound (problem.atRound fuel) answer checked⟩

/-- All results satisfying the semantic contract agree on the named outcome
    and, when applicable, the actual exhausted fuel. -/
theorem meaning_status (fuel : Nat) {result : Except EvaluationRefusal (Fin n → V)}
    (meaning : reg.Meaning problem fuel result) :
    result.map (fun _ => ()) = (reg.evaluate problem fuel).map (fun _ => ()) := by
  cases result with
  | error refusal =>
    cases refusal with
    | registration reason =>
      simp [evaluate, (reg.refusal_iff problem reason).mpr meaning]
    | fuelExhausted rounds =>
      obtain ⟨bound, registered, rfl, _, unstable⟩ := meaning
      simp [evaluate, registered, (reg.algebra.check_refused (problem.atRound rounds)).mpr unstable]
    | witnessedInstability =>
      simp [evaluate, meaning.1]
  | ok answer =>
    obtain ⟨⟨bound, registered⟩, stable, _⟩ := meaning
    cases checked : reg.algebra.check (problem.atRound fuel) with
    | none => exact False.elim (((reg.algebra.check_refused (problem.atRound fuel)).mp checked) stable)
    | some answer => simp [evaluate, registered, checked, Except.map]

theorem adequate_fuel_accepts (bound fuel : Nat)
    (registered : reg.admit problem = .ok (.bounded bound)) (enough : bound ≤ fuel) :
    ∃ answer, reg.evaluate problem fuel = .ok answer := by
  have stable := reg.stableFrom problem bound registered fuel enough
  simp only [evaluate, registered]
  cases evaluated : reg.algebra.check (problem.atRound fuel) with
  | none => exact False.elim ((reg.algebra.check_refused (problem.atRound fuel)).mp evaluated stable)
  | some answer => exact ⟨answer, rfl⟩

end Registration

abbrev Result (M : ExecModel) (n : Nat) (V : Type) :=
  Except GraphRefusal (GraphReport M n × Except EvaluationRefusal (Fin n → V))

inductive NamedRefusal where
  | graph (reason : GraphRefusal)
  | registration (reason : RegistrationRefusal)
  | witnessedInstability
  deriving DecidableEq

namespace Result

open NfCompose NfCompose.Observation

private def evaluationStatus : Except EvaluationRefusal Unit → RuntimeOutcome Unit NamedRefusal Nat
  | .error (.registration reason) => .refused (.registration reason)
  | .error (.fuelExhausted rounds) => .limit rounds
  | .error .witnessedInstability => .refused .witnessedInstability
  | .ok () => .value ()

def status : Result M n V → RuntimeOutcome Unit NamedRefusal Nat
  | .error reason => .refused (.graph reason)
  | .ok (_, result) => evaluationStatus (result.map (fun _ => ()))

def statusProjection : Projection (Result M n V) := ⟨_, status⟩

/-- Pair a reader's projection, which may include graph report data, with
    the complete outcome status. -/
def withStatus (view : Projection (Result M n V)) : Projection (Result M n V) :=
  ⟨RuntimeOutcome Unit NamedRefusal Nat × view.View, fun result => (status result, view.read result)⟩

theorem withStatus_preserves_status (view : Projection (Result M n V)) :
    Coarser statusProjection (withStatus view) :=
  fun _ _ same => congrArg Prod.fst same

theorem status_change_is_observable (view : Projection (Result M n V))
    (preserves : Coarser statusProjection view) {old current : Result M n V}
    (changed : status old ≠ status current) : view.read old ≠ view.read current :=
  fun same => changed (preserves _ _ same)

end Result

/-- The project declares the classification of logical nodes, its named
    checker on ordered edge keys, the registered algorithm and the public
    projection of all outcomes of the shared evaluation. -/
structure Interpretation (M : ExecModel) (n : Nat) (Input Kind V A Observation : Type) where
  profile : hasMSTNFProfile M
  graph : Input → GraphInput M n
  kind : M.Class → Kind
  edgeCheck : Input → GraphEdgeKey M → Bool
  registration : Registration M n V A
  seed : Input → M.Class → V
  rounds : Input → Nat
  observe : Input → Result M n V → Observation

namespace Interpretation

variable (I : Interpretation M n Input Kind V A Observation)

def carrier (input : Input) : Carrier M n :=
  (I.graph input).carrier (I.edgeCheck input)

def problem [DecidableEq M.Class] (input : Input)
    (admitted : (I.graph input).key.admissible = true) : Problem M n V :=
  ⟨(I.graph input).logicalCarrier (I.edgeCheck input) admitted, I.seed input⟩

def run [DecidableEq M.Class] (input : Input) : Result M n V :=
  if admitted : (I.graph input).key.admissible = true then
    .ok ((I.graph input).rawReport (I.edgeCheck input),
      I.registration.evaluate (I.problem input admitted) (I.rounds input))
  else
    .error .duplicateLogicalNode

def LowerMeaning [DecidableEq M.Class] (input : Input) : Result M n V → Prop
  | .error .duplicateLogicalNode => ¬ (I.graph input).key.validPorts
  | .ok (report, result) =>
    ∃ admitted : (I.graph input).key.admissible = true,
      report = (I.graph input).key.report (I.edgeCheck input) ∧
      I.registration.Meaning (I.problem input admitted) (I.rounds input) result

theorem reduction_sound [DecidableEq M.Class] (input : Input) :
    I.LowerMeaning input (I.run input) := by
  unfold run
  split
  next admitted =>
    exact ⟨admitted, (I.graph input).rawReport_eq (I.edgeCheck input),
      I.registration.evaluation_sound (I.problem input admitted) (I.rounds input)⟩
  next denied =>
    exact fun valid => denied (by
      simpa only [GraphKey.admissible, GraphKey.validPorts, decide_eq_true_eq] using valid)

theorem lowerMeaning_status [DecidableEq M.Class] (input : Input) {result : Result M n V}
    (meaning : I.LowerMeaning input result) : result.status = (I.run input).status := by
  cases result with
  | error reason =>
    cases reason
    have denied : (I.graph input).key.admissible ≠ true := by
      simpa only [LowerMeaning, GraphKey.admissible, GraphKey.validPorts, ne_eq, decide_eq_true_eq]
        using meaning
    simp [run, denied]
  | ok pair =>
    obtain ⟨report, evaluation⟩ := pair
    obtain ⟨admitted, _, valid⟩ := meaning
    rw [run, dif_pos admitted]
    exact congrArg Result.evaluationStatus
      (I.registration.meaning_status (I.problem input admitted) (I.rounds input) valid)

/-- The source checker keeps every applicable cause and identifies exactly
    which candidate occurrences survive graph construction. -/
theorem admission_report (input : Input) (edge : WitnessedRule M n) :
    (edge ∈ (I.carrier input).edges ↔
      edge ∈ (I.carrier input).candidates ∧ (I.carrier input).admissionCauses edge = []) ∧
    ∀ cause, cause ∈ (I.carrier input).admissionCauses edge ↔
      (I.carrier input).refutesAdmission edge cause :=
  ⟨mem_edges_iff_admissionCauses_eq_nil (I.carrier input) I.profile edge,
    mem_admissionCauses_iff (I.carrier input) edge⟩

end Interpretation

abbrev SourceEdge (M : ExecModel) (n : Nat) := Round2.Hypergraph.Edge n × GraphEdgeKey M

/-- The project specifies its source census, semantic request and claim about
    the producer's observation. The census retains positional premises and
    the full logical key of every occurrence, including its witness or origin.
    The request retains the ordered weighted rules and the complete seed. -/
structure Semantics (M : ExecModel) (n : Nat) (Input Kind A Observation : Type) where
  ports : Input → Fin n → Kind × M.Class
  candidates : Input → List (SourceEdge M n)
  observations : Input → List (SourceEdge M n)
  certified : Input → SourceEdge M n → Prop
  request : Input → Nat → Request n A
  classSupported : Input → Prop
  inDomain : Input → Prop
  claim : Input → Observation → Prop

variable (I : Interpretation M n Input Kind V A Observation)
variable (S : Semantics M n Input Kind A Observation)

def Interpretation.port (input : Input) (i : Fin n) : Kind × M.Class :=
  let node := (I.carrier input).nodeQ i
  (I.kind node, node)

def Interpretation.candidates (input : Input) : List (SourceEdge M n) :=
  let graph := I.carrier input
  graph.candidates.map (fun edge => (edge.rule.edge, graph.edgeQ edge))

def Interpretation.observations (input : Input) : List (SourceEdge M n) :=
  let graph := I.carrier input
  graph.observed.map (fun arc => (arc.edge, graph.observedArcQ arc))

/-- Meaning of the actual input and of each occurrence in its interpreted
    graph. Observation of topology and checker admission have separate
    obligations. -/
structure SourceMeaning [DecidableEq M.Class] (input : Input) : Prop where
  ports : ∀ i, I.port input i = S.ports input i
  candidates : I.candidates input = S.candidates input
  observed : I.observations input = S.observations input
  admitted : ∀ e ∈ (I.carrier input).candidates,
    e ∈ (I.carrier input).edges ↔
      S.certified input (e.rule.edge, (I.carrier input).edgeQ e) ∧
        M.admissible ((I.carrier input).headQ e) = true ∧
        M.admissible ((I.carrier input).witnessQ e) = true
  request : ∀ admitted rounds,
    (I.problem input admitted).denotation I.registration.algebra rounds = S.request input rounds
  classSupported : ∀ admitted, I.registration.classSupported (I.problem input admitted) = true
    ↔ S.classSupported input
  inDomain : ∀ admitted, I.registration.inDomain (I.problem input admitted) = true
    ↔ S.inDomain input

/-- The project's proof attaches the actual decoder, checker and observation
    to its source semantics, regardless of the producer's implementation. -/
structure Binding [DecidableEq M.Class] : Prop where
  ports : ∀ input i, I.port input i = S.ports input i
  candidates : ∀ input, I.candidates input = S.candidates input
  observed : ∀ input, I.observations input = S.observations input
  checker : ∀ input, ∀ e ∈ (I.carrier input).candidates,
    I.edgeCheck input ((I.carrier input).edgeQ e) = true ↔
      S.certified input (e.rule.edge, (I.carrier input).edgeQ e)
  request : ∀ input admitted rounds,
    (I.problem input admitted).denotation I.registration.algebra rounds = S.request input rounds
  classSupported : ∀ input admitted, I.registration.classSupported (I.problem input admitted) = true
    ↔ S.classSupported input
  inDomain : ∀ input admitted, I.registration.inDomain (I.problem input admitted) = true
    ↔ S.inDomain input
  observation : ∀ input result, SourceMeaning I S input → I.LowerMeaning input result →
    S.claim input (I.observe input result)

theorem Binding.sourceMeaning [DecidableEq M.Class] (binding : Binding I S) (input : Input) :
    SourceMeaning I S input := by
  refine ⟨binding.ports input, binding.candidates input, binding.observed input, ?_,
    binding.request input, binding.classSupported input, binding.inDomain input⟩
  intro edge candidate
  have checker := binding.checker input edge candidate
  change (I.carrier input).check edge = true ↔ _ at checker
  simp only [Carrier.edges, List.mem_filter, Carrier.admitted, Bool.and_eq_true,
    candidate, true_and, checker, and_assoc]

variable [DecidableEq M.Class]

def Interpretation.reference (input : Input) : Observation :=
  I.observe input (I.run input)

/-- Each project runs the conformance check against its actual producer for
    the same input. Only the consumer's declared observation is compared. -/
def Interpretation.check [DecidableEq Observation]
    (producer : Input → Observation) (input : Input) : Bool :=
  decide (producer input = I.reference input)

theorem Interpretation.check_iff [DecidableEq Observation]
    (producer : Input → Observation) (input : Input) :
    I.check producer input = true ↔ producer input = I.reference input := by
  simp only [check, decide_eq_true_eq]

/-- The project may register a maintained result on the inputs where its
    maintenance proof applies, using the fresh evaluator elsewhere. -/
def Interpretation.maintainOrEvaluate (eligible : Input → Bool)
    (maintain : Input → Observation) (input : Input) : Observation :=
  if eligible input then maintain input else I.reference input

theorem Interpretation.maintenance_refines_reference (eligible : Input → Bool)
    (maintain : Input → Observation)
    (sound : ∀ input, eligible input = true → maintain input = I.reference input) (input : Input) :
    I.maintainOrEvaluate eligible maintain input = I.reference input := by
  cases accepted : eligible input with
  | false => simp [maintainOrEvaluate, accepted]
  | true => simpa [maintainOrEvaluate, accepted] using sound input accepted

/-- This form supports a theorem or certificate giving same-input agreement. -/
theorem Binding.producer_fact (binding : Binding I S)
    (producer : Input → Observation) (input : Input)
    (agreement : producer input = I.reference input) :
    S.claim input (producer input) := by
  rw [agreement]
  exact binding.observation input (I.run input) (binding.sourceMeaning I S input)
    (I.reduction_sound input)

theorem Binding.checked_producer_fact [DecidableEq Observation]
    (binding : Binding I S) (producer : Input → Observation) (input : Input)
    (accepted : I.check producer input = true) : S.claim input (producer input) :=
  binding.producer_fact I S producer input ((I.check_iff producer input).mp accepted)

/-- Each producer agrees on the input it actually received. The second fact
    then holds at the output of the first checked interpretation. -/
theorem Binding.producer_facts_compose {N : ExecModel} {m : Nat} {Kind' V' A' Obs' : Type}
    [DecidableEq N.Class] (binding : Binding I S)
    (J : Interpretation N m Observation Kind' V' A' Obs')
    (T : Semantics N m Observation Kind' A' Obs') (next : Binding J T)
    (first : Input → Observation) (second : Observation → Obs') (input : Input)
    (first_agrees : first input = I.reference input)
    (second_agrees : second (first input) = J.reference (first input)) :
    second (first input) = J.reference (I.reference input) ∧
      S.claim input (first input) ∧ T.claim (I.reference input) (second (first input)) := by
  have firstFact := binding.producer_fact I S first input first_agrees
  have secondFact := next.producer_fact J T second (first input) second_agrees
  exact ⟨second_agrees.trans (congrArg J.reference first_agrees), firstFact,
    first_agrees ▸ secondFact⟩

end MSTNF.Instances
