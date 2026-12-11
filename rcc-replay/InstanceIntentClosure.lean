import MSTNF.Layers.Instances.Interpretation
import MSTNF.Layers.Instances.Cutoff
import RCC.IntentSnapshotBinding

/-! The generic instance theory fixes its clauses independently of the proof
packet. Project mappings, producer proofs and row-level adoption evidence
are premises supplied by each project. -/

namespace MSTNF.InstanceIntentClosure

open MSTNecessityExecModelMWE NfCompose.GraphLayer
open NfCompose NfCompose.Observation
open Round2.Weighted Round2.Layer2
open Round2.Layer2.FixedPointExecModel (Request)
open MSTNF.Instances MSTNF.Instances.Cutoff
open MSTNF.Boolean.TraceSubscriptions
open Residua.RCC Residua.RCC.FacetSnapshot Residua.RCC.IntentSnapshotBinding

inductive Clause where
  | registration | reduction | source | conformance | composition | trace | refusal
  deriving DecidableEq

def Clause.statement : Clause → Prop
  | .registration =>
      (∀ {M : ExecModel} {n : Nat} {V A : Type} (reg : Registration M n V A)
        (problem : Problem M n V) (reason : RegistrationRefusal),
        reg.admit problem = .error reason ↔ reg.Refutes problem reason) ∧
      (∀ {M : ExecModel} {n : Nat} {V A : Type} (reg : Registration M n V A)
        (problem : Problem M n V) (fuel : Nat),
        reg.Meaning problem fuel (reg.evaluate problem fuel)) ∧
      (∀ {M : ExecModel} {n : Nat} {V A : Type} (reg : Registration M n V A)
        (problem : Problem M n V) (bound fuel : Nat),
        reg.admit problem = .ok (.bounded bound) → bound ≤ fuel →
        ∃ answer, reg.evaluate problem fuel = .ok answer)
  | .reduction =>
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type} [DecidableEq M.Class]
        (I : Interpretation M n Input Kind V A Obs) (input : Input),
        I.LowerMeaning input (I.run input)) ∧
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type}
        (I : Interpretation M n Input Kind V A Obs) (input : Input) (edge : WitnessedRule M n),
        (edge ∈ (I.carrier input).edges ↔ edge ∈ (I.carrier input).candidates ∧
          (I.carrier input).admissionCauses edge = []) ∧
        ∀ cause, cause ∈ (I.carrier input).admissionCauses edge ↔
          (I.carrier input).refutesAdmission edge cause) ∧
      (∀ {M : ExecModel} {n k : Nat} (weight : EdgeWeight M (ProvRows k))
        (input : GraphEvaluationInput M n (ProvRows k)),
        let request := (GraphProvenanceEvaluation.key weight input).request
        (⟨rowsWeights request.rules, rowsDenote ∘ request.seed, request.rounds⟩ : Request n (Prov k)) =
          denotedRequest weight rowsDenote input)
  | .source =>
      ∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type} [DecidableEq M.Class]
        (I : Interpretation M n Input Kind V A Obs) (S : Semantics M n Input Kind A Obs),
        Binding I S → ∀ input, SourceMeaning I S input
  | .conformance =>
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type}
        [DecidableEq M.Class] [DecidableEq Obs]
        (I : Interpretation M n Input Kind V A Obs) (producer : Input → Obs) (input : Input),
        I.check producer input = true ↔ producer input = I.reference input) ∧
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type} [DecidableEq M.Class]
        (I : Interpretation M n Input Kind V A Obs) (S : Semantics M n Input Kind A Obs),
        Binding I S → ∀ (producer : Input → Obs) (input : Input),
        producer input = I.reference input → S.claim input (producer input)) ∧
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type}
        [DecidableEq M.Class] [DecidableEq Obs]
        (I : Interpretation M n Input Kind V A Obs) (S : Semantics M n Input Kind A Obs),
        Binding I S → ∀ (producer : Input → Obs) (input : Input),
        I.check producer input = true → S.claim input (producer input)) ∧
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type} [DecidableEq M.Class]
        (I : Interpretation M n Input Kind V A Obs) (eligible : Input → Bool)
        (maintain : Input → Obs),
        (∀ input, eligible input = true → maintain input = I.reference input) →
        ∀ input, I.maintainOrEvaluate eligible maintain input = I.reference input)
  | .composition =>
      (∀ {Context A B C : Type} (first : Context → A → B) (second : Context → B → C)
        (context : Context) (source : Projection A) (middle : Projection B)
        (endpoint : Projection C), Compatible (first context) middle source →
        Compatible (second context) endpoint middle → ∀ oldInput newInput,
        source.read oldInput = source.read newInput →
        endpoint.read (second context (first context oldInput)) =
          endpoint.read (second context (first context newInput))) ∧
      (∀ {M N : ExecModel} {n m : Nat} {Input Kind V A Obs Kind' V' A' Obs' : Type}
        [DecidableEq M.Class] [DecidableEq N.Class]
        (I : Interpretation M n Input Kind V A Obs) (S : Semantics M n Input Kind A Obs),
        Binding I S →
        ∀ (J : Interpretation N m Obs Kind' V' A' Obs') (T : Semantics N m Obs Kind' A' Obs'),
        Binding J T → ∀ (first : Input → Obs) (second : Obs → Obs') (input : Input),
        first input = I.reference input → second (first input) = J.reference (first input) →
        second (first input) = J.reference (I.reference input) ∧
          S.claim input (first input) ∧ T.claim (I.reference input) (second (first input)))
  | .trace =>
      ∀ {Context A B C Reader Key Resource : Type} [DecidableEq Reader] [DecidableEq Key]
        (lookup : Context → Key → Resource) (first : Context → A → ReadProgram Key Resource B)
        (second : Context → B → ReadProgram Key Resource C)
        (context : Context) (source : Projection A) (middle : Projection B)
        (endpoint : Projection C),
        Compatible (fun input => (ReadProgram.run (lookup context) (first context input)).outcome)
          middle source →
        Compatible (fun input => (ReadProgram.run (lookup context) (second context input)).outcome)
          endpoint middle →
        ∀ oldInput newInput, source.read oldInput = source.read newInput →
        ∀ (cache : Readers Reader Key endpoint.View) (reader : Reader),
        cache.value reader = endpoint.read (executePair lookup first second context oldInput).outcome →
        let fresh := executePair lookup first second context newInput
        let updated := cache.rerun reader (endpoint.read fresh.outcome) fresh.trace
        endpoint.read fresh.outcome = cache.value reader ∧
          updated.value reader = cache.value reader ∧
          updated.index.trace reader = fresh.trace ∧
          ∀ key, updated.index.reverse key reader = true ↔
            ReadProgram.Reads (lookup context) key (first context newInput) ∨
            ReadProgram.Reads (lookup context) key
              (second context (ReadProgram.run (lookup context) (first context newInput)).outcome)
  | .refusal =>
      (∀ {V E L : Type} (p : Projection V),
        Coarser (outcomeStatus (V := V) (E := E) (L := L)) (liftRuntime p)) ∧
      (∀ {V E L : Type} (p : Projection (RuntimeOutcome V E L)),
        Coarser outcomeStatus p → ∀ e f : E,
        p.read (.refused e) = p.read (.refused f) ↔ e = f) ∧
      (∀ {V E L : Type} (p : Projection (RuntimeOutcome V E L)),
        Coarser outcomeStatus p → ∀ (refusal : E) (recovered : V),
        p.read (.refused refusal) ≠ p.read (.value recovered)) ∧
      (∀ {M : ExecModel} {n : Nat} {V : Type} (view : Projection (Result M n V)),
        Coarser Result.statusProjection (Result.withStatus view)) ∧
      (∀ {M : ExecModel} {n : Nat} {V : Type} (view : Projection (Result M n V)),
        Coarser Result.statusProjection view → ∀ {old current : Result M n V},
        Result.status old ≠ Result.status current → view.read old ≠ view.read current) ∧
      (∀ {M : ExecModel} {n : Nat} {Input Kind V A Obs : Type} [DecidableEq M.Class]
        (I : Interpretation M n Input Kind V A Obs) (input : Input) {result : Result M n V},
        I.LowerMeaning input result → result.status = (I.run input).status)

theorem statement_proved (clause : Clause) : clause.statement := by
  cases clause with
  | registration => exact ⟨@Registration.refusal_iff, @Registration.evaluation_sound,
      @Registration.adequate_fuel_accepts⟩
  | reduction => exact ⟨fun I => I.reduction_sound, @Interpretation.admission_report,
      @provenance_denotedRequest⟩
  | source =>
      intro M n Input Kind V A Obs inst I S binding input
      exact binding.sourceMeaning I S input
  | conformance => exact ⟨fun I => I.check_iff,
      fun I S binding => binding.producer_fact I S,
      fun I S binding => binding.checked_producer_fact I S,
      fun I => I.maintenance_refines_reference⟩
  | composition => exact ⟨@endpoint_agreement,
      fun I S binding => binding.producer_facts_compose I S⟩
  | trace => exact @endpoint_cutoff_refreshes_executed_trace
  | refusal => exact ⟨@lifted_projection_preserves_status, @named_refusal_agreement_iff,
      @refusal_recovery_changes_observation, @Result.withStatus_preserves_status,
      @Result.status_change_is_observable, fun I => I.lowerMeaning_status⟩

def Theory : Prop := ∀ clause : Clause, clause.statement

def mandatoryGoals : List Clause :=
  [.registration, .reduction, .source, .conformance, .composition, .trace, .refusal]

theorem all_clauses_mandatory (clause : Clause) : clause ∈ mandatoryGoals := by
  cases clause <;> decide

private def contract (clause : Clause) : GoalContract where
  History := Unit
  Certificate := Option (PLift clause.statement)
  lawful := fun _ => True
  claim := fun _ => clause.statement
  verify := fun _ certificate => certificate.isSome
  mutantVerify := fun _ _ => true

private def adequacy (clause : Clause) : GoalAdequacy (contract clause) :=
  .mutantDivergence () none True.intro (fun _ _ => statement_proved clause) rfl rfl

private def profile : IntentProfile where
  Goal := Clause
  contract := contract
  mandatoryGoals := mandatoryGoals
  criticalGoals := [.conformance, .trace]
  adequacy := adequacy
  policy := .requireLoadBearing

inductive Intent where
  | genericLayer3

def registry : IntentRegistryKernel Intent Intent where
  IntentSpec := Intent
  profile := fun _ => profile
  currentSpec := id
  addressOf := id
  registeredAddress := id
  registryExact := fun _ => rfl
  addressInjective := fun equal => equal

def observation : IntentObservationKernel Intent Intent Intent registry where
  observe := fun _ _ _ => ()
  verifySound := by
    intro _ _ goal certificate accepted
    change Option (PLift goal.statement) at certificate
    cases certificate with
    | none => cases accepted
    | some proof => exact proof.down

theorem coverage : IntentCoverageContract registry observation (fun _ _ => Theory) where
  mandatoryClaimsSuffice _ _ established clause := established clause (all_clauses_mandatory clause)

private def theorySeal : SnapshotSeal Intent Unit Unit Intent Unit Unit Unit Unit where
  IsSealed coordinates := coordinates.addressRegistry = coordinates.epoch

def snapshot : SealedSnapshot theorySeal :=
  ⟨⟨.genericLayer3, (), (), .genericLayer3, (), (), (), ()⟩, rfl⟩

private def projection : CarrierProjection Intent Intent Unit Unit Intent Unit Unit Unit Unit where
  epoch := id
  historyHead := fun _ => ()
  assumptionRoot := fun _ => ()
  addressRegistry := id
  sourceWindow := fun _ => ()
  failureModel := fun _ => ()
  proposalWindow := fun _ => ()
  implementationBundle := fun _ => ()

def carrier : SnapshotCarrier projection snapshot :=
  ⟨.genericLayer3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev Packet := DerivedIntentClosureAt registry observation snapshot carrier

theorem closed_implies_theory (closed : Packet) : Theory :=
  DerivedIntentClosureAt.intentSatisfied coverage closed

theorem mandatory_certificate_cannot_be_withheld (closed : Packet) (clause : Clause) :
    closed.certificate clause ≠ none := by
  have accepted := closed.accepted clause (all_clauses_mandatory clause)
  change (closed.certificate clause).isSome = true at accepted
  intro withheld
  rw [withheld] at accepted
  cases accepted

theorem withheld_certificate_refused (clause : Clause) : (contract clause).verify () none = false :=
  rfl

private theorem conformance_is_load_bearing :
    (adequacy .conformance).evidence.IsLoadBearing := by
  intro impossible
  cases impossible

private def packetOfTheory (proved : Theory) : Packet where
  epochBinding := ⟨by
    intro first second same
    change first.coordinates.addressRegistry = second.coordinates.addressRegistry
    exact first.sealed.trans (same.trans second.sealed.symm)⟩
  observedSnapshot := snapshot
  snapshotBound := rfl
  requireLoadBearing := rfl
  closureAdequate :=
    ⟨Or.inr ⟨.conformance, all_clauses_mandatory .conformance, conformance_is_load_bearing⟩,
      ⟨.conformance, by change Clause.conformance ∈ ([.conformance, .trace] : List Clause); decide,
        conformance_is_load_bearing⟩⟩
  certificate := fun clause => some ⟨proved clause⟩
  accepted := fun _ _ => rfl

theorem closure_iff_theory : Nonempty Packet ↔ Theory :=
  ⟨fun ⟨closed⟩ => closed_implies_theory closed, fun proved => ⟨packetOfTheory proved⟩⟩

def packet : Packet := packetOfTheory statement_proved

theorem generic_instance_theory_closed : Theory := closed_implies_theory packet

end MSTNF.InstanceIntentClosure
