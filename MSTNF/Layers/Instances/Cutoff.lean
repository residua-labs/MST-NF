import MSTNF.algorithms.MSTNFObservationHopMWE
import MSTNF.algorithms.MSTNFObservationRuntimeMWE
import MSTNF.Layers.Boolean.TraceSubscriptions

/-! Cross-instance value cutoff uses the declared observations of the actual
arrows at one fixed caller context. A completed reevaluation independently
replaces its entire read trace (MSTNF-LAYERS-0 §5.3 and §11.5 item 11). -/

namespace MSTNF.Instances.Cutoff

open NfCompose NfCompose.Observation
open MSTNF.Boolean.TraceSubscriptions

/-- Both instances are evaluated at the same caller context for the old and
new source outcomes. Compatibility is required of the supplied arrows. -/
theorem endpoint_agreement {Context A B C : Type}
    (first : Context → A → B) (second : Context → B → C) (context : Context)
    (source : Projection A) (middle : Projection B) (endpoint : Projection C)
    (firstCompatible : Compatible (first context) middle source)
    (secondCompatible : Compatible (second context) endpoint middle)
    (oldInput newInput : A) (agreement : source.read oldInput = source.read newInput) :
    endpoint.read (second context (first context oldInput)) =
      endpoint.read (second context (first context newInput)) :=
  infoCompatible_comp (second context) (first context)
    (classOf endpoint) (classOf middle) (classOf source)
    ((infoCompatible_classOf _ _ _).mpr secondCompatible)
    ((infoCompatible_classOf _ _ _).mpr firstCompatible) oldInput newInput agreement

/-- The value and trace returned together by one completed reader execution. -/
structure CompletedRun (Outcome Key : Type) where
  outcome : Outcome
  trace : List Key

/-- A terminating read program. A read chooses its continuation using the
resource returned by the fixed caller context. -/
inductive ReadProgram (Key Resource Outcome : Type) where
  | done (outcome : Outcome)
  | read (key : Key) (next : Resource → ReadProgram Key Resource Outcome)

namespace ReadProgram

def run (lookup : Key → Resource) : ReadProgram Key Resource Outcome → CompletedRun Outcome Key
  | .done outcome => ⟨outcome, []⟩
  | .read key next =>
    let rest := run lookup (next (lookup key))
    ⟨rest.outcome, key :: rest.trace⟩

/-- A key occurs as an executed read, either at the current step or along the
continuation selected by the actual lookup result. -/
inductive Reads (lookup : Key → Resource) (key : Key) : ReadProgram Key Resource Outcome → Prop where
  | here (next : Resource → ReadProgram Key Resource Outcome) : Reads lookup key (.read key next)
  | later (current : Key) (next : Resource → ReadProgram Key Resource Outcome) :
      Reads lookup key (next (lookup current)) → Reads lookup key (.read current next)

theorem mem_run_trace_iff (lookup : Key → Resource) (program : ReadProgram Key Resource Outcome)
    (key : Key) : key ∈ (run lookup program).trace ↔ Reads lookup key program := by
  induction program with
  | done outcome =>
    constructor
    · simp [run]
    · intro h
      cases h
  | read current next ih =>
    change key ∈ current :: (run lookup (next (lookup current))).trace ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (rfl | later)
      · exact .here next
      · exact .later current next later
    · intro h
      cases h with
      | here => exact Or.inl rfl
      | later _ _ h => exact Or.inr h

end ReadProgram

/-- The second execution starts from the first outcome, and the pair's trace
records both executions in order, including repeated reads. -/
def executePair {Context A B C Key Resource : Type} (lookup : Context → Key → Resource)
    (first : Context → A → ReadProgram Key Resource B)
    (second : Context → B → ReadProgram Key Resource C)
    (context : Context) (input : A) : CompletedRun C Key :=
  let firstRun := ReadProgram.run (lookup context) (first context input)
  let secondRun := ReadProgram.run (lookup context) (second context firstRun.outcome)
  ⟨secondRun.outcome, firstRun.trace ++ secondRun.trace⟩

theorem mem_executePair_trace_iff {Context A B C Key Resource : Type}
    (lookup : Context → Key → Resource) (first : Context → A → ReadProgram Key Resource B)
    (second : Context → B → ReadProgram Key Resource C) (context : Context) (input : A) (key : Key) :
    key ∈ (executePair lookup first second context input).trace ↔
      ReadProgram.Reads (lookup context) key (first context input) ∨
      ReadProgram.Reads (lookup context) key
        (second context (ReadProgram.run (lookup context) (first context input)).outcome) := by
  simp only [executePair, List.mem_append, ReadProgram.mem_run_trace_iff]

/-- Source agreement licenses endpoint value cutoff against a cache bound to
the old pair's executed outcome. The new pair's ordered trace is installed,
and its reverse subscriptions match the actual reads of both fresh hops. -/
theorem endpoint_cutoff_refreshes_executed_trace {Context A B C Reader Key Resource : Type}
    [DecidableEq Reader] [DecidableEq Key]
    (lookup : Context → Key → Resource) (first : Context → A → ReadProgram Key Resource B)
    (second : Context → B → ReadProgram Key Resource C)
    (context : Context) (source : Projection A) (middle : Projection B)
    (endpoint : Projection C)
    (firstCompatible : Compatible
      (fun input => (ReadProgram.run (lookup context) (first context input)).outcome) middle source)
    (secondCompatible : Compatible
      (fun input => (ReadProgram.run (lookup context) (second context input)).outcome) endpoint middle)
    (oldInput newInput : A) (agreement : source.read oldInput = source.read newInput)
    (cache : Readers Reader Key endpoint.View) (reader : Reader)
    (cached : cache.value reader = endpoint.read (executePair lookup first second context oldInput).outcome) :
    let fresh := executePair lookup first second context newInput
    let updated := cache.rerun reader (endpoint.read fresh.outcome) fresh.trace
    endpoint.read fresh.outcome = cache.value reader ∧
      updated.value reader = cache.value reader ∧
      updated.index.trace reader = fresh.trace ∧
      ∀ key, updated.index.reverse key reader = true ↔
        ReadProgram.Reads (lookup context) key (first context newInput) ∨
        ReadProgram.Reads (lookup context) key
          (second context (ReadProgram.run (lookup context) (first context newInput)).outcome) := by
  let fresh := executePair lookup first second context newInput
  have projected := endpoint_agreement
    (fun ctx input => (ReadProgram.run (lookup ctx) (first ctx input)).outcome)
    (fun ctx input => (ReadProgram.run (lookup ctx) (second ctx input)).outcome)
    context source middle endpoint firstCompatible secondCompatible oldInput newInput agreement
  have cutoff : endpoint.read fresh.outcome = cache.value reader := (cached.trans projected).symm
  refine ⟨cutoff, ?_, ?_, ?_⟩
  · change (cache.rerun reader (endpoint.read fresh.outcome) fresh.trace).value reader = _
    simp [Readers.rerun, cutoff]
  · change (cache.rerun reader (endpoint.read fresh.outcome) fresh.trace).index.trace reader = _
    simp [Readers.rerun, Index.replace]
  · intro key
    change (cache.rerun reader (endpoint.read fresh.outcome) fresh.trace).index.reverse key reader =
      true ↔ _
    rw [cutoff, (cache.equal_value_refreshes_trace reader fresh.trace key).2, decide_eq_true_eq]
    exact mem_executePair_trace_iff lookup first second context newInput key

/-- Observe the runtime outcome tag, with exact refusal and limit payloads. -/
def outcomeStatus {V E L : Type} : Projection (RuntimeOutcome V E L) :=
  liftRuntime ⟨Unit, fun _ => ()⟩

theorem lifted_projection_preserves_status {V E L : Type} (p : Projection V) :
    Coarser (outcomeStatus (V := V) (E := E) (L := L)) (liftRuntime p) :=
  liftRuntime_mono (fun _ _ _ => rfl)

/-- A projection that determines the status distinguishes exact refusal names. -/
theorem named_refusal_agreement_iff {V E L : Type} (p : Projection (RuntimeOutcome V E L))
    (preservesStatus : Coarser outcomeStatus p) (e f : E) :
    p.read (.refused e) = p.read (.refused f) ↔ e = f := by
  constructor
  · intro h
    exact (liftRuntime_agreement (⟨Unit, fun _ => ()⟩ : Projection V)
      (.refused e : RuntimeOutcome V E L) (.refused f)).mp (preservesStatus _ _ h)
  · rintro rfl
    rfl

/-- A successful recovery changes a refusal-preserving reader's observation. -/
theorem refusal_recovery_changes_observation {V E L : Type}
    (p : Projection (RuntimeOutcome V E L)) (preservesStatus : Coarser outcomeStatus p)
    (refusal : E) (recovered : V) : p.read (.refused refusal) ≠ p.read (.value recovered) := by
  intro h
  exact (liftRuntime_agreement (⟨Unit, fun _ => ()⟩ : Projection V)
    (.refused refusal : RuntimeOutcome V E L) (.value recovered)).mp (preservesStatus _ _ h)

end MSTNF.Instances.Cutoff
