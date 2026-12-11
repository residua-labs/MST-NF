import InstanceIntentClosure
import MSTNF.Layers.Boolean.Layer2

namespace MSTNF.InstanceIntentClosure.Controls

open MSTNecessityExecModelMWE NfCompose.GraphLayer
open Round2.Weighted Round2.Layer2
open NfCompose NfCompose.Observation
open MSTNF.Instances MSTNF.Instances.Cutoff MSTNF.Boolean.TraceSubscriptions

local instance : DecidableEq witnessModel.Class := inferInstanceAs (DecidableEq EventClass)

private def registeredBoolean : Registration witnessModel 2 Bool Bool where
  algebra := Algebra.weighted boolean (fun _ => true)
  classSupported := fun _ => true
  inDomain := fun _ => true
  stability := fun _ => some (.bounded 2)
  evidence_sound := by
    intro problem evidence _ _ agrees
    have same : .bounded 2 = evidence := Option.some.inj agrees
    subst evidence
    change StableAt boolean (denotedRequest (fun _ => true) id (problem.atRound 2))
    rw [denotedRequest_id]
    simpa only [StableAt, GraphEvaluationInput.key, Problem.atRound,
      LogicalCarrier.quotientWeightedRules, Carrier.weightedRules, Carrier.hyperedges,
      weightedTrue, List.map_map, Function.comp_def] using
      boolean_bound_stable problem.graph.carrier.hyperedges
        (problem.seed ∘ problem.graph.carrier.nodeQ)

private inductive Input where
  | recovered
  | exhausted
  | duplicate

private abbrev Observed := RuntimeOutcome Unit NamedRefusal Nat × Option Bool

private def fixture : Interpretation witnessModel 2 Input Unit Bool Bool Observed where
  profile := witnessModel_has_mstnf_profile
  graph := fun input =>
    let nodes := match input with
      | .duplicate => fun i : Fin 2 => if i.val = 0 then RawEvent.primary else .duplicate
      | _ => control.node
    ⟨nodes, control.candidates, observedOnly.observed⟩
  kind := fun _ => ()
  edgeCheck := fun _ _ => true
  registration := registeredBoolean
  seed := fun _ _ => true
  rounds := fun input => match input with
    | .exhausted => 0
    | _ => 2
  observe := fun _ result =>
    (result.status, match result with
      | .ok (_, .ok answer) => some (answer 0)
      | _ => none)

private def producer : Input → Observed := fun _ => (.value (), some true)

theorem exhausted_observation : fixture.reference .exhausted = (.limit 0, none) := rfl
theorem duplicate_observation :
    fixture.reference .duplicate = (.refused (.graph .duplicateLogicalNode), none) := rfl
theorem recovered_producer_accepted : fixture.check producer .recovered = true := rfl
theorem exhausted_producer_refused : fixture.check producer .exhausted = false := rfl
theorem duplicate_producer_refused : fixture.check producer .duplicate = false := rfl

private def secondClass : Input → EventClass
  | .duplicate => .canonical
  | _ => .rejected

private def expected : Input → Observed
  | .recovered => (.value (), some true)
  | .exhausted => (.limit 0, none)
  | .duplicate => (.refused (.graph .duplicateLogicalNode), none)

/-- Specify the semantic census and observation directly from the example. -/
private def sourceSemantics : Semantics witnessModel 2 Input Unit Bool Observed where
  ports := fun input i => ((), if i.val = 0 then .canonical else secondClass input)
  candidates := fun input =>
    [(⟨0, [0, 0, 0, 0, 0]⟩, .canonical, List.replicate 5 .canonical, .canonical),
      (⟨1, [0, 0, 0]⟩, secondClass input, List.replicate 3 .canonical, .canonical)]
  observations := fun input => [(⟨1, [0]⟩, secondClass input, [.canonical], .canonical)]
  certified := fun _ _ => True
  request := fun _ rounds => ⟨[(⟨0, [0, 0, 0, 0, 0]⟩, true)], fun _ => true, rounds⟩
  classSupported := fun _ => True
  inDomain := fun _ => True
  claim := fun input result => result = expected input

theorem fixture_binding : Binding fixture sourceSemantics where
  ports := by
    intro input i
    cases input <;> by_cases first : i.val = 0 <;>
      simp [fixture, sourceSemantics, secondClass, Interpretation.port, Interpretation.carrier,
        GraphInput.carrier, Carrier.nodeQ, NfCompose.GraphLayer.control, witnessModel, first]
  candidates := by intro input; cases input <;> rfl
  observed := by intro input; cases input <;> rfl
  checker := fun _ _ _ => ⟨fun _ => True.intro, fun _ => rfl⟩
  request := by
    intro input admitted rounds
    cases input with
    | recovered | exhausted => rfl
    | duplicate => cases admitted
  classSupported := fun _ _ => ⟨fun _ => True.intro, fun _ => rfl⟩
  inDomain := fun _ _ => ⟨fun _ => True.intro, fun _ => rfl⟩
  observation := by
    intro input result census meaning
    have status := (fixture.lowerMeaning_status input meaning).trans
      (show (fixture.run input).status = (expected input).1 by cases input <;> rfl)
    refine Prod.ext status ?_
    cases result with
    | error reason => cases input <;> first | rfl | cases reason <;> cases status
    | ok pair =>
      obtain ⟨report, evaluation⟩ := pair
      cases evaluation with
      | error reason => cases input <;> first | rfl | cases reason <;> cases status
      | ok answer =>
        cases input <;> try cases status
        obtain ⟨admitted, _, solved⟩ := meaning
        have least : IsLeast boolean
            ((fixture.problem .recovered admitted).denotation fixture.registration.algebra 2) answer :=
          solved.2.2
        rw [census.request admitted 2] at least
        have fixed : true = answer 0 := congrFun least.1 0
        exact congrArg some fixed.symm

theorem recovered_producer_conforms : producer .recovered = expected .recovered :=
  fixture_binding.checked_producer_fact fixture sourceSemantics producer .recovered
    recovered_producer_accepted

private def omittedCandidate := { fixture with
  graph := fun input => { fixture.graph input with candidates := [repeatedRule] } }

theorem omitted_candidate_refused : ¬ Binding omittedCandidate sourceSemantics := by
  intro incomplete
  have same := (fixture_binding.candidates .recovered).trans
    (incomplete.candidates .recovered).symm
  have count := congrArg List.length same
  change 2 = 1 at count
  cases count

private def wrongSeed := { fixture with seed := fun _ _ => false }

theorem wrong_seed_refused : ¬ Binding wrongSeed sourceSemantics := by
  intro changed
  have same := (fixture_binding.request .recovered rfl 2).trans
    (changed.request .recovered rfl 2).symm
  have seed := congrArg (fun request => request.seed 0) same
  change true = false at seed
  cases seed

private def lookup : Unit → Nat → Bool := fun _ _ => true

private def first : Unit → Bool → ReadProgram Nat Bool Bool :=
  fun _ old => .read 0 (fun _ => .read (if old then 1 else 2) .done)

private def second : Unit → Bool → ReadProgram Nat Bool Bool :=
  fun _ input => .read 0 (fun value => .done (input && value))

private def source : Projection Bool := ⟨Unit, fun _ => ()⟩
private def truth : Projection Bool := ⟨Bool, id⟩

private def oldRun : CompletedRun Bool Nat := executePair lookup first second () true
private def freshRun : CompletedRun Bool Nat := executePair lookup first second () false

private def cache : Readers Unit Nat Bool :=
  ⟨fun _ => oldRun.outcome, Index.empty.replace () oldRun.trace⟩

theorem cutoff_refreshes_trace :
    let updated := cache.rerun () freshRun.outcome freshRun.trace
    updated.value () = cache.value () ∧ updated.index.trace () = [0, 2, 0] := by
  have firstCompatible : Compatible (fun b => (ReadProgram.run (lookup ()) (first () b)).outcome)
      truth source := by
    intro old fresh _
    cases old <;> cases fresh <;> rfl
  have secondCompatible : Compatible (fun b => (ReadProgram.run (lookup ()) (second () b)).outcome)
      truth truth := by
    intro old fresh same
    change old = fresh at same
    rw [same]
  have refreshed := endpoint_cutoff_refreshes_executed_trace lookup first second () source truth truth
    firstCompatible secondCompatible true false rfl cache () rfl
  exact ⟨refreshed.2.1, refreshed.2.2.1⟩

theorem cutoff_rebinds_subscriptions :
    let updated := cache.rerun () freshRun.outcome freshRun.trace
    cache.index.reverse 1 () = true ∧ updated.index.reverse 1 () = false ∧
      updated.index.reverse 2 () = true := by decide

end MSTNF.InstanceIntentClosure.Controls
