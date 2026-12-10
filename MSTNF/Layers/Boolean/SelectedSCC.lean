import MSTNF.Layers.Boolean.SCCScheduleProducer
import MSTNF.Layers.Boolean.WithdrawalHistory
namespace MSTNF.Boolean.SelectedSCC

open Round2 Round2.Hypergraph
open MSTNF.Boolean.SeedWithdrawal MSTNF.Boolean.WithdrawalHistory

/-- Bind a proposed SCC schedule to every ordered rule and seed occurrence of
the decoded selection before checking the incidence projection. Witness keys
and repeated premises remain in the equality test, even though the structural
SCC checker subsequently sees only their premise arcs. -/
def check [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n) : Bool :=
  decide (capturedRules = v.rules) &&
    decide (capturedSeeds = v.seeds) &&
      SCCScheduleProducer.check
        (program (capturedRules.map Prod.snd) capturedSeeds) schedule

theorem check_ranges [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n)
    (accepted : check v capturedRules capturedSeeds schedule = true) :
    capturedRules = v.rules ∧ capturedSeeds = v.seeds ∧
      SCCScheduleProducer.check (program v.graph v.seeds) schedule = true := by
  have parts := (Bool.and_eq_true _ _).mp accepted
  have ranges := (Bool.and_eq_true _ _).mp parts.1
  have rulesEq : capturedRules = v.rules := of_decide_eq_true ranges.1
  have seedsEq : capturedSeeds = v.seeds := of_decide_eq_true ranges.2
  refine ⟨rulesEq, seedsEq, ?_⟩
  subst capturedRules
  subst capturedSeeds
  simpa only [Selection.graph] using parts.2

/-- The accepted labels are exactly the SCCs of the whole selected dependency
graph, including arcs contributed by nullary seed rules. -/
theorem accepted_partition [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n)
    (accepted : check v capturedRules capturedSeeds schedule = true)
    (i j : Fin n) :
    schedule.label i = schedule.label j ↔
      NamedCone.Reach (SCCScheduleBridge.premiseArcs
        (program v.graph v.seeds)) [i] j ∧
      NamedCone.Reach (SCCScheduleBridge.premiseArcs
        (program v.graph v.seeds)) [j] i := by
  have graphOk := (check_ranges v capturedRules capturedSeeds schedule accepted).2.2
  have forest : SCCScheduleBridge.checkBridgeForest
      (program v.graph v.seeds) schedule.label schedule.rank schedule.count
      (NamedSCCForest.propose
        (SCCScheduleBridge.premiseArcs (program v.graph v.seeds)).toArray
        schedule.label) = true := by
    simpa only [SCCScheduleProducer.check] using graphOk
  exact SCCScheduleBridge.accepted_scc_exact_forest forest i j

theorem accepted_order [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n)
    (accepted : check v capturedRules capturedSeeds schedule = true) :
    ComponentSolve.checkOrder (program v.graph v.seeds)
      (fun p => schedule.rank (schedule.label p)) schedule.count = true :=
  SCCScheduleProducer.checked_order
    (check_ranges v capturedRules capturedSeeds schedule accepted).2.2

/-- Execute the original AND hyperedges under the checked component order.
The dependent result is the least Boolean model of the decoded selection. -/
def run [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n) : Except String
      { answer : Materialize.Bits n // answer.read = v.truth } := do
  if accepted : check v capturedRules capturedSeeds schedule = true then
    let rules := program v.graph v.seeds
    let rank : Fin n → Nat := fun p => schedule.rank (schedule.label p)
    match solved : ComponentSolve.checkedSolve rules Round2.Hypergraph.empty
        rank schedule.count with
    | some answer =>
      return ⟨answer, by
        have exact := ComponentSolve.accepted_equals_least solved
        simpa only [Selection.truth, fresh, rules] using exact⟩
    | none => throw "scc_schedule_solver"
  else throw "scc_input_or_schedule_invalid"

theorem omitted_rule_refused [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n)
    (missing : capturedRules ≠ v.rules) :
    check v capturedRules capturedSeeds schedule = false := by
  cases answer : check v capturedRules capturedSeeds schedule with
  | false => rfl
  | true => exact False.elim (missing
      (check_ranges v capturedRules capturedSeeds schedule answer).1)

theorem omitted_seed_refused [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (schedule : SCCScheduleProducer.Schedule n)
    (missing : capturedSeeds ≠ v.seeds) :
    check v capturedRules capturedSeeds schedule = false := by
  cases answer : check v capturedRules capturedSeeds schedule with
  | false => rfl
  | true => exact False.elim (missing
      (check_ranges v capturedRules capturedSeeds schedule answer).2.1)

private def cycle : Selection 3 String Unit :=
  ⟨#["a", "b", "c"], rfl,
    [("ab-q", ⟨1, [0]⟩), ("ba-q", ⟨0, [1]⟩), ("and-q", ⟨2, [0, 1]⟩)],
    [0], (), false⟩

private def cycleSchedule : SCCScheduleProducer.Schedule 3 :=
  SCCScheduleProducer.propose (program cycle.graph cycle.seeds)

#guard check cycle cycle.rules cycle.seeds cycleSchedule
#guard !(check cycle (cycle.rules.take 2) cycle.seeds cycleSchedule)
#guard !(check cycle cycle.rules [] cycleSchedule)

end MSTNF.Boolean.SelectedSCC
