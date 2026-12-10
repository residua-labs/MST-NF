import MSTNF.Layers.Boolean.WithdrawalHistory
import MSTNF.Layers.Boolean.TraceSubscriptions
/-! A decoded selection carries the complete read trace for one execution.
This adapter updates the Boolean materialization and the reader subscription in
one step. Authentication of the selection and trace is a separate boundary. -/

namespace MSTNF.Boolean.WithdrawalSubscriptions

open Round2 Round2.Hypergraph
open MSTNF.Boolean.WithdrawalHistory
open MSTNF.Boolean.TraceSubscriptions

structure Bound (n : Nat) (Key Reader : Type) [DecidableEq Key]
    (selection : Selection n Key (List Key)) where
  model : State selection
  readers : Readers Reader Key Bool

/-- A completed update installs both the exact new Boolean result and the
new selection's complete read trace, regardless of the chosen repair route. -/
def step [DecidableEq Key] [DecidableEq Reader]
    {old : Selection n Key (List Key)} (prior : Bound n Key Reader old)
    (next : Selection m Key (List Key)) (target : Reader)
    (project : BVec m → Bool) : Bound m Key Reader next :=
  let model := advance prior.model next
  ⟨model, prior.readers.rerun target (project model.bits.read) next.observations⟩

theorem step_exact [DecidableEq Key] [DecidableEq Reader]
    {old : Selection n Key (List Key)} (prior : Bound n Key Reader old)
    (next : Selection m Key (List Key)) (target : Reader)
    (project : BVec m → Bool) (key : Key) :
    (step prior next target project).model.bits.read = next.truth ∧
    (step prior next target project).readers.value target = project next.truth ∧
    (step prior next target project).readers.index.reverse key target =
      decide (key ∈ next.observations) := by
  have exact : (advance prior.model next).bits.read = next.truth :=
    advance_exact prior.model next
  constructor
  · exact exact
  constructor
  · simp [step, Readers.rerun, exact]
  · simp [step, Readers.rerun, Index.replace]

/-- Equal projected values permit value cutoff, while the subscription still
tracks the new read trace. -/
theorem step_equal_value_refreshes [DecidableEq Key] [DecidableEq Reader]
    {old : Selection n Key (List Key)} (prior : Bound n Key Reader old)
    (next : Selection m Key (List Key)) (target : Reader)
    (project : BVec m → Bool) (key : Key)
    (same : prior.readers.value target = project next.truth) :
    (step prior next target project).readers.value target = prior.readers.value target ∧
    (step prior next target project).readers.index.reverse key target =
      decide (key ∈ next.observations) := by
  rcases step_exact prior next target project key with ⟨_, value, trace⟩
  exact ⟨value.trans same.symm, trace⟩

private def beforeSelection : Selection 3 Nat (List Nat) where
  ports := #[0, 1, 2]
  sized := by decide
  rules := [(100, ⟨2, [0]⟩)]
  seeds := [0, 1]
  observations := [0]
  lowerGates := false

private def editedSelection : Selection 3 Nat (List Nat) where
  ports := #[0, 1, 2]
  sized := by decide
  rules := [(101, ⟨2, [1]⟩)]
  seeds := [0, 1]
  observations := [1]
  lowerGates := false

private def withdrawnSelection : Selection 3 Nat (List Nat) where
  ports := #[0, 1, 2]
  sized := by decide
  rules := [(101, ⟨2, [1]⟩)]
  seeds := [0]
  observations := [1]
  lowerGates := false

private def initial : Bound 3 Nat Nat beforeSelection where
  model := rebuild beforeSelection
  readers := {
    value := fun _ => beforeSelection.truth 2
    index := (Index.empty : Index Nat Nat).replace 7 beforeSelection.observations
  }

private def edited := step initial editedSelection 7 (fun bits => bits 2)
private def withdrawn := step edited withdrawnSelection 7 (fun bits => bits 2)

/-- Equal value on the update route: changing x <- a to x <- b preserves x,
replaces the reverse edge, and withdrawing b makes x false. -/
theorem equal_value_refreshes_update_control :
    edited.model.route = .ruleEdit ∧
    initial.readers.value 7 = true ∧
    edited.readers.value 7 = true ∧
    edited.readers.index.reverse 0 7 = false ∧
    edited.readers.index.reverse 1 7 = true ∧
    withdrawn.model.route = .withdrawal ∧
    withdrawn.readers.value 7 = false := by
  decide

end MSTNF.Boolean.WithdrawalSubscriptions
