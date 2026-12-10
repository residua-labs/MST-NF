namespace Residua.RCC

universe u v w

/-! ## 1. Typed terminal and internal-step results -/

/-- Internal same-epoch outcome for a state already proved open. -/
inductive OpenStepResult (State : Type u) (measure : State → Nat) (s : State) where
  | advanced (next : State) (decreases : measure next < measure s)
  | await (wake : String)
  | reepoch (reason : String)
  | halt (residue : String)

namespace OpenStepResult

end OpenStepResult

/-- The externally visible RCC result. `Closed` carries its semantic proof. -/
inductive NormalizeResult (State : Type u) (closed : State → Prop) where
  | closed (state : State) (proof : closed state)
  | await (state : State) (wake : String)
  | reepoch (state : State) (reason : String)
  | halt (state : State) (residue : String)

namespace NormalizeResult

/-- Only a genuine `Closed` branch projects a closed successor state. -/
def state? {State : Type u} {closed : State → Prop} :
    NormalizeResult State closed → Option State
  | .closed state _ => some state
  | .await _ _ => none
  | .reepoch _ _ => none
  | .halt _ _ => none

/-- Erase proof payloads into the four named branch tags. -/
def tag {State : Type u} {closed : State → Prop} :
    NormalizeResult State closed → String
  | .closed _ _ => "Closed"
  | .await _ _ => "Await"
  | .reepoch _ _ => "Reepoch"
  | .halt _ _ => "Halt"

end NormalizeResult

/-! ## 2. Executable and relational RCC cores -/

/-- Minimal executable RCC instance for a frozen epoch. -/
structure Exec where
  State : Type u
  measure : State → Nat
  closed : State → Prop
  closedDecidable : (s : State) → Decidable (closed s)
  stepOpen : (s : State) → ¬ closed s → OpenStepResult State measure s

/--
Normalize one frozen epoch. Only `advanced` recurses, and that constructor carries the
strict decrease needed by Lean's termination checker.
-/
def normalize (E : Exec) (s : E.State) : NormalizeResult E.State E.closed :=
  letI : Decidable (E.closed s) := E.closedDecidable s
  if hclosed : E.closed s then
    .closed s hclosed
  else
    match E.stepOpen s hclosed with
    | .advanced next decreases => normalize E next
    | .await wake => .await s wake
    | .reepoch reason => .reepoch s reason
    | .halt residue => .halt s residue
termination_by E.measure s
decreasing_by exact decreases

namespace CoreObject

end CoreObject

end Residua.RCC
