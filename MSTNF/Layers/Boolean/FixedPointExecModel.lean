import MSTNF.algorithms.MSTNecessityExecModelMWE
import MSTNF.Layers.Boolean.WeightedChecked

namespace Round2.Layer2.FixedPointExecModel

open Round2.Hypergraph Round2.Weighted MSTNecessityExecModelMWE

inductive Residue where
  /-- The iterate at this round differs from its successor. -/
  | unstableAtFuel (rounds : Nat)
  deriving DecidableEq

def outcome (failure : Residue) : Option A → Except Residue A
  | some answer => .ok answer
  | none => .error failure

/-- A checked evaluation supplies a representative or a reason for this
    specific refusal. The specialization proves quotient factorization. -/
def checkedModel {Raw Class A : Type} (q : Raw → Class)
    (rawCheck : Raw → Option A) (classCheck : Class → Option A)
    (reason : Class → Residue) : ExecModel where
  Raw := Raw
  Class := Class
  Rep := A
  Residue := Residue
  Outcome := Except Residue A
  q := q
  evalRaw r := outcome (reason (q r)) (rawCheck r)
  evalClass c := outcome (reason c) (classCheck c)
  admissible c := (classCheck c).isSome
  sigma := classCheck
  rho c := if (classCheck c).isSome then none else some (reason c)

theorem checkedModel_profile {Raw Class A : Type} (q : Raw → Class)
    (rawCheck : Raw → Option A) (classCheck : Class → Option A)
    (reason : Class → Residue) (factors : ∀ r, rawCheck r = classCheck (q r)) :
    hasMSTNFProfile (checkedModel q rawCheck classCheck reason) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact congrArg (outcome (reason (q r))) (factors r)
  · intro c a accepted
    change classCheck c = some a at accepted
    change (classCheck c).isSome = true
    simp [accepted]
  · intro c _ rejected
    change (classCheck c).isSome = false at rejected
    change (if (classCheck c).isSome then none else some (reason c)) ≠ none
    simp [rejected]
  · intro c _ accepted
    change (classCheck c).isSome = true at accepted
    change classCheck c ≠ none
    intro absent
    simp [absent] at accepted

/-- The model fixes the algebra and step semantics. A request binds all rule
    occurrences with their weights, the complete seed and the round to check. -/
structure Request (n : Nat) (A : Type) where
  rules : List (Edge n × A)
  seed : Fin n → A
  rounds : Nat

def evaluate [DecidableEq A] (R : OrderedSemiring A) (request : Request n A) :
    Option (Fin n → A) :=
  checkedWeightedRound R request.rules request.seed request.rounds

def run [DecidableEq A] (R : OrderedSemiring A) (request : Request n A) :
    Except Residue (Fin n → A) :=
  outcome (.unstableAtFuel request.rounds) (evaluate R request)

theorem run_refusal_iff [DecidableEq A] (R : OrderedSemiring A) (request : Request n A) :
    run R request = .error (.unstableAtFuel request.rounds) ↔
      wStep R request.rules request.seed (wNaive R request.rules request.seed request.rounds) ≠
        wNaive R request.rules request.seed request.rounds := by
  have refuses : run R request = .error (.unstableAtFuel request.rounds) ↔
      evaluate R request = none := by
    cases checked : evaluate R request <;> simp [run, outcome, checked]
  exact refuses.trans
    (checkedWeightedRound_none_iff R request.rules request.seed request.rounds)

theorem representative_sound_least [DecidableEq A] (R : OrderedSemiring A)
    (request : Request n A) (answer : Fin n → A) (accepted : evaluate R request = some answer) :
    wStep R request.rules request.seed answer = answer ∧
      ∀ candidate, VLe R (wStep R request.rules request.seed candidate) candidate →
        VLe R answer candidate :=
  checkedWeightedRound_least R request.rules request.seed request.rounds answer accepted

theorem representative_independent_of_adequate_fuel [DecidableEq A] (R : OrderedSemiring A)
    (rules : List (Edge n × A)) (seed : Fin n → A) (rounds₁ rounds₂ : Nat)
    (answer₁ answer₂ : Fin n → A)
    (accepted₁ : evaluate R ⟨rules, seed, rounds₁⟩ = some answer₁)
    (accepted₂ : evaluate R ⟨rules, seed, rounds₂⟩ = some answer₂) : answer₁ = answer₂ :=
  checkedWeightedRound_unique R rules seed rounds₁ rounds₂ answer₁ answer₂ accepted₁ accepted₂

end Round2.Layer2.FixedPointExecModel
