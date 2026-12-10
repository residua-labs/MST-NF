import MSTNF.Layers.Boolean.Layer2
import Init.Data.Nat.Lemmas
/-! A consumer observes a projection of a semiring result. The change record
keeps both old and new observations, so it also represents withdrawals and
changes of witness. It never uses semiring addition as a subtraction. -/

namespace Round2.Layer2

open Round2.Hypergraph Round2.Weighted

def projectView (observe : A → B) (values : Fin n → A) : Fin n → B :=
  fun i => observe (values i)

def viewChange [DecidableEq B] (old current : Fin n → B) :
    Fin n → Option (B × B) :=
  fun i => if old i = current i then none else some (old i, current i)

def applyViewChange (old : Fin n → B) (change : Fin n → Option (B × B)) :
    Fin n → B :=
  fun i => match change i with
    | none => old i
    | some (_, new) => new

theorem viewChange_none_iff [DecidableEq B] (old current : Fin n → B) (i : Fin n) :
    viewChange old current i = none ↔ old i = current i := by
  by_cases h : old i = current i <;> simp [viewChange, h]

theorem viewChange_some_iff [DecidableEq B] (old current : Fin n → B) (i : Fin n) :
    viewChange old current i = some (old i, current i) ↔ old i ≠ current i := by
  by_cases h : old i = current i <;> simp [viewChange, h]

theorem applyViewChange_exact [DecidableEq B] (old current : Fin n → B) :
    applyViewChange old (viewChange old current) = current := by
  funext i
  by_cases h : old i = current i <;> simp [applyViewChange, viewChange, h]

def viewChangePriorMatches [DecidableEq B]
    (old : Fin n → B) (change : Fin n → Option (B × B)) (i : Fin n) : Bool :=
  match change i with
  | none => true
  | some (prior, _) => decide (old i = prior)

theorem viewChangePriorMatches_iff [DecidableEq B]
    (old : Fin n → B) (change : Fin n → Option (B × B)) (i : Fin n) :
    viewChangePriorMatches old change i = true ↔
      match change i with
      | none => True
      | some (prior, _) => old i = prior := by
  cases h : change i with
  | none => simp [viewChangePriorMatches, h]
  | some pair =>
      rcases pair with ⟨prior, next⟩
      simp [viewChangePriorMatches, h]

/-- A portable view diff may only be applied to the old observations it
records. An unchanged coordinate has no precondition. -/
def checkedApplyViewChange [DecidableEq B]
    (old : Fin n → B) (change : Fin n → Option (B × B)) :
    Option (Fin n → B) :=
  if ∀ i : Fin n, viewChangePriorMatches old change i = true then
    some (applyViewChange old change)
  else none

theorem checkedApplyViewChange_some_iff [DecidableEq B]
    (old : Fin n → B) (change : Fin n → Option (B × B))
    (current : Fin n → B) :
    checkedApplyViewChange old change = some current ↔
      (∀ i : Fin n, viewChangePriorMatches old change i = true) ∧
      applyViewChange old change = current := by
  by_cases h : ∀ i : Fin n, viewChangePriorMatches old change i = true
  · simp [checkedApplyViewChange, h]
  · simp [checkedApplyViewChange, h]

/-- A diff generated from two views is accepted and reconstructs the new
view, including removals and witness changes. -/
theorem checkedApplyViewChange_exact [DecidableEq B]
    (old current : Fin n → B) :
    checkedApplyViewChange old (viewChange old current) = some current := by
  apply (checkedApplyViewChange_some_iff old (viewChange old current) current).mpr
  constructor
  · intro i
    by_cases h : old i = current i
    · simp [viewChangePriorMatches, viewChange, h]
    · simp [viewChangePriorMatches, viewChange, h]
  · exact applyViewChange_exact old current

/-- A changed coordinate cannot silently replay over a different prior
observation. -/
theorem checkedApplyViewChange_rejects_stale :
    checkedApplyViewChange (fun _ : Fin 1 => false)
      (fun _ => some (true, false)) = none := by
  have h : ¬ ∀ i : Fin 1,
      viewChangePriorMatches (fun _ => false)
        (fun _ => some (true, false)) i = true := by
    intro hall
    have hzero := hall 0
    simp [viewChangePriorMatches] at hzero
  simp [checkedApplyViewChange, h]

theorem viewChange_empty_iff [DecidableEq B] (old current : Fin n → B) :
    viewChange old current = (fun _ => none) ↔ old = current := by
  constructor
  · intro h
    funext i
    exact (viewChange_none_iff old current i).mp (congrFun h i)
  · intro h
    subst current
    funext i
    simp [viewChange]

/-- Any two certified stabilization rounds yield the same consumer view. -/
theorem certified_projectView_unique (R : OrderedSemiring A)
    (E : List (Edge n × A)) (b : Fin n → A) (observe : A → B) (N M : Nat)
    (stableN : wStep R E b (wNaive R E b N) = wNaive R E b N)
    (stableM : wStep R E b (wNaive R E b M) = wNaive R E b M) :
    projectView observe (wNaive R E b N) =
      projectView observe (wNaive R E b M) := by
  exact congrArg (projectView observe)
    (weighted_least_fixed_point_unique R E b N M stableN stableM)

/-- The diff is independent of which certified round produced the new view. -/
theorem certified_viewChange_unique [DecidableEq B] (R : OrderedSemiring A)
    (E : List (Edge n × A)) (b : Fin n → A) (observe : A → B)
    (old : Fin n → B) (N M : Nat)
    (stableN : wStep R E b (wNaive R E b N) = wNaive R E b N)
    (stableM : wStep R E b (wNaive R E b M) = wNaive R E b M) :
    viewChange old (projectView observe (wNaive R E b N)) =
      viewChange old (projectView observe (wNaive R E b M)) := by
  rw [certified_projectView_unique R E b observe N M stableN stableM]

end Round2.Layer2
