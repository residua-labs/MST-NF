import MSTNF.Layers.Boolean.Materialize
namespace MSTNF.Boolean.WithdrawalHistory

open Round2 Round2.Hypergraph
open MSTNF.Boolean.SeedWithdrawal MSTNF.Boolean.Materialize

/-- A decoded finite selection. Port identity and the residual read observations are supplied
by the view decoder. The rule list retains each witness and each premise occurrence.
For a stratified source these are its already selected effective positive rules. -/
structure Selection (n : Nat) (Key Obs : Type) where
  ports : Array Key
  sized : ports.size = n
  rules : List (Key × Edge n)
  seeds : List (Fin n)
  observations : Obs
  lowerGates : Bool

variable {n m : Nat} {Key Obs : Type}

def Selection.graph (v : Selection n Key Obs) : Graph n := v.rules.map Prod.snd
def Selection.truth (v : Selection n Key Obs) : BVec n := fresh v.graph v.seeds

inductive Route where
  | cold | reused | withdrawal | insertion | mixed | ruleEdit | carrierEdit | lowerGate | readChange
  deriving Repr, DecidableEq

/-- A state carries its full new selection in its type. A cache can be restored by
any verifier establishing this same truth equality for the requested selection. -/
structure State (v : Selection n Key Obs) where
  bits : Bits n
  exactView : bits.read = v.truth
  route : Route
  region : Option (Run n)
  replay : Graph n
  rounds : Nat

def rebuild (v : Selection n Key Obs) (cause : Route := .cold) : State v :=
  let graph := program v.graph v.seeds
  let result := solve graph empty
  ⟨result.bits, solve_exact _ _, cause, none, graph, result.rounds⟩

private theorem program_mono {rules : Graph n} {a b : List (Fin n)}
    (included : ∀ v ∈ a, v ∈ b) : ∀ e ∈ program rules a, e ∈ program rules b := by
  intro e h
  rcases List.mem_append.mp h with rule | base
  · exact List.mem_append_left _ rule
  · obtain ⟨q, prior, rfl⟩ := List.mem_map.mp base
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q, included q prior, rfl⟩)

theorem fresh_same_seeds (rules : Graph n) {a b : List (Fin n)}
    (same : ∀ q, q ∈ a ↔ q ∈ b) : fresh rules a = fresh rules b := by
  apply included_antisymm
  · exact closure_mono (program_mono (fun q h => (same q).mp h)) (empty_le empty)
  · exact closure_mono (program_mono (fun q h => (same q).mpr h)) (empty_le empty)

def losses (a b : List (Fin n)) : List (Fin n) := a.filter (fun q => decide (q ∉ b))

private theorem survivors_exact {a b : List (Fin n)} (subset : ∀ q ∈ b, q ∈ a) (q : Fin n) :
    q ∈ survivors a (losses a b) ↔ q ∈ b := by
  simp only [mem_survivors, losses, List.mem_filter, decide_eq_true_eq]
  by_cases h : q ∈ b <;> simp_all

/-- Changing order or multiplicity of seed rows can preserve the same finite base. -/
def subsetSeeds (a b : List (Fin n)) : Bool := a.all (fun q => decide (q ∈ b))

private theorem subset_iff {a b : List (Fin n)} :
    subsetSeeds a b = true ↔ ∀ q ∈ a, q ∈ b := by
  simp [subsetSeeds, List.all_eq_true]

def advanceFixed [DecidableEq Key] [DecidableEq Obs] {old : Selection n Key Obs}
    (cache : State old) (next : Selection n Key Obs) : State next :=
  if old.ports ≠ next.ports then rebuild next .carrierEdit
  else if old.lowerGates || next.lowerGates then rebuild next .lowerGate
  else if ruleEq : old.rules = next.rules then
    if old.observations ≠ next.observations then rebuild next .readChange
    else if sub : subsetSeeds next.seeds old.seeds = true then
      have graphEq : old.graph = next.graph := congrArg (List.map Prod.snd) ruleEq
      if same : subsetSeeds old.seeds next.seeds = true then
        have seedsEq := fresh_same_seeds old.graph
          (fun q => Iff.intro ((subset_iff.mp same) q) ((subset_iff.mp sub) q))
        ⟨cache.bits, cache.exactView.trans (seedsEq.trans (congrArg (fun g => fresh g next.seeds) graphEq)),
          .reused, none, [], 0⟩
      else
        let drops := losses old.seeds next.seeds
        let result := removeSeeds old.graph cache.bits old.seeds drops
        have baseEq := fresh_same_seeds old.graph (survivors_exact (subset_iff.mp sub))
        have valid := removeSeeds_exact old.graph cache.bits old.seeds drops cache.exactView
        ⟨result.answer.bits, valid.trans (baseEq.trans (congrArg (fun g => fresh g next.seeds) graphEq)),
          .withdrawal, some result.affected, result.replay, result.answer.rounds⟩
    else if subsetSeeds old.seeds next.seeds then rebuild next .insertion
    else rebuild next .mixed
  else if subsetSeeds old.seeds next.seeds && subsetSeeds next.seeds old.seeds then
    rebuild next .ruleEdit
  else rebuild next .mixed

def advance [DecidableEq Key] [DecidableEq Obs] {old : Selection n Key Obs}
    (cache : State old) (next : Selection m Key Obs) : State next :=
  if h : n = m then
    (by subst m; exact advanceFixed cache next)
  else rebuild next .carrierEdit

/-- Applies to every prefix and any valid initial cache, including a cache
restored before this edit. -/
theorem advance_exact [DecidableEq Key] [DecidableEq Obs] {old : Selection n Key Obs}
    (cache : State old) (next : Selection m Key Obs) :
    (advance cache next).bits.read = fresh next.graph next.seeds :=
  (advance cache next).exactView

/-- An edit history may change its port count. Each entry is a complete decoded
selection; its authentication is checked before this Boolean boundary. -/
structure Update (Key Obs : Type) where
  width : Nat
  selection : Selection width Key Obs

/-- The state at one accepted prefix, including any previously verified cache. -/
structure PrefixState (Key Obs : Type) where
  width : Nat
  selection : Selection width Key Obs
  state : State selection

def PrefixState.advance [DecidableEq Key] [DecidableEq Obs]
    (prior : PrefixState Key Obs) (edit : Update Key Obs) : PrefixState Key Obs :=
  ⟨edit.width, edit.selection, WithdrawalHistory.advance prior.state edit.selection⟩

/-- Include the initial prefix, then each accepted update prefix. -/
def prefixes [DecidableEq Key] [DecidableEq Obs] (prior : PrefixState Key Obs) :
    List (Update Key Obs) → List (PrefixState Key Obs)
  | [] => [prior]
  | edit :: rest => prior :: prefixes (prior.advance edit) rest

def observedPrefixes [DecidableEq Key] [DecidableEq Obs]
    (prior : PrefixState Key Obs) (edits : List (Update Key Obs)) :
    List (Sigma BVec) :=
  (prefixes prior edits).map (fun s => ⟨s.width, s.state.bits.read⟩)

/-- The independent from-scratch specification for the same decoded prefixes. -/
def freshPrefixes (prior : PrefixState Key Obs) (edits : List (Update Key Obs)) :
    List (Sigma BVec) :=
  ⟨prior.width, prior.selection.truth⟩ ::
    edits.map (fun edit => ⟨edit.width, edit.selection.truth⟩)

/-- Every prefix, from any valid initial cache and across carrier changes,
agrees with the independent fresh Boolean model. The update route itself is
chosen by `advance`; this equality is not a physical-input authentication. -/
theorem prefixes_exact [DecidableEq Key] [DecidableEq Obs]
    (prior : PrefixState Key Obs) (edits : List (Update Key Obs)) :
    observedPrefixes prior edits = freshPrefixes prior edits := by
  induction edits generalizing prior with
  | nil =>
      simp [observedPrefixes, prefixes, freshPrefixes, prior.state.exactView]
  | cons edit rest ih =>
      simp only [observedPrefixes, prefixes, List.map_cons, freshPrefixes, List.map_cons]
      have first : (⟨prior.width, prior.state.bits.read⟩ : Sigma BVec) =
          ⟨prior.width, prior.selection.truth⟩ := by
        rw [prior.state.exactView]
      rw [first]
      simpa [observedPrefixes, freshPrefixes] using ih (prior.advance edit)

end MSTNF.Boolean.WithdrawalHistory
