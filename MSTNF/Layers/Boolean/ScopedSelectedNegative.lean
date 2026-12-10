import MSTNF.Layers.Boolean.NegativeGraphCheck
import MSTNF.Layers.Boolean.WithdrawalHistory
namespace MSTNF.Boolean.ScopedSelectedNegative

open Round2 Round2.Hypergraph
open MSTNF.Boolean.SeedWithdrawal MSTNF.Boolean.WithdrawalHistory
open MSTNF.Boolean.NegativeGraphCheck

/-- The complete occurrence range for open heads, in the order of the decoded
selection. A key distinguishes equal edges with different witnesses. -/
def rulesIn (v : Selection n Key Obs) (scope : BVec n) : List (Key × Edge n) :=
  v.rules.filter (fun row => scope row.2.head)

/-- Seed occurrences are selected by their head, including repeated seeds. -/
def seedsIn (v : Selection n Key Obs) (scope : BVec n) : List (Fin n) :=
  v.seeds.filter scope

/-- A scoped negative answer checks both complete ranges before checking the
closed model. The decoded selection is the trusted input to this boundary;
byte authentication and selection completeness are separate obligations. -/
def check [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (scope model : BVec n) (target : Fin n) : Bool :=
  decide (capturedRules = rulesIn v scope) &&
    decide (capturedSeeds = seedsIn v scope) &&
      checkScopedNegative (program (capturedRules.map Prod.snd) capturedSeeds)
        empty scope model target

private theorem rule_range_complete (v : Selection n Key Obs) (scope : BVec n)
    (e : Edge n) (opened : scope e.head = true) (member : e ∈ v.graph) :
    e ∈ (rulesIn v scope).map Prod.snd := by
  obtain ⟨row, inRules, rfl⟩ := List.mem_map.mp member
  apply List.mem_map.mpr
  exact ⟨row, List.mem_filter.mpr ⟨inRules, opened⟩, rfl⟩

private theorem seed_range_complete (v : Selection n Key Obs) (scope : BVec n)
    (q : Fin n) (opened : scope q = true) (member : q ∈ v.seeds) :
    q ∈ seedsIn v scope :=
  List.mem_filter.mpr ⟨member, opened⟩

/-- The accepted scope is sound for the full selected graph. An omitted rule
with an open head, even if another witness has the same edge, is refused by
the occurrence-list check. An empty range is checked by the same equality. -/
theorem check_sound [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (scope model : BVec n) (target : Fin n)
    (accepted : check v capturedRules capturedSeeds scope model target = true) :
    v.truth target = false := by
  have parts := (Bool.and_eq_true _ _).mp accepted
  have inner := (Bool.and_eq_true _ _).mp parts.1
  have rulesEq : capturedRules = rulesIn v scope :=
    of_decide_eq_true inner.1
  have seedsEq : capturedSeeds = seedsIn v scope :=
    of_decide_eq_true inner.2
  have checked := parts.2
  subst capturedRules
  subst capturedSeeds
  have absent : ¬ Derives (program v.graph v.seeds) empty target := by
    apply checkScopedNegative_completeRead_sound
      (program ((rulesIn v scope).map Prod.snd) (seedsIn v scope))
      (program v.graph v.seeds) empty empty scope model target
    · intro q _ impossible
      cases impossible
    · intro e opened member
      rcases List.mem_append.mp member with rule | seed
      · exact List.mem_append_left _ (rule_range_complete v scope e opened rule)
      · obtain ⟨q, wasSeed, rfl⟩ := List.mem_map.mp seed
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨q, seed_range_complete v scope q opened wasSeed, rfl⟩)
    · exact checked
  change closure (program v.graph v.seeds) empty target = false
  cases value : closure (program v.graph v.seeds) empty target with
  | false => rfl
  | true => exact False.elim (absent ((membership_iff_derives _ _ target).mp value))

/-- Exact ranges for any premise-closed scope containing a false goal have an
accepted certificate. The selected least model supplies the scoped witness;
the checker permits every value outside the scope. -/
theorem check_complete [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (scope : BVec n) (target : Fin n)
    (rulesExact : capturedRules = rulesIn v scope)
    (seedsExact : capturedSeeds = seedsIn v scope)
    (goalOpen : scope target = true)
    (closed : ∀ e ∈ v.graph, scope e.head = true → ∀ p ∈ e.prem, scope p = true)
    (underivable : v.truth target = false) :
    check v capturedRules capturedSeeds scope v.truth target = true := by
  subst capturedRules
  subst capturedSeeds
  let captured := program ((rulesIn v scope).map Prod.snd) (seedsIn v scope)
  let ranked := graphProgram captured empty
  let extended : BVec n := fun p => !scope p || v.truth p
  have capturedSound (e : Edge n) (mem : e ∈ captured) :
      e ∈ program v.graph v.seeds ∧
        (scope e.head = true → ∀ p ∈ e.prem, scope p = true) := by
    change e ∈ (rulesIn v scope).map Prod.snd ++
      (seedsIn v scope).map (fun q => ⟨q, []⟩) at mem
    rcases List.mem_append.mp mem with rule | seed
    · obtain ⟨row, selected, rfl⟩ := List.mem_map.mp rule
      have full : row.2 ∈ v.graph :=
        List.mem_map.mpr ⟨row, (List.mem_filter.mp selected).1, rfl⟩
      exact ⟨List.mem_append_left _ full, closed row.2 full⟩
    · obtain ⟨q, selected, rfl⟩ := List.mem_map.mp seed
      have full : q ∈ v.seeds := (List.mem_filter.mp selected).1
      exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨q, full, rfl⟩), by simp⟩
  have rankedClosed : RankedCheck.closedScope ranked scope = true := by
    apply (RankedCheck.closedScope_iff ranked scope).mpr
    intro head opened rule member
    let e : Edge n := ⟨head, rule.premises⟩
    have inRanked : e ∈ ranked.graph :=
      (RankedSelection.graph_members ranked e).mpr ⟨rule, member, rfl⟩
    exact (capturedSound e ((graphProgram_members _ _ _).mp inRanked)).2 opened
  have saturated : Saturated captured empty extended := by
    refine ⟨empty_le _, ?_⟩
    intro e member premises
    cases opened : scope e.head with
    | false => simp [extended, opened]
    | true =>
      obtain ⟨full, closedPremises⟩ := capturedSound e member
      have derived : v.truth e.head = true :=
        (closure_closed (program v.graph v.seeds) empty).2 e full (by
          intro p inPremises
          simpa [extended, closedPremises opened p inPremises] using premises p inPremises)
      simpa [extended, opened] using derived
  have checkedModel : RankedCheck.checkModel ranked extended = true :=
    (RankedCheck.checkModel_iff ranked extended).mpr
      ((graphProgram_saturated_iff captured empty extended).mpr saturated)
  have negative : RankedCheck.negative ranked extended target = true := by
    simp [RankedCheck.negative, checkedModel, extended, goalOpen, underivable]
  have acceptedScope : checkScopedNegative captured empty scope v.truth target = true := by
    change RankedCheck.scopedNegative ranked scope v.truth target = true
    simp only [RankedCheck.scopedNegative, goalOpen, rankedClosed, Bool.true_and]
    exact negative
  exact (Bool.and_eq_true _ _).mpr
    ⟨(Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl, decide_eq_true rfl⟩, acceptedScope⟩

theorem omitted_rule_refused [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (scope model : BVec n) (target : Fin n)
    (missing : capturedRules ≠ rulesIn v scope) :
    check v capturedRules capturedSeeds scope model target = false := by
  cases answer : check v capturedRules capturedSeeds scope model target with
  | false => rfl
  | true =>
      have eq := of_decide_eq_true
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp answer).1).1
      exact False.elim (missing eq)

theorem omitted_seed_refused [DecidableEq Key] (v : Selection n Key Obs)
    (capturedRules : List (Key × Edge n)) (capturedSeeds : List (Fin n))
    (scope model : BVec n) (target : Fin n)
    (missing : capturedSeeds ≠ seedsIn v scope) :
    check v capturedRules capturedSeeds scope model target = false := by
  cases answer : check v capturedRules capturedSeeds scope model target with
  | false => rfl
  | true =>
      have eq := of_decide_eq_true ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp answer).1).2
      exact False.elim (missing eq)

private def opened : BVec 3 := fun q => decide (q.val = 1)
private def emptyModel : BVec 3 := fun _ => false
private def disjoint : Selection 3 String Unit :=
  ⟨#["a", "b", "c"], rfl, [("outside-q", ⟨2, []⟩)], [], (), false⟩
private def planted : Selection 3 String Unit :=
  ⟨#["a", "b", "c"], rfl, [("inside-q", ⟨1, [0]⟩)], [0], (), false⟩
private def allOpen : BVec 3 := fun _ => true

#guard check disjoint [] [] opened emptyModel 1
#guard !(check planted [] [0] allOpen emptyModel 1)
#guard !(check planted planted.rules [] allOpen emptyModel 1)

end MSTNF.Boolean.ScopedSelectedNegative
