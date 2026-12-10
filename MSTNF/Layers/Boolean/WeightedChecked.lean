import MSTNF.Layers.Boolean.Layer2
import MSTNF.Layers.Hyper.WeightedConvergence
/-!
An executable stabilization check for the one ground weighted algebra. A
candidate is computed by `wNaive`; every finite coordinate is then checked
against one more application of the same polynomial. `none` means only that
this particular round did not certify stability. In particular, it never
mislabels a positive max-plus cycle as a least fixed point.
-/

namespace Round2.Layer2

open Round2.Hypergraph Round2.Weighted

/-- Check the finite vector at a chosen round whenever the value type has
computable equality. This covers Boolean, max-plus and min-plus. The
proposition-valued `Prov` uses the finite row representation and exact
semantic comparison in `ProvenanceChecked`. A failed check carries no claim
about later rounds. -/
def checkedWeightedRound [DecidableEq A]
    (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rounds : Nat) : Option (Fin n → A) :=
  let x := wNaive R E b rounds
  if ∀ i : Fin n, wStep R E b x i = x i then some x else none

/-- Acceptance is exactly the computed round together with the pointwise
stability check; there is no unchecked value channel. -/
theorem checkedWeightedRound_some_iff [DecidableEq A]
    (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rounds : Nat) (answer : Fin n → A) :
    checkedWeightedRound R E b rounds = some answer ↔
      answer = wNaive R E b rounds ∧ wStep R E b answer = answer := by
  by_cases h : ∀ i : Fin n,
      wStep R E b (wNaive R E b rounds) i = wNaive R E b rounds i
  · constructor
    · intro accepted
      have ha : wNaive R E b rounds = answer := by
        simpa [checkedWeightedRound, h] using accepted
      subst answer
      exact ⟨rfl, funext h⟩
    · intro ⟨ha, _⟩
      subst answer
      simp [checkedWeightedRound, h]
  · constructor
    · intro accepted
      have bad : False := by
        simpa [checkedWeightedRound, h] using accepted
      exact False.elim bad
    · intro ⟨ha, stable⟩
      subst answer
      exact False.elim (h (fun i => congrFun stable i))

/-- A rejected round is precisely a round without an equality certificate.
This does not assert permanent instability. -/
theorem checkedWeightedRound_none_iff [DecidableEq A]
    (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rounds : Nat) :
    checkedWeightedRound R E b rounds = none ↔
      wStep R E b (wNaive R E b rounds) ≠ wNaive R E b rounds := by
  by_cases h : ∀ i : Fin n,
      wStep R E b (wNaive R E b rounds) i = wNaive R E b rounds i
  · have stable : wStep R E b (wNaive R E b rounds) =
        wNaive R E b rounds := funext h
    simp [checkedWeightedRound, h, stable]
  · constructor
    · intro _ stable
      exact h (fun i => congrFun stable i)
    · intro _
      simp [checkedWeightedRound, h]

/-- Every accepted result is the least prefixed point of the admitted
weighted polynomial, including semirings with no general convergence bound. -/
theorem checkedWeightedRound_least [DecidableEq A]
    (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rounds : Nat) (answer : Fin n → A)
    (accepted : checkedWeightedRound R E b rounds = some answer) :
    wStep R E b answer = answer ∧
      ∀ t, VLe R (wStep R E b t) t → VLe R answer t := by
  obtain ⟨ha, stable⟩ :=
    (checkedWeightedRound_some_iff R E b rounds answer).mp accepted
  subst answer
  exact weighted_least_fixed_point R E b rounds stable

/-- Different accepted rounds cannot report different least values. -/
theorem checkedWeightedRound_unique [DecidableEq A]
    (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rounds₁ rounds₂ : Nat)
    (answer₁ answer₂ : Fin n → A)
    (accepted₁ : checkedWeightedRound R E b rounds₁ = some answer₁)
    (accepted₂ : checkedWeightedRound R E b rounds₂ = some answer₂) :
    answer₁ = answer₂ := by
  obtain ⟨ha₁, stable₁⟩ :=
    (checkedWeightedRound_some_iff R E b rounds₁ answer₁).mp accepted₁
  obtain ⟨ha₂, stable₂⟩ :=
    (checkedWeightedRound_some_iff R E b rounds₂ answer₂).mp accepted₂
  subst answer₁
  subst answer₂
  exact weighted_least_fixed_point_unique R E b rounds₁ rounds₂ stable₁ stable₂

/-- The selected acyclic graph of a max-plus critical path admits a checked
result by the same theorem as any other rank-ordered weighted polynomial. -/
theorem checkedWeightedRound_dag_bound [DecidableEq A] (R : OrderedSemiring A)
    (E : List (Edge n × A)) (b : Fin n → A) (rank : Fin n → Nat) (rounds : Nat)
    (beforeHead : ∀ ew ∈ E, ∀ p ∈ ew.1.prem, rank p < rank ew.1.head)
    (bounded : ∀ v, rank v < rounds) :
    checkedWeightedRound R E b rounds = some (wNaive R E b rounds) :=
  (checkedWeightedRound_some_iff R E b rounds _).mpr
    ⟨rfl, weighted_dag_fixed R E b rank rounds beforeHead bounded⟩

/-- A suitably large round always certifies the min-plus least fixed point,
including after edits, by evaluating the edited graph from its bottom vector. -/
theorem checkedMinPlusRound_exists (E : List (Edge n × Option Nat))
    (b : Fin n → Option Nat) :
    ∃ rounds, checkedWeightedRound minPlus E b rounds = some (wNaive minPlus E b rounds) := by
  obtain ⟨rounds, fixed⟩ := minplus_eventually_fixed E b
  exact ⟨rounds, (checkedWeightedRound_some_iff minPlus E b rounds _).mpr ⟨rfl, fixed⟩⟩

/-- Concrete execution controls for three computational semirings. The
positive cycle is rejected at the chosen round; this is not a claim that the
checker has a general divergence decision procedure. -/
example :
    (checkedWeightedRound boolean ([] : List (Edge 1 × Bool))
      (fun _ => false) 1).isSome = true := by decide

example :
    (checkedWeightedRound minPlus ([] : List (Edge 1 × Option Nat))
      (fun _ => some 5) 1).isSome = true := by decide

example :
    (checkedWeightedRound maxPlus
      ([(⟨0, [0]⟩, some 1)] : List (Edge 1 × Option Nat))
      (fun _ => some 0) 3).isNone = true := by decide

end Round2.Layer2
