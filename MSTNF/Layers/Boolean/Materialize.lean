import MSTNF.Layers.Boolean.SeedWithdrawal
import MSTNF.Layers.Boolean.BooleanTable
namespace MSTNF.Boolean.Materialize

open Round2 Round2.Hypergraph MSTNF.Boolean.SeedWithdrawal
variable {n : Nat}

structure Withdrawal (n : Nat) where
  affected : Run n
  replay : Graph n
  answer : Run n

/-- The only rules supplied for semantic replay have a dirty head. The dirty
walk and graph filtering have a separate cost from evaluating those rules. -/
def removeSeeds (rules : Graph n) (previous : Bits n) (old drops : List (Fin n)) : Withdrawal n :=
  let region := solve (forwardArcs rules previous.read) (fun v => decide (v ∈ old ∧ v ∈ drops))
  let kept := fun v => !region.bits.read v
  let replay := dirtyGraph kept (program rules (survivors old drops))
  ⟨region, replay, solve replay (keptBase kept previous.read)⟩

theorem removeSeeds_affected (rules : Graph n) (previous : Bits n) (old drops : List (Fin n)) :
    (removeSeeds rules previous old drops).affected.bits.read = dirty rules previous.read old drops :=
  solve_exact _ _

theorem mem_replay (rules : Graph n) (previous : Bits n) (old drops : List (Fin n)) (e : Edge n) :
    e ∈ (removeSeeds rules previous old drops).replay ↔
      e ∈ program rules (survivors old drops) ∧ dirty rules previous.read old drops e.head = true := by
  simp only [removeSeeds, dirtyGraph, List.mem_filter, solve_exact,
    Bool.not_not, dirty]

theorem removeSeeds_refines (rules : Graph n) (previous : Bits n) (old drops : List (Fin n)) :
    (removeSeeds rules previous old drops).answer.bits.read = withdraw rules previous.read old drops := by
  simp only [removeSeeds, solve_exact, withdraw, repair]
  rfl

theorem removeSeeds_exact (rules : Graph n) (previous : Bits n) (old drops : List (Fin n))
    (valid : previous.read = fresh rules old) :
    (removeSeeds rules previous old drops).answer.bits.read = fresh rules (survivors old drops) :=
  (removeSeeds_refines ..).trans (withdraw_equals_fresh _ _ _ _ valid)

/-- The actual withdrawal walk marks every established bit lost by its
repaired answer. This is the producer-facing OverdeleteComplete obligation. -/
theorem removeSeeds_covers_lost (rules : Graph n) (previous : Bits n)
    (old drops : List (Fin n)) (valid : previous.read = fresh rules old)
    (v : Fin n) (was : previous.read v = true)
    (lost : (removeSeeds rules previous old drops).answer.bits.read v = false) :
    (removeSeeds rules previous old drops).affected.bits.read v = true := by
  have oldTruth : fresh rules old v = true := (congrFun valid v).symm.trans was
  have newTruth : fresh rules (survivors old drops) v = false :=
    (congrFun (removeSeeds_exact rules previous old drops valid) v).symm.trans lost
  rw [removeSeeds_affected, valid]
  exact overdelete_complete rules old drops v oldTruth newTruth

/-- The same produced region directly discharges the unchanged premise of
`repair_from_scratch` for the positive seed-deletion fragment. -/
theorem removeSeeds_repair_premise (rules : Graph n) (previous : Bits n)
    (old drops : List (Fin n)) (valid : previous.read = fresh rules old) :
    ∀ v, (!(removeSeeds rules previous old drops).affected.bits.read v) = true →
      previous.read v = closure (program rules (survivors old drops)) empty v := by
  intro v unmarked
  have dirtyFalse : dirty rules previous.read old drops v = false := by
    have exact := congrFun (removeSeeds_affected rules previous old drops) v
    rw [exact] at unmarked
    cases h : dirty rules previous.read old drops v <;> simp [h] at unmarked ⊢
  have kept : clean rules (fresh rules old) old drops v = true := by
    rw [← valid]
    simp [clean, dirtyFalse]
  exact (congrFun valid v).trans (retained_unchanged rules old drops v kept)

end MSTNF.Boolean.Materialize
