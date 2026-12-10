import MSTNF.Layers.Hyper.Hypergraph
/-! Reverse subscriptions belong to the shared layer-2 engine. Re-evaluation
replaces the complete read trace even when the reader's projected value is
unchanged. The key and reader types are abstract; no consumer is encoded here. -/

namespace MSTNF.Boolean.TraceSubscriptions

/-- Exact reverse membership for the last complete execution of each reader. -/
structure Index (Reader Key : Type) [DecidableEq Key] where
  trace : Reader → List Key
  reverse : Key → Reader → Bool
  exact : ∀ key reader, reverse key reader = decide (key ∈ trace reader)

def Index.empty [DecidableEq Key] : Index Reader Key where
  trace := fun _ => []
  reverse := fun _ _ => false
  exact := by intro _ _; rfl

/-- Replace one complete read trace, removing all its stale reverse edges. -/
def Index.replace [DecidableEq Reader] [DecidableEq Key]
    (old : Index Reader Key) (target : Reader) (newTrace : List Key) :
    Index Reader Key where
  trace := fun reader => if reader = target then newTrace else old.trace reader
  reverse := fun key reader =>
    if reader = target then decide (key ∈ newTrace) else old.reverse key reader
  exact := by
    intro key reader
    by_cases h : reader = target
    · simp [h]
    · simpa [h] using old.exact key reader

theorem Index.replace_target [DecidableEq Reader] [DecidableEq Key]
    (old : Index Reader Key) (target : Reader) (newTrace : List Key) (key : Key) :
    (old.replace target newTrace).reverse key target = decide (key ∈ newTrace) := by
  simp [Index.replace]

theorem Index.replace_other [DecidableEq Reader] [DecidableEq Key]
    (old : Index Reader Key) (target reader : Reader) (newTrace : List Key)
    (different : reader ≠ target) (key : Key) :
    (old.replace target newTrace).reverse key reader = old.reverse key reader := by
  simp [Index.replace, different]

/-- A reader carries its projected value and its independent read trace. -/
structure Readers (Reader Key Value : Type) [DecidableEq Key] where
  value : Reader → Value
  index : Index Reader Key

/-- A completed execution installs both its value and its entire read trace. -/
def Readers.rerun [DecidableEq Reader] [DecidableEq Key]
    (old : Readers Reader Key Value) (target : Reader)
    (newValue : Value) (newTrace : List Key) : Readers Reader Key Value where
  value := fun reader => if reader = target then newValue else old.value reader
  index := old.index.replace target newTrace

theorem Readers.rerun_target [DecidableEq Reader] [DecidableEq Key]
    (old : Readers Reader Key Value) (target : Reader)
    (newValue : Value) (newTrace : List Key) (key : Key) :
    (old.rerun target newValue newTrace).value target = newValue ∧
    (old.rerun target newValue newTrace).index.reverse key target =
      decide (key ∈ newTrace) := by
  constructor
  · simp [Readers.rerun]
  · exact old.index.replace_target target newTrace key

/-- Value cutoff licenses skipping value propagation, never skipping read
replacement. This holds even for an equal projected answer. -/
theorem Readers.equal_value_refreshes_trace [DecidableEq Reader]
    [DecidableEq Key] (old : Readers Reader Key Value) (target : Reader)
    (newTrace : List Key) (key : Key) :
    (old.rerun target (old.value target) newTrace).value target = old.value target ∧
    (old.rerun target (old.value target) newTrace).index.reverse key target =
      decide (key ∈ newTrace) := by
  exact old.rerun_target target (old.value target) newTrace key

theorem Readers.rerun_other [DecidableEq Reader] [DecidableEq Key]
    (old : Readers Reader Key Value) (target reader : Reader)
    (newValue : Value) (newTrace : List Key) (different : reader ≠ target)
    (key : Key) :
    (old.rerun target newValue newTrace).value reader = old.value reader ∧
    (old.rerun target newValue newTrace).index.reverse key reader =
      old.index.reverse key reader := by
  constructor
  · simp [Readers.rerun, different]
  · exact old.index.replace_other target reader newTrace different key

private def oldRule : Round2.Hypergraph.Graph 3 := [⟨2, [0]⟩]
private def newRule : Round2.Hypergraph.Graph 3 := [⟨2, [1]⟩]
private def bothSeeds : Round2.BVec 3 :=
  fun v => decide (v = 0 ∨ v = 1)
private def onlyOldSeed : Round2.BVec 3 :=
  fun v => decide (v = 0)

private def before : Readers Nat (Fin 3) Bool where
  value := fun _ => Round2.Hypergraph.closure oldRule bothSeeds 2
  index := (Index.empty : Index Nat (Fin 3)).replace 7 [0]

private def after := before.rerun 7 (Round2.Hypergraph.closure newRule bothSeeds 2) [1]

-- Control: x <- a becomes x <- b. Equal truth does not preserve the old read;
-- withdrawing b next falsifies x, while another reader's index is untouched.
#guard before.value 7 == true
#guard after.value 7 == true
#guard after.index.reverse 0 7 == false
#guard after.index.reverse 1 7 == true
#guard after.index.reverse 1 8 == false
#guard Round2.Hypergraph.closure newRule onlyOldSeed 2 == false

/-- Full local transition: the equal answer does not keep the old
subscription, and deletion of the newly read seed changes the fresh answer. -/
theorem equal_value_refreshes_trace_control :
    before.value 7 = true ∧
    after.value 7 = true ∧
    after.index.reverse 0 7 = false ∧
    after.index.reverse 1 7 = true ∧
    Round2.Hypergraph.closure newRule onlyOldSeed 2 = false := by
  decide

end MSTNF.Boolean.TraceSubscriptions
