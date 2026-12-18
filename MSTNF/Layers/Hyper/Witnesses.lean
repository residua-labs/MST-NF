import MSTNF.Layers.Hyper.Hypergraph

namespace Round2.MSTNFWitnesses

open Round2 Round2.Hypergraph

def shardL : BVec 2 := fun i => i.val == 0
def shardR : BVec 2 := fun i => i.val == 1
def andEdge : Edge 2 := ⟨0,[0,1]⟩

theorem union_creates_new_admission :
    enabled shardL andEdge = false ∧ enabled shardR andEdge = false ∧
    enabled (union shardL shardR) andEdge = true := by decide

/-- Even a read of ONE local premise can be nonmonotone when it asks absence. -/
theorem absence_read_is_not_monotone :
    Included (fun _ : Fin 1 => false) (fun _ => true) ∧
    (!(false : Bool)) = true ∧ (!(true : Bool)) = false := by
  refine ⟨?_,rfl,rfl⟩
  intro i h; cases h

def globalGate (s : BVec 2) : Bool := !(s 0 || s 1)

theorem global_gate_can_retract :
    Included (empty : BVec 2) shardR ∧ globalGate empty = true ∧ globalGate shardR = false := by
  exact ⟨empty_le shardR,rfl,rfl⟩

theorem arbitrary_fixed_point_not_least :
    step ([] : Graph 1) empty (fun _ => true) = (fun _ => true) ∧
    closure ([] : Graph 1) empty 0 = false := by
  constructor
  · funext v
    exact (step_infl ([] : Graph 1) empty (fun _ => true)) v rfl
  · rfl

def chainEdges : Graph 3 := [⟨1, [0]⟩, ⟨2, [1]⟩]
def chainSeed : BVec 3 := fun i => i.val == 0

/-- The seed and two edge firings require three synchronous rounds. -/
theorem rcc_nontrivial_three_rounds :
    iterate (step chainEdges chainSeed) empty 2 2 = false ∧
    closure chainEdges chainSeed 2 = true := by decide

theorem T_local_ranks_not_joint :
    (∃ r : Fin 2 → Nat, r 0 < r 1) ∧
    (∃ r : Fin 2 → Nat, r 1 < r 0) ∧
    ¬ (∃ r : Fin 2 → Nat, r 0 < r 1 ∧ r 1 < r 0) := by
  refine ⟨⟨fun i => i.val,by decide⟩,⟨fun i => 1-i.val,by decide⟩,?_⟩
  rintro ⟨r,h0,h1⟩; omega

theorem O_writes_do_not_commute :
    ((fun _ : Bool => true) ((fun _ : Bool => false) true)) ≠
      ((fun _ : Bool => false) ((fun _ : Bool => true) true)) := by decide

/-- Preserving every local constraint preserves their simultaneous satisfaction. -/
theorem reuse_join_preservation (constraint : I → A → Prop) (transform : A → A)
    (preserves : ∀ i v, constraint i v → constraint i (transform v))
    (v : A) (valid : ∀ i, constraint i v) : ∀ i, constraint i (transform v) :=
  fun i => preserves i v (valid i)

#print axioms union_creates_new_admission
#print axioms absence_read_is_not_monotone
#print axioms arbitrary_fixed_point_not_least
#print axioms rcc_nontrivial_three_rounds
#print axioms T_local_ranks_not_joint
#print axioms O_writes_do_not_commute
#print axioms reuse_join_preservation

end Round2.MSTNFWitnesses
