import MSTNF.Layers.Boolean.NamedSCC
import MSTNF.Layers.Boolean.NamedSCCForest
import MSTNF.Layers.Boolean.ComponentSolve
namespace MSTNF.Boolean.SCCScheduleBridge

open Round2 Round2.Hypergraph MSTNF.Boolean.Materialize
open MSTNF.Boolean.NamedCone

variable {n : Nat}

/-- The dependency arcs of a hypergraph. They describe structural reachability;
the original hyperedges, including all their premises, remain the solve input. -/
def premiseArcs (rules : Graph n) : List (Arc n) :=
  rules.flatMap fun e => e.prem.map fun p => ⟨p, e.head⟩

theorem premiseArc_mem {rules : Graph n} {e : Edge n} {p : Fin n}
    (he : e ∈ rules) (hp : p ∈ e.prem) :
    (⟨p, e.head⟩ : Arc n) ∈ premiseArcs rules := by
  unfold premiseArcs
  apply List.mem_flatMap.mpr
  refine ⟨e, he, ?_⟩
  apply List.mem_map.mpr
  exact ⟨p, hp, rfl⟩

/-- Check a bounded reverse topological rank of the condensation graph. Ranks
are constant within a label and strictly decrease from a premise component
to a distinct head component. -/
def checkCondensationRank (rules : Graph n) (label : Fin n → Nat)
    (rank : Nat → Nat) (count : Nat) : Bool :=
  decide (count ≤ n) &&
    SCCBound.allFin n (fun v => decide (rank (label v) < count)) &&
    (premiseArcs rules).all (fun a =>
      decide (label a.source = label a.target ∨
        rank (label a.target) < rank (label a.source)))

theorem checked_rank_is_order {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat}
    (checked : checkCondensationRank rules label rank count = true) :
    ComponentSolve.checkOrder rules (fun v => rank (label v)) count = true := by
  simp only [checkCondensationRank, Bool.and_eq_true, SCCBound.allFin_eq_true, decide_eq_true_eq,
    List.all_eq_true] at checked
  rcases checked with ⟨⟨cap, bounded⟩, arcRank⟩
  simp only [ComponentSolve.checkOrder, Bool.and_eq_true, SCCBound.allFin_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨⟨cap, bounded⟩, ?_⟩
  intro e he p hp
  rcases arcRank ⟨p, e.head⟩ (premiseArc_mem he hp) with same | strict
  · simp [same]
  · exact Nat.le_of_lt strict

/-- Both checks are against the same input graph. SCC acceptance identifies
the structural components; the separate rank check certifies their schedule. -/
def checkBridge (rules : Graph n) (label : Fin n → Nat)
    (rank : Nat → Nat) (count : Nat) : Bool :=
  NamedSCC.checkCandidate (premiseArcs rules) label &&
    checkCondensationRank rules label rank count

theorem accepted_scc_exact {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat}
    (accepted : checkBridge rules label rank count = true) (i j : Fin n) :
    label i = label j ↔
      Reach (premiseArcs rules) [i] j ∧ Reach (premiseArcs rules) [j] i := by
  simp only [checkBridge, Bool.and_eq_true] at accepted
  exact NamedSCC.checkCandidate_exact (premiseArcs rules) label
    accepted.1 i j

theorem accepted_order {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat}
    (accepted : checkBridge rules label rank count = true) :
    ComponentSolve.checkOrder rules (fun v => rank (label v)) count = true := by
  simp only [checkBridge, Bool.and_eq_true] at accepted
  exact checked_rank_is_order accepted.2

/-- The scalable structural check uses two indexed spanning forests and a
strict rank on every cross-component arc. The arc array is always reconstructed
from the complete admitted graph. -/
def checkBridgeForest (rules : Graph n) (label : Fin n → Nat)
    (rank : Nat → Nat) (count : Nat)
    (certificate : NamedSCCForest.Certificate n (premiseArcs rules).toArray.size) : Bool :=
  NamedSCCForest.check (premiseArcs rules).toArray label rank certificate &&
    checkCondensationRank rules label rank count

theorem accepted_scc_exact_forest {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat}
    {certificate : NamedSCCForest.Certificate n (premiseArcs rules).toArray.size}
    (accepted : checkBridgeForest rules label rank count certificate = true)
    (i j : Fin n) :
    label i = label j ↔
      Reach (premiseArcs rules) [i] j ∧ Reach (premiseArcs rules) [j] i := by
  simp only [checkBridgeForest, Bool.and_eq_true] at accepted
  simpa using NamedSCCForest.accepted_exact accepted.1 i j

theorem accepted_order_forest {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat}
    {certificate : NamedSCCForest.Certificate n (premiseArcs rules).toArray.size}
    (accepted : checkBridgeForest rules label rank count certificate = true) :
    ComponentSolve.checkOrder rules (fun v => rank (label v)) count = true := by
  simp only [checkBridgeForest, Bool.and_eq_true] at accepted
  exact checked_rank_is_order accepted.2

/-- A checked SCC schedule runs the original AND hyperedges and returns their
least Boolean model. This is conditional on both executable checks accepting. -/
theorem accepted_least_model {rules : Graph n} {label : Fin n → Nat}
    {rank : Nat → Nat} {count : Nat} (base : BVec n)
    (accepted : checkBridge rules label rank count = true) :
    ∃ answer : Bits n,
      ComponentSolve.checkedSolve rules base (fun v => rank (label v)) count =
        some answer ∧
      answer.read = closure rules base ∧
      Saturated rules base answer.read ∧
      ∀ t, Saturated rules base t → Included answer.read t := by
  let vertexRank : Fin n → Nat := fun v => rank (label v)
  let answer := ComponentSolve.descend rules base vertexRank count (store empty)
  have order : ComponentSolve.checkOrder rules vertexRank count = true := by
    simpa only [vertexRank] using accepted_order accepted
  have solved : ComponentSolve.checkedSolve rules base vertexRank count =
      some answer := by
    simp [ComponentSolve.checkedSolve, order, answer]
  refine ⟨answer, ?_, ?_, ?_⟩
  · exact solved
  · exact ComponentSolve.accepted_equals_least solved
  · exact ComponentSolve.accepted_least_fixed_point solved

/-- An exact SCC labeling by itself does not validate a proposed rank. -/
private def oneWay : Graph 2 := [⟨1, [0]⟩]

theorem scc_alone_does_not_schedule :
    NamedSCC.checkCandidate (premiseArcs oneWay) (fun v => v.val) = true ∧
    ComponentSolve.checkOrder oneWay (fun v => v.val) 2 = false := by
  decide

/-- The structural arcs of a two-premise rule are separate, while the solve
still requires both premises to derive the head. -/
private def andRule : Graph 3 := [⟨2, [0, 1]⟩]

private def andRank (component : Nat) : Nat :=
  if component = 2 then 0 else 1

theorem and_rule_bridge_accepts :
    checkBridge andRule (fun v => v.val) andRank 2 = true := by
  decide

theorem and_rule_keeps_conjunction :
    closure andRule (fun v => decide (v.val = 0)) (2 : Fin 3) = false ∧
    closure andRule (fun v => decide (v.val = 0 ∨ v.val = 1)) (2 : Fin 3) = true := by
  decide

end MSTNF.Boolean.SCCScheduleBridge
