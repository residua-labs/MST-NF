import MSTNF.Layers.Boolean.SCCScheduleBridge
namespace MSTNF.Boolean.SCCScheduleProducer

open Round2 Round2.Hypergraph MSTNF.Boolean.Materialize

/-- A proposed structural component schedule. The independent bridge checks
both its SCC labels and the direction of every condensation arc. -/
structure Schedule (n : Nat) where
  label : Fin n → Nat
  rank : Nat → Nat
  count : Nat

private structure Visit where
  index : Nat
  lowLink : Nat
  onStack : Bool

private structure TarjanState where
  visits : Array (Option Visit)
  nextIndex : Nat := 0
  stack : List Nat := []
  groups : List (List Nat) := []

private def TarjanState.visitAt (state : TarjanState) (vertex : Nat) : Option Visit :=
  state.visits[vertex]?.getD none

private def lowerLink (vertex link : Nat) : StateM TarjanState Unit :=
  modify fun state => { state with
    visits := state.visits.modify vertex (Option.map fun item =>
      { item with lowLink := min item.lowLink link }) }

private def popComponent (root : Nat) : List Nat → List Nat → TarjanState → TarjanState
  | [], group, state => { state with stack := [], groups := group :: state.groups }
  | vertex :: rest, group, state =>
    let group := vertex :: group
    let state := { state with visits := state.visits.modify vertex (Option.map fun item =>
      { item with onStack := false }) }
    if vertex == root then { state with stack := rest, groups := group :: state.groups }
    else popComponent root rest group state

/-- Tarjan's traversal from Lean 4.14's `Lean.Util.SCC` (Microsoft
Corporation, Apache 2.0), specialized to the finite graph's vertex indices.
Every recursive descent visits a new vertex, so the vertex count bounds depth. -/
private def visit (adjacency : Array (List Nat)) : Nat → Nat → StateM TarjanState Unit
  | 0, _ => pure ()
  | depth + 1, vertex => do
    modify fun state => { state with
      visits := state.visits.set! vertex
        (some ⟨state.nextIndex, state.nextIndex, true⟩)
      nextIndex := state.nextIndex + 1
      stack := vertex :: state.stack }
    for next in adjacency[vertex]?.getD [] do
      match (← get).visitAt next with
      | none =>
        visit adjacency depth next
        if let some item := (← get).visitAt next then lowerLink vertex item.lowLink
      | some item =>
        if item.onStack then lowerLink vertex item.index
    if let some item := (← get).visitAt vertex then
      if item.index == item.lowLink then
        modify fun state => popComponent vertex state.stack [] state

private def components (adjacency : Array (List Nat)) : List (List Nat) :=
  let traverse : StateM TarjanState Unit := do
    for vertex in List.range adjacency.size do
      if ((← get).visitAt vertex).isNone then visit adjacency adjacency.size vertex
  let (_, state) := traverse.run { visits := Array.mkArray adjacency.size none }
  state.groups.reverse

/-- Tarjan only proposes a partition. `checkedWith` checks two spanning
forests and every cross-component arc on the complete premise graph. The
least vertex in each group is the stable component label. -/
def propose (rules : Graph n) : Schedule n := Id.run do
  let arcs := SCCScheduleBridge.premiseArcs rules
  let mut adjacency : Array (List Nat) := Array.mkArray n []
  for a in arcs do
    adjacency := adjacency.modify a.source.val (a.target.val :: ·)
  let groups := components adjacency
  let mut labels := Array.mkArray n n
  for group in groups do
    let root := group.foldl min n
    for i in group do
      labels := labels.set! i root
  let label := fun (i : Fin n) => labels[i.val]!
  let mut ranks := Array.mkArray n 0
  -- Tarjan emits sink components first, so every distinct successor has a rank.
  for group in groups do
    let root := group.foldl min n
    let mut rank := 0
    for i in group do
      for j in adjacency[i]! do
        let target := labels[j]!
        if root != target then
          rank := max rank (ranks[target]! + 1)
    ranks := ranks.set! root rank
  return ⟨label, fun k => ranks[k]?.getD 0, n⟩

/-- Reconstruct the incidence arcs and check the proposed partition and ranks. -/
def check (rules : Graph n) (schedule : Schedule n) : Bool :=
  let arcs := (SCCScheduleBridge.premiseArcs rules).toArray
  let certificate := NamedSCCForest.propose arcs schedule.label
  SCCScheduleBridge.checkBridgeForest rules schedule.label schedule.rank
    schedule.count certificate

theorem checked_order {rules : Graph n} {schedule : Schedule n}
    (accepted : check rules schedule = true) :
    ComponentSolve.checkOrder rules (fun v => schedule.rank (schedule.label v))
      schedule.count = true :=
  SCCScheduleBridge.accepted_order_forest accepted

/-- No proposal is trusted until the complete graph's SCC and rank checks
accept. The returned Boolean state is then the least model of that graph. -/
def checked (rules : Graph n) (base : BVec n) :
    Except String { answer : Bits n // answer.read = closure rules base } := do
  let schedule := propose rules
  if accepted : check rules schedule = true then
    match solved : ComponentSolve.checkedSolve rules base
        (fun v => schedule.rank (schedule.label v)) schedule.count with
    | some answer =>
      return ⟨answer, ComponentSolve.accepted_equals_least solved⟩
    | none => throw "scc_schedule_solver"
  else throw "scc_schedule_invalid"

/-- Evaluate a checked SCC schedule only through ranks strictly above the
target component. The dependent result certifies each already completed port
against the independently defined global least model. -/
def checkedAbove (rules : Graph n) (base : BVec n) (schedule : Schedule n)
    (stop : Nat) : Except String
      { answer : Bits n // ∀ p, stop ≤ schedule.rank (schedule.label p) →
        answer.read p = closure rules base p } := do
  if accepted : check rules schedule = true then
    let vertexRank : Fin n → Nat := fun v => schedule.rank (schedule.label v)
    let answer := ComponentSolve.descendTo rules base vertexRank stop
      schedule.count (store empty)
    have order : ComponentSolve.checkOrder rules vertexRank schedule.count = true := by
      simpa only [vertexRank] using checked_order accepted
    have laws := ComponentSolve.checked_order order
    return ⟨answer, fun p above =>
      ComponentSolve.descendTo_exact rules base vertexRank laws.1
        schedule.count stop laws.2 p above⟩
  else throw "scc_schedule_invalid"

/-- Run one component from its completed predecessor boundary. The result
contains both states so a consumer can distinguish prior exports from the
newly solved member ports. -/
def checkedBlock (rules : Graph n) (base : BVec n) (schedule : Schedule n)
    (target : Nat) : Except String
      { states : Bits n × Bits n //
        (∀ p, schedule.rank (schedule.label p) = target →
          states.2.read p = closure rules base p) ∧
        (∀ p, schedule.rank (schedule.label p) ≠ target →
          states.2.read p = states.1.read p) } := do
  if accepted : check rules schedule = true then
    let vertexRank : Fin n → Nat := fun v => schedule.rank (schedule.label v)
    let prior := ComponentSolve.descendTo rules base vertexRank
      (target + 1) schedule.count (store empty)
    let answer := ComponentSolve.block rules base vertexRank target prior
    have order : ComponentSolve.checkOrder rules vertexRank schedule.count = true := by
      simpa only [vertexRank] using checked_order accepted
    have laws := ComponentSolve.checked_order order
    return ⟨(prior, answer.bits),
      ⟨fun p member => ComponentSolve.block_target_exact rules base vertexRank
        laws.1 schedule.count target laws.2 p member,
       fun p outside => ComponentSolve.block_other_eq rules base vertexRank
        target prior p outside⟩⟩
  else throw "scc_schedule_invalid"

private def conjunction : Graph 3 := [⟨2, [0, 1]⟩]
private def chain : Graph 3 := [⟨1, [0]⟩, ⟨2, [1]⟩]
private def cycle : Graph 3 := [⟨1, [0]⟩, ⟨0, [1]⟩, ⟨2, [1]⟩]

/-- On the chain 0 → 1 → 2, the boundary before component 1 contains
only its predecessor 0 even though the global answer contains all three. -/
private def predecessorOnly : Bool :=
  match checkedAbove chain (fun v => decide (v.val = 0)) (propose chain) 2 with
  | .ok answer => answer.val.read 0 && !answer.val.read 1 && !answer.val.read 2 &&
      closure chain (fun v => decide (v.val = 0)) 2
  | .error _ => false

#guard predecessorOnly

/-- The local step adds only component 1 to its predecessor boundary. -/
private def oneBlock : Bool :=
  match checkedBlock chain (fun v => decide (v.val = 0)) (propose chain) 1 with
  | .ok states =>
      states.val.1.read 0 && !states.val.1.read 1 && !states.val.1.read 2 &&
      states.val.2.read 0 && states.val.2.read 1 && !states.val.2.read 2
  | .error _ => false

#guard oneBlock

#guard (checked conjunction (fun v => decide (v.val = 0))).isOk
#guard (checked chain (fun v => decide (v.val = 0))).isOk
#guard (checked cycle (fun v => decide (v.val = 0))).isOk

end MSTNF.Boolean.SCCScheduleProducer
