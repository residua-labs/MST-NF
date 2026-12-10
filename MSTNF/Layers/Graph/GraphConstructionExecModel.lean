import MSTNF.Layers.Graph.GraphExecModel

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE

variable {M : ExecModel} {n : Nat}

/-- The raw graph supplies the positional input. The graph model fixes one
    checker on logical keys for the entire construction. -/
structure GraphInput (M : ExecModel) (n : Nat) where
  node : Fin n → M.Raw
  candidates : List (WitnessedRule M n)
  observed : List (ObservedArc M n) := []

structure GraphKey (M : ExecModel) (n : Nat) where
  ports : Fin n → M.Class
  candidates : List (GraphEdgeKey M)
  observed : List (GraphEdgeKey M)

structure GraphReport (M : ExecModel) (n : Nat) where
  ports : Fin n → M.Class
  admitted : List (GraphEdgeKey M)
  causes : List (GraphEdgeKey M × List (AdmissionCause M))
  observed : List (GraphEdgeKey M)

inductive GraphRefusal where
  | duplicateLogicalNode
  deriving DecidableEq

def GraphInput.carrier (raw : GraphInput M n) (check : GraphEdgeKey M → Bool) :
    Carrier M n :=
  let shape : Carrier M n := ⟨raw.node, raw.candidates, fun _ => false, raw.observed⟩
  { shape with check := fun rule => check (shape.edgeQ rule) }

def GraphInput.key (raw : GraphInput M n) : GraphKey M n :=
  let G := raw.carrier (fun _ => false)
  ⟨G.nodeQ, G.candidates.map G.edgeQ, G.observed.map G.observedArcQ⟩

def GraphKey.validPorts (key : GraphKey M n) : Prop :=
  ∀ i j, key.ports i = key.ports j → i = j

def GraphKey.admissible [DecidableEq M.Class] (key : GraphKey M n) : Bool :=
  decide (∀ i j, key.ports i = key.ports j → i = j)

def GraphKey.report (key : GraphKey M n) (check : GraphEdgeKey M → Bool) : GraphReport M n :=
  ⟨key.ports, key.candidates.filter (graphEdgeAdmitted check),
    key.candidates.map (fun e => (e, graphEdgeCauses check e)), key.observed⟩

def GraphInput.rawReport (raw : GraphInput M n) (check : GraphEdgeKey M → Bool) :
    GraphReport M n :=
  let G := raw.carrier check
  ⟨G.nodeQ, G.edges.map G.edgeQ,
    G.candidates.map (fun e => (G.edgeQ e, G.admissionCauses e)),
    G.observed.map G.observedArcQ⟩

theorem GraphInput.rawReport_eq (raw : GraphInput M n) (check : GraphEdgeKey M → Bool) :
    raw.rawReport check = raw.key.report check := by
  let G := raw.carrier check
  have project (es : List (WitnessedRule M n)) :
      (es.filter G.admitted).map G.edgeQ =
        (es.map G.edgeQ).filter (graphEdgeAdmitted check) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      have agrees : graphEdgeAdmitted check (G.edgeQ e) = G.admitted e := rfl
      cases admitted : G.admitted e <;>
        simp [List.filter_cons, List.map_cons, agrees, admitted, ih]
  have sameEdges : G.edges.map G.edgeQ =
      (G.candidates.map G.edgeQ).filter (graphEdgeAdmitted check) :=
    project G.candidates
  change GraphReport.mk G.nodeQ (G.edges.map G.edgeQ) _ _ = _
  rw [sameEdges]
  simp only [G, GraphInput.key, GraphKey.report, GraphInput.carrier, Carrier.edgeQ,
    Carrier.headQ, Carrier.premiseQs, Carrier.witnessQ, Carrier.nodeQ, Carrier.observedArcQ,
    Carrier.admissionCauses, graphEdgeCauses, List.map_map, Function.comp_def] <;> rfl

/-- For a graph with distinct logical ports, apply the existing constructor to
    every candidate in order and retain any per-candidate refusal alongside
    the admitted graph. A duplicate logical port prevents construction. -/
def graphConstructionModel (M : ExecModel) [DecidableEq M.Class] (n : Nat)
    (check : GraphEdgeKey M → Bool) : ExecModel where
  Raw := GraphInput M n
  Class := GraphKey M n
  Rep := GraphReport M n
  Residue := GraphRefusal
  Outcome := Except GraphRefusal (GraphReport M n)
  q := GraphInput.key
  evalRaw raw := if raw.key.admissible then .ok (raw.rawReport check) else .error .duplicateLogicalNode
  evalClass key := if key.admissible then .ok (key.report check) else .error .duplicateLogicalNode
  admissible := GraphKey.admissible
  sigma key := if key.admissible then some (key.report check) else none
  rho key := if key.admissible then none else some .duplicateLogicalNode

theorem graphConstructionModel_hasMSTNFProfile [DecidableEq M.Class]
    (check : GraphEdgeKey M → Bool) : hasMSTNFProfile (graphConstructionModel M n check) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro raw
    change (if raw.key.admissible then Except.ok (raw.rawReport check)
      else Except.error GraphRefusal.duplicateLogicalNode) = _
    rw [GraphInput.rawReport_eq]
    rfl
  · intro key report accepted
    change (if key.admissible then some (key.report check) else none) = some report at accepted
    change key.admissible = true
    cases admitted : key.admissible <;> simp_all
  · intro key _ refused
    change key.admissible = false at refused
    change (if key.admissible then none else some GraphRefusal.duplicateLogicalNode) ≠ none
    simp [refused]
  · intro key _ accepted
    change key.admissible = true at accepted
    change (if key.admissible then some (key.report check) else none) ≠ none
    simp [accepted]

theorem GraphInput.carrier_logical_identity [DecidableEq M.Class]
    (raw : GraphInput M n) (check : GraphEdgeKey M → Bool) :
    (raw.carrier check).LogicalIdentity ↔ raw.key.admissible = true := by
  rw [GraphKey.admissible, decide_eq_true_eq]
  constructor
  · exact And.left
  · intro distinct
    refine ⟨distinct, ?_⟩
    intro e _ f _ same
    exact congrArg check same

theorem graphConstruction_refusal_iff [DecidableEq M.Class] (key : GraphKey M n)
    (check : GraphEdgeKey M → Bool) :
    (graphConstructionModel M n check).rho key = some GraphRefusal.duplicateLogicalNode ↔
      ¬ key.validPorts := by
  have valid : key.admissible = true ↔ key.validPorts := by
    simp only [GraphKey.admissible, GraphKey.validPorts, decide_eq_true_eq]
  rw [← valid]
  cases h : key.admissible <;> simp [graphConstructionModel, h]

/-- The admitted raw graph is the logical carrier used by evaluation. -/
def GraphInput.logicalCarrier [DecidableEq M.Class]
    (raw : GraphInput M n) (check : GraphEdgeKey M → Bool)
    (admitted : raw.key.admissible = true) : LogicalCarrier M n :=
  ⟨raw.carrier check, (raw.carrier_logical_identity check).mpr admitted⟩

section Controls

local instance : DecidableEq witnessModel.Class := inferInstanceAs (DecidableEq EventClass)

private def mixedInput : GraphInput witnessModel 2 :=
  ⟨control.node, control.candidates, []⟩

/-- A mixed graph admits the valid occurrence and retains the invalid head's
    named refusal. -/
theorem mixed_graph_report :
    (graphConstructionModel witnessModel 2 (fun _ => true)).evalRaw mixedInput =
      .ok ⟨control.nodeQ, [control.edgeQ repeatedRule],
        [(control.edgeQ repeatedRule, []), (control.edgeQ refusedRule, [.head .unsafeResidue])],
        []⟩ := rfl

theorem duplicate_port_refusal :
    (graphConstructionModel witnessModel 2 (fun _ => true)).evalRaw
      { mixedInput with node := fun i => if i.val = 0 then .primary else .duplicate } =
      .error .duplicateLogicalNode := rfl

end Controls

end NfCompose.GraphLayer
