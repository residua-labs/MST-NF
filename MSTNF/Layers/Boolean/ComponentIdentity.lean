import Std
/-!
Logical identities for finite hypergraph components. Component enumeration
may change with a schedule. A rule retains its witness and the positions and
multiplicities of its premise ports. Reads and exports use public port names.
-/

namespace MSTNF.ComponentIdentity

structure NamedRule (Port Witness : Type) where
  head : Port
  premises : List Port
  witness : Witness

structure Presentation (Port Witness : Type) where
  members : List Port
  rules : List (NamedRule Port Witness)
  uniqueMembers : members.Nodup
  headOwned : ∀ rule ∈ rules, rule.head ∈ members

def SameStructure (left right : Presentation Port Witness) : Prop :=
  left.members.Perm right.members ∧ left.rules.Perm right.rules

def structureSetoid (Port Witness : Type) : Setoid (Presentation Port Witness) where
  r := SameStructure
  iseqv :=
    ⟨fun s => ⟨List.Perm.refl s.members, List.Perm.refl s.rules⟩,
     fun h => ⟨h.1.symm, h.2.symm⟩,
     fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

abbrev StructureId (Port Witness : Type) := Quotient (structureSetoid Port Witness)

def Presentation.structureId (s : Presentation Port Witness) : StructureId Port Witness :=
  Quotient.mk _ s

/-- Order of member and rule enumeration is immaterial. The rule permutation
compares whole rule occurrences, retaining both their witnesses and ordered
premise lists. -/
theorem structureId_eq_iff (left right : Presentation Port Witness) :
    left.structureId = right.structureId ↔ SameStructure left right := by
  constructor
  · exact Quotient.exact
  · exact @Quotient.sound _ (structureSetoid Port Witness) left right

def Presentation.external (s : Presentation Port Witness) (port : Port) : Prop :=
  port ∉ s.members ∧ ∃ rule ∈ s.rules, port ∈ rule.premises

theorem SameStructure.external_iff {left right : Presentation Port Witness}
    (same : SameStructure left right) (port : Port) :
    left.external port ↔ right.external port := by
  simp only [Presentation.external, same.1.mem_iff, same.2.mem_iff]

def StructureId.externalPort (s : StructureId Port Witness) (port : Port) : Prop :=
  Quotient.lift (fun p => p.external port)
    (fun _ _ same => propext (SameStructure.external_iff same port)) s

@[simp] theorem externalPort_structureId (s : Presentation Port Witness) (port : Port) :
    s.structureId.externalPort port ↔ s.external port :=
  Iff.rfl

/-- The consumer declares the observation type, which can distinguish a
reported absence or missing evidence from a port outside the export. -/
structure PortExport (Port Projection Observation : Type) where
  projection : Projection
  atPort : Port → Option Observation

def PortExport.onMembers [DecidableEq Port] (projection : Projection)
    (members : List Port) (observe : Port → Observation) :
    PortExport Port Projection Observation :=
  ⟨projection, fun port => if port ∈ members then some (observe port) else none⟩

theorem portExport_eq_iff (left right : PortExport Port Projection Observation) :
    left = right ↔ left.projection = right.projection ∧ ∀ port, left.atPort port = right.atPort port := by
  cases left
  cases right
  simp [funext_iff]

/-- For a fixed projection, a shared public port keeps the same observation
across changes to component membership whenever its projected value agrees. -/
theorem shared_port_observation [DecidableEq Port] (projection : Projection)
    {left right : List Port} {observeLeft observeRight : Port → Observation} {port : Port}
    (inLeft : port ∈ left) (inRight : port ∈ right)
    (same : observeLeft port = observeRight port) :
    (PortExport.onMembers projection left observeLeft).atPort port =
      (PortExport.onMembers projection right observeRight).atPort port := by
  simp [PortExport.onMembers, inLeft, inRight, same]

/-- `directReads projection port` contains the observation when this
evaluation reads that named predecessor port. Execution parameters include
local base facts and limits whenever they affect evaluation. -/
structure EvaluationRequest
    (Port Witness Projection Observation Algebra Semantics Parameters : Type) where
  structureId : StructureId Port Witness
  directReads : Projection → Port → Option Observation
  algebra : Algebra
  semantics : Semantics
  parameters : Parameters
  predecessorOnly : ∀ projection port value, directReads projection port = some value →
    structureId.externalPort port

theorem evaluationRequest_eq_iff
    (left right : EvaluationRequest Port Witness Projection Observation Algebra Semantics Parameters) :
    left = right ↔
      left.structureId = right.structureId ∧
      (∀ projection port, left.directReads projection port = right.directReads projection port) ∧
      left.algebra = right.algebra ∧ left.semantics = right.semantics ∧
      left.parameters = right.parameters := by
  cases left
  cases right
  simp [funext_iff]

section Controls

private def original : Presentation Nat Nat where
  members := [0, 1]
  rules := [⟨0, [1, 2, 1], 3⟩, ⟨1, [], 4⟩]
  uniqueMembers := by decide
  headOwned := by simp

private def reversedEnumeration : Presentation Nat Nat where
  members := [1, 0]
  rules := original.rules.reverse
  uniqueMembers := by decide
  headOwned := by simp [original]

private def reorderedPremises : Presentation Nat Nat where
  members := original.members
  rules := [⟨0, [2, 1, 1], 3⟩, ⟨1, [], 4⟩]
  uniqueMembers := original.uniqueMembers
  headOwned := by simp [original]

example : original.structureId = reversedEnumeration.structureId :=
  (structureId_eq_iff _ _).mpr ⟨List.Perm.swap _ _ _, List.Perm.swap _ _ _⟩

example : original.structureId ≠ reorderedPremises.structureId := by
  intro same
  have h : original.rules.Perm reorderedPremises.rules := ((structureId_eq_iff _ _).mp same).2
  have rule : (⟨0, [1, 2, 1], 3⟩ : NamedRule Nat Nat) ∈ reorderedPremises.rules :=
    h.mem_iff.mp (by simp [original])
  simp [reorderedPremises] at rule

end Controls

end MSTNF.ComponentIdentity
