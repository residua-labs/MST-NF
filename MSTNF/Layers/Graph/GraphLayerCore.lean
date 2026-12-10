import MSTNF.Layers.Graph.Capabilities
import MSTNF.Layers.Hyper.AdmissionRule
/-!
The first shared Layer 1 carrier. A node is a raw execution with the pinned
MST-NF class identity `q` and its representative `sigma`. A rule retains the
existing checked candidate's ordered premise ports and adds a raw witness.
The rule identity includes the head class, the full ordered premise-class
list, and the witness class. These are logical identities; no physical hash
binding or graph-object codec is asserted here.
-/

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.AdmissionGraph

/-- The existing admission candidate, with a separate witnessed execution. -/
structure WitnessedRule (M : ExecModel) (n : Nat) where
  rule : Candidate n
  witness : M.Raw

/-- A dependency observed in a source record. `origin` identifies the record
that exposed this arc; it is not an admission witness. The instance must bind
the arc to that record before using the topology in a query. -/
structure ObservedArc (M : ExecModel) (n : Nat) where
  edge : Round2.Hypergraph.Edge n
  origin : M.Raw

/-- A finite logical node table, checked candidate rules, and observed
dependency topology. A missing dependency can be observed without inventing
the evidence and checker premises required to admit an execution rule. -/
structure Carrier (M : ExecModel) (n : Nat) where
  node : Fin n → M.Raw
  candidates : List (WitnessedRule M n)
  check : WitnessedRule M n → Bool
  observed : List (ObservedArc M n) := []

def Carrier.nodeQ (G : Carrier M n) (i : Fin n) : M.Class :=
  M.q (G.node i)

def Carrier.nodeSigma (G : Carrier M n) (i : Fin n) : Option M.Rep :=
  M.sigma (G.nodeQ i)

def Carrier.nodeRho (G : Carrier M n) (i : Fin n) : Option M.Residue :=
  M.rho (G.nodeQ i)

def Carrier.headQ (G : Carrier M n) (e : WitnessedRule M n) : M.Class :=
  G.nodeQ e.rule.target

def Carrier.premiseQs (G : Carrier M n) (e : WitnessedRule M n) : List M.Class :=
  e.rule.edge.prem.map G.nodeQ

def Carrier.witnessQ (_G : Carrier M n) (e : WitnessedRule M n) : M.Class :=
  M.q e.witness

/-- The edge's own logical q retains port order and repetitions. -/
def Carrier.edgeQ (G : Carrier M n) (e : WitnessedRule M n) :
    M.Class × List M.Class × M.Class :=
  (G.headQ e, G.premiseQs e, G.witnessQ e)

/-- Within one carrier, a logical node q identifies its port and a logical
edge q determines the check on every occurrence in the candidate list. -/
def Carrier.LogicalIdentity (G : Carrier M n) : Prop :=
  (∀ i j, G.nodeQ i = G.nodeQ j → i = j) ∧
    ∀ e ∈ G.candidates, ∀ f ∈ G.candidates,
      G.edgeQ e = G.edgeQ f → G.check e = G.check f

def Carrier.checkLogicalIdentity [DecidableEq M.Class] (G : Carrier M n) : Bool :=
  decide (∀ i j, G.nodeQ i = G.nodeQ j → i = j) &&
    G.candidates.all (fun e => G.candidates.all (fun f =>
      decide (G.edgeQ e = G.edgeQ f → G.check e = G.check f)))

theorem Carrier.checkLogicalIdentity_iff [DecidableEq M.Class] (G : Carrier M n) :
    G.checkLogicalIdentity = true ↔ G.LogicalIdentity := by
  simp only [Carrier.checkLogicalIdentity, Carrier.LogicalIdentity, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true]

/-- The carrier of a graph whose public ports and candidate identities are
logical q's. The positional kernel is shared with the existing adapters. -/
structure LogicalCarrier (M : ExecModel) (n : Nat) where
  carrier : Carrier M n
  identity : carrier.LogicalIdentity

def Carrier.toLogical? [DecidableEq M.Class] (G : Carrier M n) :
    Option (LogicalCarrier M n) :=
  if accepted : G.checkLogicalIdentity = true then
    some ⟨G, (G.checkLogicalIdentity_iff).mp accepted⟩
  else none

/-- A positional result on a logical carrier determines one value per node q. -/
theorem LogicalCarrier.node_value_eq (G : LogicalCarrier M n)
    (value : Fin n → A) {i j : Fin n} (same : G.carrier.nodeQ i = G.carrier.nodeQ j) :
    value i = value j :=
  congrArg value (G.identity.1 i j same)

/-- A check alone does not admit an edge: both the head and witness classes
must pass the pinned model's admission predicate. -/
def Carrier.admitted (G : Carrier M n) (e : WitnessedRule M n) : Bool :=
  (G.check e && M.admissible (G.headQ e)) && M.admissible (G.witnessQ e)

/-- Admission factors through edge q within the checked candidate list. -/
theorem LogicalCarrier.admitted_eq (G : LogicalCarrier M n)
    {e f : WitnessedRule M n} (he : e ∈ G.carrier.candidates)
    (hf : f ∈ G.carrier.candidates) (same : G.carrier.edgeQ e = G.carrier.edgeQ f) :
    G.carrier.admitted e = G.carrier.admitted f := by
  have head : G.carrier.headQ e = G.carrier.headQ f := congrArg Prod.fst same
  have witness : G.carrier.witnessQ e = G.carrier.witnessQ f :=
    congrArg (fun q => q.2.2) same
  simp only [Carrier.admitted, G.identity.2 e he f hf same, head, witness]

def Carrier.edges (G : Carrier M n) : List (WitnessedRule M n) :=
  G.candidates.filter G.admitted

/-- Projection to the established Boolean hypergraph keeps all premise ports. -/
def Carrier.hyperedges (G : Carrier M n) : Round2.Hypergraph.Graph n :=
  G.edges.map (fun e => e.rule.edge)

/-- The observed topology is a separate projection of the same q-indexed
nodes. It carries no execution admission conclusion. -/
def Carrier.observedEdges (G : Carrier M n) : Round2.Hypergraph.Graph n :=
  G.observed.map ObservedArc.edge

def Carrier.observedArcQ (G : Carrier M n) (arc : ObservedArc M n) :
    M.Class × List M.Class × M.Class :=
  (G.nodeQ arc.edge.head, arc.edge.prem.map G.nodeQ, M.q arc.origin)

theorem observed_edge_has_origin (G : Carrier M n)
    (edge : Round2.Hypergraph.Edge n) (h : edge ∈ G.observedEdges) :
    ∃ arc ∈ G.observed, arc.edge = edge := by
  exact List.mem_map.mp h

theorem admitted_parts (G : Carrier M n) (e : WitnessedRule M n)
    (h : G.admitted e = true) :
    G.check e = true ∧ M.admissible (G.headQ e) = true ∧
      M.admissible (G.witnessQ e) = true := by
  have hOuter := NfCompose.bool_and_true h
  have hInner := NfCompose.bool_and_true hOuter.1
  exact ⟨hInner.1, hInner.2, hOuter.2⟩

theorem emitted_is_checked (G : Carrier M n) (e : WitnessedRule M n)
    (h : e ∈ G.edges) :
    e ∈ G.candidates ∧ G.check e = true := by
  have hm := List.mem_filter.mp h
  exact ⟨hm.1, (admitted_parts G e hm.2).1⟩

theorem admitted_head_has_representative (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n)
    (h : G.admitted e = true) :
    ∃ rep : M.Rep, G.nodeSigma e.rule.target = some rep := by
  have hActive : activeClass M (G.headQ e) :=
    ⟨G.node e.rule.target, rfl⟩
  have hAdmit := (admitted_parts G e h).2.1
  have hSome := (NfCompose.parts profile).rep (G.headQ e) hActive hAdmit
  cases hs : G.nodeSigma e.rule.target with
  | none =>
    exact False.elim (hSome hs)
  | some rep =>
    exact ⟨rep, rfl⟩

theorem admitted_witness_has_representative (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n)
    (h : G.admitted e = true) :
    ∃ rep : M.Rep, M.sigma (G.witnessQ e) = some rep := by
  have hActive : activeClass M (G.witnessQ e) := ⟨e.witness, rfl⟩
  have hAdmit := (admitted_parts G e h).2.2
  have hSome := (NfCompose.parts profile).rep (G.witnessQ e) hActive hAdmit
  cases hs : M.sigma (G.witnessQ e) with
  | none =>
    exact False.elim (hSome hs)
  | some rep =>
    exact ⟨rep, rfl⟩

/-- A rejected candidate has a typed residue at its active head class. -/
theorem refused_head_has_residue (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n)
    (h : M.admissible (G.headQ e) = false) :
    ∃ residue : M.Residue, G.nodeRho e.rule.target = some residue := by
  have hActive : activeClass M (G.headQ e) :=
    ⟨G.node e.rule.target, rfl⟩
  have hSome := (NfCompose.parts profile).residue (G.headQ e) hActive h
  cases hr : G.nodeRho e.rule.target with
  | none =>
    exact False.elim (hSome hr)
  | some residue =>
    exact ⟨residue, rfl⟩

theorem refused_witness_has_residue (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n)
    (h : M.admissible (G.witnessQ e) = false) :
    ∃ residue : M.Residue, M.rho (G.witnessQ e) = some residue := by
  have hSome := (NfCompose.parts profile).residue (G.witnessQ e) ⟨e.witness, rfl⟩ h
  cases hr : M.rho (G.witnessQ e) with
  | none => exact False.elim (hSome hr)
  | some residue => exact ⟨residue, rfl⟩

inductive AdmissionCause (M : ExecModel) where
  | checkerRejected
  | head (residue : M.Residue)
  | witness (residue : M.Residue)

/-- Admission causes in checker, head, witness order, preserving all simultaneous
failures. A residue at an admissible class can describe a bounded evaluation. -/
def Carrier.admissionCauses (G : Carrier M n) (e : WitnessedRule M n) :
    List (AdmissionCause M) :=
  (if G.check e then [] else [.checkerRejected]) ++
    (if M.admissible (G.headQ e) then []
      else (M.rho (G.headQ e)).toList.map AdmissionCause.head) ++
    (if M.admissible (G.witnessQ e) then []
      else (M.rho (G.witnessQ e)).toList.map AdmissionCause.witness)

def Carrier.refutesAdmission (G : Carrier M n) (e : WitnessedRule M n) :
    AdmissionCause M → Prop
  | .checkerRejected => G.check e = false
  | .head residue =>
    M.admissible (G.headQ e) = false ∧ M.rho (G.headQ e) = some residue
  | .witness residue =>
    M.admissible (G.witnessQ e) = false ∧ M.rho (G.witnessQ e) = some residue

theorem mem_admissionCauses_iff (G : Carrier M n) (e : WitnessedRule M n)
    (cause : AdmissionCause M) :
    cause ∈ G.admissionCauses e ↔ G.refutesAdmission e cause := by
  cases cause <;>
    simp [Carrier.admissionCauses, Carrier.refutesAdmission, List.mem_map, Option.mem_def]

/-- The edge diagnostics preserve the Layer 0 interpretation of named causes
when the underlying model supplies that capability. -/
theorem admissionCause_sound (G : Carrier M n) (e : WitnessedRule M n)
    {Refutes : M.Residue → M.Class → Prop} (named : NamedRefusalProfile M Refutes)
    (cause : AdmissionCause M) (member : cause ∈ G.admissionCauses e) :
    match cause with
    | .checkerRejected => G.check e = false
    | .head residue => Refutes residue (G.headQ e)
    | .witness residue => Refutes residue (G.witnessQ e) := by
  have diagnostic := (mem_admissionCauses_iff G e cause).mp member
  cases cause with
  | checkerRejected => exact diagnostic
  | head residue =>
      exact named.named_refusal _ residue ⟨G.node e.rule.target, rfl⟩ diagnostic.2
  | witness residue =>
      exact named.named_refusal _ residue ⟨e.witness, rfl⟩ diagnostic.2

theorem admissionCauses_eq_nil_iff (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n) :
    G.admissionCauses e = [] ↔ G.admitted e = true := by
  constructor
  · intro empty
    have absent (cause : AdmissionCause M) : ¬ G.refutesAdmission e cause := by
      intro refutes
      have member := (mem_admissionCauses_iff G e cause).mpr refutes
      simp [empty] at member
    have hc : G.check e = true := by
      cases h : G.check e with
      | false => exact False.elim (absent .checkerRejected h)
      | true => rfl
    have hh : M.admissible (G.headQ e) = true := by
      cases h : M.admissible (G.headQ e) with
      | false =>
        obtain ⟨r, hr⟩ := refused_head_has_residue G profile e h
        exact False.elim (absent (.head r) ⟨h, hr⟩)
      | true => rfl
    have hw : M.admissible (G.witnessQ e) = true := by
      cases h : M.admissible (G.witnessQ e) with
      | false =>
        obtain ⟨r, hr⟩ := refused_witness_has_residue G profile e h
        exact False.elim (absent (.witness r) ⟨h, hr⟩)
      | true => rfl
    simp [Carrier.admitted, hc, hh, hw]
  · intro admitted
    obtain ⟨hc, hh, hw⟩ := admitted_parts G e admitted
    simp [Carrier.admissionCauses, hc, hh, hw]

theorem mem_edges_iff_admissionCauses_eq_nil (G : Carrier M n)
    (profile : hasMSTNFProfile M) (e : WitnessedRule M n) :
    e ∈ G.edges ↔ e ∈ G.candidates ∧ G.admissionCauses e = [] := by
  rw [admissionCauses_eq_nil_iff G profile e]
  exact List.mem_filter

/-- The established Boolean engine still reads the checker as an ordinary
positive premise, rather than as hidden checker authority. -/
theorem enabled_requires_checker (e : WitnessedRule M n) (s : Round2.BVec n)
    (h : Round2.Hypergraph.enabled s e.rule.edge = true) :
    s e.rule.checker = true :=
  Round2.AdmissionGraph.checker_is_required e.rule s h

/-- Projection to the existing graph loses no ordered or repeated ports. -/
theorem emitted_port_order (G : Carrier M n) (edge : Round2.Hypergraph.Edge n)
    (h : edge ∈ G.hyperedges) :
    ∃ e ∈ G.edges,
      edge.head = e.rule.target ∧
      edge.prem = [e.rule.source, e.rule.evidence, e.rule.checker] ++ e.rule.extra ∧
      G.premiseQs e = edge.prem.map G.nodeQ := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  refine ⟨e, he, rfl, rfl, ?_⟩
  rfl

/-! A concrete nonempty control: the pinned witness model admits the first
rule with five ordered, repeated ports and refuses the second rule. -/

def repeatedRule : WitnessedRule witnessModel 2 :=
  ⟨⟨0, 0, 0, 0, [0, 0]⟩, .primary⟩

def refusedRule : WitnessedRule witnessModel 2 :=
  ⟨⟨0, 0, 0, 1, []⟩, .primary⟩

def control : Carrier witnessModel 2 where
  node := fun i => if i.val = 0 then .primary else .unsafeEvt
  candidates := [repeatedRule, refusedRule]
  check := fun _ => true

theorem control_admits_repeated : control.admitted repeatedRule = true := by
  decide

theorem control_refuses_rejected : control.admitted refusedRule = false := by
  decide

theorem control_keeps_repeated_ports :
    repeatedRule.rule.edge.prem = ([0, 0, 0, 0, 0] : List (Fin 2)) := by
  rfl

theorem control_admitted_has_sigma :
    ∃ rep : witnessModel.Rep,
      control.nodeSigma repeatedRule.rule.target = some rep :=
  admitted_head_has_representative control witnessModel_has_mstnf_profile
    repeatedRule control_admits_repeated

theorem control_refused_has_rho :
    ∃ residue : witnessModel.Residue,
      control.nodeRho refusedRule.rule.target = some residue := by
  apply refused_head_has_residue control witnessModel_has_mstnf_profile refusedRule
  decide

theorem control_admitted_has_no_cause :
    control.admissionCauses repeatedRule = [] := rfl

theorem control_refused_witness_has_cause :
    control.admissionCauses { repeatedRule with witness := .unsafeEvt } =
      [.witness .unsafeResidue] := rfl

theorem control_refusal_keeps_simultaneous_causes :
    ({ control with check := fun _ => false } : Carrier witnessModel 2).admissionCauses
      { refusedRule with witness := .unsafeEvt } =
      [.checkerRejected, .head .unsafeResidue, .witness .unsafeResidue] := rfl

/-- A recorded dependency may reach a missing name even when there is no
checked execution rule. The two projections cannot be identified. -/
def observedOnly : Carrier witnessModel 2 where
  node := fun i => if i.val = 0 then .primary else .unsafeEvt
  candidates := []
  check := fun _ => false
  observed := [{ edge := ⟨1, [0]⟩, origin := .primary }]

theorem observedOnly_has_no_admitted_edges : observedOnly.hyperedges = [] := by
  rfl

theorem observedOnly_has_topology :
    observedOnly.observedEdges = [⟨1, [0]⟩] := by
  rfl

theorem observedOnly_topology_reaches :
    Round2.Hypergraph.closure observedOnly.observedEdges
      (fun i => i == (0 : Fin 2)) 1 = true := by
  decide

theorem observedOnly_admission_does_not_reach :
    Round2.Hypergraph.closure observedOnly.hyperedges
      (fun i => i == (0 : Fin 2)) 1 = false := by
  decide

section LogicalIdentityControls

local instance : DecidableEq witnessModel.Class := inferInstanceAs (DecidableEq EventClass)

private def duplicateNodeQ : Carrier witnessModel 2 :=
  { observedOnly with node := fun i => if i.val = 0 then .primary else .duplicate }

theorem duplicateNodeQ_disagrees_at_same_q :
    duplicateNodeQ.nodeQ 0 = duplicateNodeQ.nodeQ 1 ∧
    Round2.Hypergraph.closure duplicateNodeQ.hyperedges
      (fun i => i == (0 : Fin 2)) 0 ≠
    Round2.Hypergraph.closure duplicateNodeQ.hyperedges
      (fun i => i == (0 : Fin 2)) 1 := by
  decide

theorem duplicateNodeQ_refused : duplicateNodeQ.checkLogicalIdentity = false := by
  decide

private def duplicateWitness : WitnessedRule witnessModel 2 :=
  { repeatedRule with witness := .duplicate }

private def incongruentEdgeCheck : Carrier witnessModel 2 :=
  { control with
    candidates := [repeatedRule, duplicateWitness]
    check := fun e => match e.witness with
      | .primary => true
      | _ => false }

theorem incongruentEdgeCheck_disagrees_at_same_q :
    incongruentEdgeCheck.edgeQ repeatedRule = incongruentEdgeCheck.edgeQ duplicateWitness ∧
    incongruentEdgeCheck.admitted repeatedRule ≠ incongruentEdgeCheck.admitted duplicateWitness := by
  decide

theorem incongruentEdgeCheck_refused : incongruentEdgeCheck.checkLogicalIdentity = false := by
  decide

theorem control_has_logical_identity : control.checkLogicalIdentity = true := by
  decide

end LogicalIdentityControls

end NfCompose.GraphLayer
