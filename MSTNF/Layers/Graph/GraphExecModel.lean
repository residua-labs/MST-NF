import MSTNF.Layers.Graph.GraphLayerCore

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE

/-- The graph identity retains the ordered premise occurrences and the witness. -/
abbrev GraphEdgeKey (M : ExecModel) := M.Class × List M.Class × M.Class

structure GraphRaw (M : ExecModel) where
  head : M.Raw
  premises : List M.Raw
  witness : M.Raw

variable {M : ExecModel} {n : Nat}

def GraphRaw.key (raw : GraphRaw M) : GraphEdgeKey M :=
  (M.q raw.head, raw.premises.map M.q, M.q raw.witness)

def graphEdgeAdmitted (check : GraphEdgeKey M → Bool) (key : GraphEdgeKey M) : Bool :=
  (check key && M.admissible key.1) && M.admissible key.2.2

def graphEdgeCauses (check : GraphEdgeKey M → Bool) (key : GraphEdgeKey M) :
    List (AdmissionCause M) :=
  (if check key then [] else [.checkerRejected]) ++
  (if M.admissible key.1 then [] else
    (M.rho key.1).toList.map AdmissionCause.head) ++
  (if M.admissible key.2.2 then [] else
    (M.rho key.2.2).toList.map AdmissionCause.witness)

def graphEdgeRepresentative (check : GraphEdgeKey M → Bool) (key : GraphEdgeKey M) :
    Option (GraphEdgeKey M) :=
  if graphEdgeAdmitted check key then some key else none

def graphEdgeResidue (check : GraphEdgeKey M → Bool) (key : GraphEdgeKey M) :
    Option (List (AdmissionCause M)) :=
  match graphEdgeCauses check key with
  | [] => none
  | cause :: rest => some (cause :: rest)

def graphEdgeEval (check : GraphEdgeKey M → Bool) (key : GraphEdgeKey M) :
    Except (List (AdmissionCause M)) (GraphEdgeKey M) :=
  if graphEdgeAdmitted check key then .ok key else .error (graphEdgeCauses check key)

def graphEdgeExecModel (M : ExecModel) (check : GraphEdgeKey M → Bool) : ExecModel where
  Raw := GraphRaw M
  Class := GraphEdgeKey M
  Rep := GraphEdgeKey M
  Residue := List (AdmissionCause M)
  Outcome := Except (List (AdmissionCause M)) (GraphEdgeKey M)
  q := GraphRaw.key
  evalRaw raw := graphEdgeEval check raw.key
  evalClass := graphEdgeEval check
  admissible := graphEdgeAdmitted check
  rho := graphEdgeResidue check
  sigma := graphEdgeRepresentative check

theorem graphEdgeCauses_eq_nil_iff (profile : hasMSTNFProfile M)
    (check : GraphEdgeKey M → Bool) (raw : GraphRaw M) :
    graphEdgeCauses check raw.key = [] ↔ graphEdgeAdmitted check raw.key = true := by
  have headTotal := profile.2.2.1 raw.key.1 ⟨raw.head, rfl⟩
  have witnessTotal := profile.2.2.1 raw.key.2.2 ⟨raw.witness, rfl⟩
  cases checkEq : check raw.key <;>
    cases headEq : M.admissible raw.key.1 <;>
    cases witnessEq : M.admissible raw.key.2.2 <;>
    cases headResidue : M.rho raw.key.1 <;>
    cases witnessResidue : M.rho raw.key.2.2 <;>
    simp_all [graphEdgeCauses, graphEdgeAdmitted, Option.toList]

theorem graphEdgeExecModel_hasMSTNFProfile (profile : hasMSTNFProfile M)
    (check : GraphEdgeKey M → Bool) : hasMSTNFProfile (graphEdgeExecModel M check) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro raw
    rfl
  · intro key rep hrep
    change graphEdgeRepresentative check key = some rep at hrep
    change graphEdgeAdmitted check key = true
    cases hadmit : graphEdgeAdmitted check key with
    | false => simp [graphEdgeRepresentative, hadmit] at hrep
    | true => rfl
  · intro key ⟨raw, same⟩ hbad
    change raw.key = key at same
    subst key
    change graphEdgeAdmitted check raw.key = false at hbad
    change graphEdgeResidue check raw.key ≠ none
    cases hcauses : graphEdgeCauses check raw.key with
    | nil =>
      have hadmit := (graphEdgeCauses_eq_nil_iff profile check raw).1 hcauses
      rw [hbad] at hadmit
      contradiction
    | cons cause rest => simp [graphEdgeResidue, hcauses]
  · intro key _ hgood
    change graphEdgeAdmitted check key = true at hgood
    change graphEdgeRepresentative check key ≠ none
    simp [graphEdgeRepresentative, hgood]

def Carrier.witnessedRaw (G : Carrier M n) (e : WitnessedRule M n) : GraphRaw M :=
  ⟨G.node e.rule.target, e.rule.edge.prem.map G.node, e.witness⟩

@[simp] theorem Carrier.witnessedRaw_key (G : Carrier M n) (e : WitnessedRule M n) :
    (G.witnessedRaw e).key = G.edgeQ e := by
  simp [Carrier.witnessedRaw, GraphRaw.key, Carrier.edgeQ, Carrier.headQ,
    Carrier.premiseQs, Carrier.witnessQ, Carrier.nodeQ, List.map_map, Function.comp_def]

/-- Descend an existing carrier's checker to the logical keys it presents. -/
def LogicalCarrier.graphChecker [DecidableEq M.Class] (G : LogicalCarrier M n)
    (key : GraphEdgeKey M) : Bool :=
  G.carrier.candidates.any (fun e => decide (G.carrier.edgeQ e = key) && G.carrier.check e)

theorem LogicalCarrier.graphChecker_eq [DecidableEq M.Class] (G : LogicalCarrier M n)
    (e : WitnessedRule M n) (he : e ∈ G.carrier.candidates) :
    G.graphChecker (G.carrier.edgeQ e) = G.carrier.check e := by
  apply Round2.Hypergraph.bool_ext
  simp only [LogicalCarrier.graphChecker, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨f, hf, same, accepted⟩
    exact (G.identity.2 f hf e he same).symm.trans accepted
  · intro accepted
    exact ⟨e, he, rfl, accepted⟩

theorem LogicalCarrier.graphEdgeModel_eval [DecidableEq M.Class] (G : LogicalCarrier M n)
    (e : WitnessedRule M n) (he : e ∈ G.carrier.candidates) :
    (graphEdgeExecModel M G.graphChecker).evalRaw (G.carrier.witnessedRaw e) =
      if G.carrier.admitted e then .ok (G.carrier.edgeQ e)
      else .error (G.carrier.admissionCauses e) := by
  change graphEdgeEval G.graphChecker (G.carrier.witnessedRaw e).key = _
  simp only [graphEdgeEval, Carrier.witnessedRaw_key, graphEdgeAdmitted,
    graphEdgeCauses, G.graphChecker_eq e he]
  rfl

theorem graphEdge_quotient_control :
    ∃ x y : GraphRaw witnessModel, x ≠ y ∧ x.key = y.key := by
  refine ⟨⟨.primary, [.primary, .primary], .primary⟩,
    ⟨.primary, [.primary, .primary], .duplicate⟩, ?_, rfl⟩
  intro h
  cases congrArg GraphRaw.witness h

end NfCompose.GraphLayer
