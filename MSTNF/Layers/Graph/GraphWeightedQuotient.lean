import MSTNF.Layers.Graph.GraphExecModel
import MSTNF.Layers.Graph.GraphLayerCheckedWeighted

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Hypergraph Round2.Weighted

variable {M : ExecModel} {n : Nat} {A : Type}

abbrev EdgeWeight (M : ExecModel) (A : Type) := GraphEdgeKey M → A

namespace LogicalCarrier

/-- The graphs assign the same class at each port and have the same ordered
    sequence of admitted edge keys, including repeated occurrences. -/
structure SameAdmittedGraph (G H : LogicalCarrier M n) : Prop where
  nodeQ_eq : ∀ i, G.carrier.nodeQ i = H.carrier.nodeQ i
  admittedKeys_eq : G.carrier.edges.map G.carrier.edgeQ = H.carrier.edges.map H.carrier.edgeQ

private theorem mapValues_eq_of_mapKeys_eq
    {L R K V : Type} (leftKey : L → K) (rightKey : R → K)
    (leftValue : L → V) (rightValue : R → V)
    (value_eq : ∀ a b, leftKey a = rightKey b → leftValue a = rightValue b)
    {left : List L} {right : List R}
    (keys_eq : left.map leftKey = right.map rightKey) :
    left.map leftValue = right.map rightValue := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons a xs ih =>
      cases right with
      | nil => simp at keys_eq
      | cons b ys =>
          obtain ⟨head_eq, tail_eq⟩ := List.cons.inj keys_eq
          change leftValue a :: xs.map leftValue = rightValue b :: ys.map rightValue
          rw [value_eq a b head_eq, ih tail_eq]

private theorem edge_eq_of_fields {left right : Edge n}
    (head : left.head = right.head) (prem : left.prem = right.prem) : left = right := by
  cases left
  cases right
  cases head
  cases prem
  rfl

theorem realizedEdge_eq {G H : LogicalCarrier M n}
    (bindings_eq : ∀ i, G.carrier.nodeQ i = H.carrier.nodeQ i)
    {e f : WitnessedRule M n} (key_eq : G.carrier.edgeQ e = H.carrier.edgeQ f) :
    e.rule.edge = f.rule.edge := by
  have port_eq (i j : Fin n) (class_eq : G.carrier.nodeQ i = H.carrier.nodeQ j) : i = j :=
    H.identity.1 i j ((bindings_eq i).symm.trans class_eq)
  have headQ_eq : G.carrier.nodeQ e.rule.edge.head = H.carrier.nodeQ f.rule.edge.head :=
    congrArg (fun key : GraphEdgeKey M => key.1) key_eq
  have premQs_eq :
      e.rule.edge.prem.map G.carrier.nodeQ = f.rule.edge.prem.map H.carrier.nodeQ :=
    congrArg (fun key : GraphEdgeKey M => key.2.1) key_eq
  have prem_eq : e.rule.edge.prem = f.rule.edge.prem := by
    simpa using
      mapValues_eq_of_mapKeys_eq G.carrier.nodeQ H.carrier.nodeQ id id port_eq premQs_eq
  exact edge_eq_of_fields (port_eq _ _ headQ_eq) prem_eq

def quotientWeightedRules (G : LogicalCarrier M n) (weight : EdgeWeight M A) :
    List (Edge n × A) :=
  G.carrier.weightedRules (fun e => weight (G.carrier.edgeQ e))

theorem quotientWeightedRules_congr {G H : LogicalCarrier M n} (h : SameAdmittedGraph G H)
    (weight : EdgeWeight M A) : G.quotientWeightedRules weight = H.quotientWeightedRules weight := by
  change G.carrier.edges.map (fun e => (e.rule.edge, weight (G.carrier.edgeQ e))) =
    H.carrier.edges.map (fun f => (f.rule.edge, weight (H.carrier.edgeQ f)))
  refine mapValues_eq_of_mapKeys_eq G.carrier.edgeQ H.carrier.edgeQ _ _ ?_ h.admittedKeys_eq
  intro e f key_eq
  rw [realizedEdge_eq h.nodeQ_eq key_eq, key_eq]

def checkedQuotientWeighted [DecidableEq A] (G : LogicalCarrier M n)
    (R : OrderedSemiring A) (weight : EdgeWeight M A) (base : Fin n → A) (rounds : Nat) :
    Option (Fin n → A) :=
  G.carrier.checkedWeighted R (fun e => weight (G.carrier.edgeQ e)) base rounds

theorem checkedQuotientWeighted_eq [DecidableEq A] (G : LogicalCarrier M n)
    (R : OrderedSemiring A) (weight : EdgeWeight M A) (base : Fin n → A) (rounds : Nat) :
    G.checkedQuotientWeighted R weight base rounds =
      Round2.Layer2.checkedWeightedRound R (G.quotientWeightedRules weight) base rounds := rfl

end LogicalCarrier

namespace WeightedQuotientControl

local instance : DecidableEq witnessModel.Class := inferInstanceAs (DecidableEq EventClass)

def representativeGraph (rule : WitnessedRule witnessModel 2) :
    LogicalCarrier witnessModel 2 where
  carrier := { control with candidates := [rule, rule] }
  identity := ⟨((Carrier.checkLogicalIdentity_iff control).mp control_has_logical_identity).1,
    fun _ _ _ _ _ => rfl⟩

def primaryGraph : LogicalCarrier witnessModel 2 := representativeGraph repeatedRule

def duplicateGraph : LogicalCarrier witnessModel 2 :=
  representativeGraph { repeatedRule with witness := .duplicate }

theorem representative_same_graph : primaryGraph.SameAdmittedGraph duplicateGraph :=
  ⟨fun _ => rfl, rfl⟩

theorem repeated_rules_preserved (weight : EdgeWeight witnessModel A) :
    primaryGraph.quotientWeightedRules weight =
      [(repeatedRule.rule.edge, weight (control.edgeQ repeatedRule)),
        (repeatedRule.rule.edge, weight (control.edgeQ repeatedRule))] := rfl

private def rawWeight (rule : WitnessedRule witnessModel 2) : Bool :=
  match rule.witness with
  | .duplicate => false
  | _ => true

/-- The old raw weighting would break equality on the very same logical graph. -/
theorem rawWeightedRules_ne :
    primaryGraph.carrier.weightedRules rawWeight ≠ duplicateGraph.carrier.weightedRules rawWeight := by
  intro rules_eq
  have weights_eq := congrArg (fun rules : List (Edge 2 × Bool) => rules.map Prod.snd) rules_eq
  change [true, true] = [false, false] at weights_eq
  cases (List.cons.inj weights_eq).1

end WeightedQuotientControl

end NfCompose.GraphLayer
