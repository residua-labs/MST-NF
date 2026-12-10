import MSTNF.Layers.Graph.GraphLayerSemiring
import MSTNF.Layers.Boolean.WeightedChecked
/-!
The finite weighted check runs over exactly the admitted witnessed carrier
rules. The layer returns `none` when the chosen round has no stability
certificate; a project owns any policy for that outcome.
-/

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Hypergraph Round2.Weighted

def Carrier.checkedWeighted [DecidableEq A] (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (base : Fin n → A) (rounds : Nat) : Option (Fin n → A) :=
  Round2.Layer2.checkedWeightedRound R (G.weightedRules weight) base rounds

/-- Successful evaluation is the least fixed point of exactly the carrier's
admitted weighted rules, without a project-supplied stability proof. -/
theorem carrier_checked_weighted_least [DecidableEq A]
    (G : Carrier M n) (R : OrderedSemiring A)
    (weight : WitnessedRule M n → A) (base : Fin n → A)
    (rounds : Nat) (answer : Fin n → A)
    (accepted : G.checkedWeighted R weight base rounds = some answer) :
    wStep R (G.weightedRules weight) base answer = answer ∧
      ∀ t, VLe R (wStep R (G.weightedRules weight) base t) t →
        VLe R answer t :=
  Round2.Layer2.checkedWeightedRound_least R (G.weightedRules weight)
    base rounds answer accepted

/-- `none` reports only that this round is unstable, not that no later round
or different registered algorithm could converge. -/
theorem carrier_checked_weighted_none_iff [DecidableEq A]
    (G : Carrier M n) (R : OrderedSemiring A)
    (weight : WitnessedRule M n → A) (base : Fin n → A)
    (rounds : Nat) :
    G.checkedWeighted R weight base rounds = none ↔
      wStep R (G.weightedRules weight) base
          (wNaive R (G.weightedRules weight) base rounds) ≠
        wNaive R (G.weightedRules weight) base rounds :=
  Round2.Layer2.checkedWeightedRound_none_iff R (G.weightedRules weight)
    base rounds

theorem carrier_checked_weighted_dag_bound [DecidableEq A]
    (G : Carrier M n) (R : OrderedSemiring A)
    (weight : WitnessedRule M n → A) (base : Fin n → A)
    (rank : Fin n → Nat) (rounds : Nat)
    (beforeHead : ∀ ew ∈ G.weightedRules weight, ∀ p ∈ ew.1.prem, rank p < rank ew.1.head)
    (bounded : ∀ v, rank v < rounds) :
    G.checkedWeighted R weight base rounds = some (wNaive R (G.weightedRules weight) base rounds) :=
  Round2.Layer2.checkedWeightedRound_dag_bound R (G.weightedRules weight) base
    rank rounds beforeHead bounded

theorem carrier_checked_minplus_exists (G : Carrier M n)
    (weight : WitnessedRule M n → Option Nat) (base : Fin n → Option Nat) :
    ∃ rounds, G.checkedWeighted minPlus weight base rounds =
      some (wNaive minPlus (G.weightedRules weight) base rounds) :=
  Round2.Layer2.checkedMinPlusRound_exists (G.weightedRules weight) base

end NfCompose.GraphLayer
