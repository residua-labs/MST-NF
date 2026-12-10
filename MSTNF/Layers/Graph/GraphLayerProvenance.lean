import MSTNF.Layers.Graph.GraphLayerSemiring
import MSTNF.Layers.Boolean.ProvenanceChecked
/-!
The finite provenance runner consumes exactly the Layer 1 carrier's admitted
witnessed rules. Its row values refine the proof-level which-provenance
semiring; duplicate rule occurrences and duplicate monomials stay observable
in the execution representation, while stabilization compares set meaning.
-/

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Hypergraph Round2.Weighted Round2.Layer2

theorem rowsWeights_carrier (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k) :
    rowsWeights (G.weightedRules weight) =
      G.weightedRules (rowsDenote ∘ weight) := by
  simp [rowsWeights, Carrier.weightedRules, List.map_map,
    Function.comp_def]

def Carrier.checkedProvenance (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k)
    (base : Fin n → ProvRows k) (rounds : Nat) :
    Option (Fin n → ProvRows k) :=
  checkedProvenanceRound (G.weightedRules weight) base rounds

/-- Every accepted finite provenance result is the least proof-side
which-provenance fixed point of the carrier's admitted rules. -/
theorem carrier_checked_provenance_least (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k)
    (base : Fin n → ProvRows k) (rounds : Nat)
    (answer : Fin n → ProvRows k)
    (accepted : G.checkedProvenance weight base rounds = some answer) :
    wStep (provenance k) (G.weightedRules (rowsDenote ∘ weight))
        (rowsDenote ∘ base) (rowsDenote ∘ answer) =
          rowsDenote ∘ answer ∧
      ∀ t, VLe (provenance k)
          (wStep (provenance k)
            (G.weightedRules (rowsDenote ∘ weight))
            (rowsDenote ∘ base) t) t →
        VLe (provenance k) (rowsDenote ∘ answer) t := by
  rw [← rowsWeights_carrier G weight]
  exact checkedProvenanceRound_least (G.weightedRules weight)
    base rounds answer accepted

/-- `none` states exactly that the selected round is unstable for the
carrier's admitted provenance polynomial. -/
theorem carrier_checked_provenance_none_iff (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k)
    (base : Fin n → ProvRows k) (rounds : Nat) :
    G.checkedProvenance weight base rounds = none ↔
      wStep (provenance k) (G.weightedRules (rowsDenote ∘ weight))
        (rowsDenote ∘ base)
        (rowsDenote ∘ rowsNaive (G.weightedRules weight) base rounds) ≠
      rowsDenote ∘ rowsNaive (G.weightedRules weight) base rounds := by
  rw [← rowsWeights_carrier G weight]
  exact checkedProvenanceRound_none_iff (G.weightedRules weight)
    base rounds

/-- Different accepted round budgets have the same which-provenance support,
even when their raw support lists contain different duplicates. -/
theorem carrier_checked_provenance_unique (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k)
    (base : Fin n → ProvRows k) (rounds₁ rounds₂ : Nat)
    (answer₁ answer₂ : Fin n → ProvRows k)
    (accepted₁ : G.checkedProvenance weight base rounds₁ = some answer₁)
    (accepted₂ : G.checkedProvenance weight base rounds₂ = some answer₂) :
    ∀ i : Fin n, rowsSame (answer₁ i) (answer₂ i) = true :=
  checkedProvenanceRound_unique (G.weightedRules weight) base
    rounds₁ rounds₂ answer₁ answer₂ accepted₁ accepted₂

theorem carrier_checked_provenance_bound (G : Carrier M n)
    (weight : WitnessedRule M n → ProvRows k) (base : Fin n → ProvRows k) :
    G.checkedProvenance weight base (n * 2 ^ k) =
      some (rowsNaive (G.weightedRules weight) base (n * 2 ^ k)) :=
  checkedProvenanceRound_bound (G.weightedRules weight) base

end NfCompose.GraphLayer
