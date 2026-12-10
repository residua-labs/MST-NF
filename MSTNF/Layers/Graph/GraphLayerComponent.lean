import MSTNF.Layers.Graph.GraphLayerSemiring
import MSTNF.Layers.Boolean.ComponentSolve
/-!
The executable Boolean component schedule consumes exactly the admitted edges
of the shared witnessed Layer 1 carrier. A supplied rank is checked against
those edges. An invalid rank uses the already proved finite materializer, so
neither certificate failure nor a malformed schedule can produce a different
answer. This layer theorem makes no assertion about an instance's store or
producer authority.
-/

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2 Round2.Hypergraph Round2.Weighted
open MSTNF.Boolean.Materialize MSTNF.Boolean.ComponentSolve

/-- Run the checked component schedule on the exact admitted carrier graph.
The fallback computes the same least Boolean model. -/
def Carrier.componentRun (G : Carrier M n) (base : BVec n)
    (rank : Fin n → Nat) (count : Nat) : Bits n :=
  match checkedSolve G.hyperedges base rank count with
  | some answer => answer
  | none => (solve G.hyperedges base).bits

theorem carrier_component_exact (G : Carrier M n) (base : BVec n)
    (rank : Fin n → Nat) (count : Nat) :
    (G.componentRun base rank count).read = closure G.hyperedges base := by
  unfold Carrier.componentRun
  cases h : checkedSolve G.hyperedges base rank count with
  | none =>
      simpa [h] using solve_exact G.hyperedges base
  | some answer =>
      simpa [h] using
        (accepted_equals_least (rules := G.hyperedges) (base := base)
          (rank := rank) (count := count) (answer := answer) h)

/-- The component evaluator is a run of the one ground Boolean algebra,
including cyclic, nullary, and repeated-premise admitted rules. -/
theorem carrier_component_semiring (G : Carrier M n) (base : BVec n)
    (rank : Fin n → Nat) (count : Nat) :
    (G.componentRun base rank count).read =
      wNaive boolean (G.weightedRules (fun _ => true)) base n := by
  exact (carrier_component_exact G base rank count).trans
    (boolean_closure_agree G base).symm

/-- A successful checked schedule has the shared least-model property,
independent of the untrusted rank producer. -/
theorem carrier_component_least (G : Carrier M n) (base : BVec n)
    (rank : Fin n → Nat) (count : Nat) :
    wStep boolean (G.weightedRules (fun _ => true)) base
        (G.componentRun base rank count).read =
      (G.componentRun base rank count).read ∧
    ∀ t, VLe boolean
      (wStep boolean (G.weightedRules (fun _ => true)) base t) t →
      VLe boolean (G.componentRun base rank count).read t := by
  rw [carrier_component_semiring G base rank count]
  exact boolean_carrier_least_fixed_point G base

end NfCompose.GraphLayer
