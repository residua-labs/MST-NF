import algorithms.ResiduaRCCFormalCore
import MSTNF.Layers.Hyper.Delta
import MSTNF.Layers.Hyper.Witnesses


/-! Q13(e): the exact original RCC normalizer, not a second Fix/Closed.
An instance is a pinned admitted ground graph and immutable seed interpretation.
Whole Conflux institutional closure is NOT claimed by this instance. -/
namespace Round2.RCCBridge
open Round2 Round2.Hypergraph
open Residua.RCC

/-- One abstract Horn round is one RCC Advanced step, with a genuine decrease. -/
def exec (E : Graph n) (b : BVec n) : Exec where
  State := BVec n
  measure := fun s => n - weight n s
  closed := fun s => step E b s = s
  closedDecidable := fun _ => inferInstance
  stepOpen := fun s h => .advanced (step E b s) (by
    have hp := included_strict_weight (step_infl E b s) h
    have hb := weight_bound (step E b s)
    omega)

/-- The published RCC replay defines its completed relation by `state?`.
Only a closed result contributes a diagonal edge. -/
theorem original_rcc_fixed_iff (E : Graph n) (b s : BVec n) :
    (normalize (exec E b) s).state? = some s ↔ Saturated E b s := by
  rw [closed_iff_fixed]
  constructor
  · intro h
    cases hn : normalize (exec E b) s with
    | closed t ht =>
      have eq : t = s := by simpa [hn, NormalizeResult.state?] using h
      exact eq ▸ ht
    | await | reepoch | halt => simp [hn, NormalizeResult.state?] at h
  · intro fixed
    have hc : (exec E b).closed s := fixed
    rw [normalize]
    simp [hc, NormalizeResult.state?]

theorem iterate_shift (F : A → A) (s : A) (k : Nat) :
    iterate F (F s) k = F (iterate F s k) := by
  simpa only [Nat.one_add, iterate] using (Round2.iterate_add F s 1 k).symm

/-- Exact equality of executions, not merely equality of fixed-point sets.
The original RCC normalizer computes the n-round closure from any seed state. -/
theorem normalize_computes (E : Graph n) (b s : BVec n) :
    (normalize (exec E b) s).state? = some (iterate (step E b) s n) := by
  rw [normalize]
  by_cases hf : step E b s = s
  · have hc : (exec E b).closed s := hf
    simp only [hc,↓reduceDIte,NormalizeResult.state?]
    rw [iterate_fixed _ s hf n]
  · have ho : ¬ (exec E b).closed s := hf
    simp only [ho,↓reduceDIte]
    change (normalize (exec E b) (step E b s)).state? = some (iterate (step E b) s n)
    rw [normalize_computes E b (step E b s),iterate_shift]
    rw [boolean_bound_fixed (step E b) (step_infl E b) s]
termination_by n - weight n s
decreasing_by
  have hp := included_strict_weight (step_infl E b s) hf
  have hb := weight_bound (step E b s)
  omega

theorem least_closure_is_rcc_result (E : Graph n) (b : BVec n) :
    (normalize (exec E b) empty).state? = some (closure E b) := normalize_computes E b empty

theorem seminaive_is_rcc_result (E : Graph n) (b : BVec n)
    (result : BVec n) (h : result = closure E b) :
    (normalize (exec E b) empty).state? = some result := by
  rw [h]; exact least_closure_is_rcc_result E b

theorem rcc_chain_reaches_third_round :
    (normalize (exec MSTNFWitnesses.chainEdges MSTNFWitnesses.chainSeed) empty).state? =
      some (closure MSTNFWitnesses.chainEdges MSTNFWitnesses.chainSeed) ∧
    iterate (step MSTNFWitnesses.chainEdges MSTNFWitnesses.chainSeed) empty 2 2 = false :=
  ⟨least_closure_is_rcc_result _ _, MSTNFWitnesses.rcc_nontrivial_three_rounds.1⟩

theorem actual_seminaive_rcc (E : Graph n) (b : BVec n) :
    (normalize (exec E b) empty).state? = some ((semiRun E b n).2) := by
  rw [semi_closure]
  exact least_closure_is_rcc_result E b

#print axioms original_rcc_fixed_iff
#print axioms iterate_shift
#print axioms normalize_computes
#print axioms least_closure_is_rcc_result
#print axioms seminaive_is_rcc_result
#print axioms rcc_chain_reaches_third_round
#print axioms actual_seminaive_rcc

end Round2.RCCBridge
