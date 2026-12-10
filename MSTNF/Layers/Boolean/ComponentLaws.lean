import MSTNF.Layers.Boolean.ComponentSolve
import MSTNF.Layers.Boolean.SeedWithdrawal
namespace MSTNF.Boolean.ComponentSolve
open Round2 Round2.Hypergraph

/-- The history API represents its base as extra nullary rules. -/
theorem selected_seeds (rules : Graph n) (seeds : List (Fin n)) :
    closure rules (fun v => decide (v ∈ seeds)) = SeedWithdrawal.fresh rules seeds := by
  apply included_antisymm
  · apply naive_le_closed
    constructor
    · intro v hv
      exact SeedWithdrawal.seed_true rules (of_decide_eq_true hv)
    · intro e member enabled
      exact (closure_closed _ _).2 e (List.mem_append_left _ member) enabled
  · apply naive_le_closed
    constructor
    · exact empty_le _
    · intro e member enabled
      rcases List.mem_append.mp member with rule | seed
      · exact (closure_closed _ _).2 e rule enabled
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp seed
        exact closure_base _ _ v (decide_eq_true hv)

end MSTNF.Boolean.ComponentSolve

open MSTNF.Boolean.ComponentSolve
