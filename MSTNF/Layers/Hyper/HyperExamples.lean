import MSTNF.Layers.Hyper.Certificate
import MSTNF.Layers.Hyper.FiniteHeight
namespace Round2.HyperExamples
open Round2 Round2.Hypergraph Round2.Weighted

def allOf : Edge 3 := ⟨2,[0,1]⟩
def E : Graph 3 := [allOf]
def left : BVec 3 := fun v => decide (v = 0)
def right : BVec 3 := fun v => decide (v = 1)
def both : BVec 3 := union left right

theorem AND_not_OR : closure E left 2 = false ∧ closure E both 2 = true := by decide

theorem empty_premise_is_fact : closure ([⟨2,[]⟩] : Graph 3) empty 2 = true := by decide

theorem cycle_without_fact_is_empty :
    closure ([⟨0,[1]⟩,⟨1,[0]⟩] : Graph 2) empty 0 = false := by decide

theorem semi_nontrivial : (semiRun E both 3).2 2 = true := by decide

theorem delta_must_be_relative_to_previous :
    semiStep E both both 2 = false ∧ step E both both 2 = true := by decide

theorem insert_fact_unlocks_hyperedge :
    closure E left 2 = false ∧ closure E (union (closure E left) right) 2 = true := by decide

theorem delete_then_continue_is_wrong :
    closure ([] : Graph 3) (closure E both) 2 = true ∧ closure ([] : Graph 3) both 2 = false := by decide

def roots : BVec 3 := fun v => decide (v = 2)

theorem demand_cone_includes_ALL_premises :
    demandCone E roots 0 = true ∧ demandCone E roots 1 = true ∧ demandCone E roots 2 = true := by decide

theorem head_only_restriction_is_wrong :
    closure (restrictGraph roots E) (restrictBase roots both) 2 = false ∧ closure E both 2 = true := by decide

def queries : Batch 3 2 := fun v q => if q = 0 then left v else right v

theorem product_hyperedge_no_cross_query_mixing :
    batchClosure E queries 2 0 = false ∧ batchClosure E queries 2 1 = false ∧
    closure E (fun v => queries v 0 || queries v 1) 2 = true := by decide

theorem checker_accepts_real_derivation : check E both [allOf] 2 = true := by decide

theorem checker_refuses_missing_premise : check E left [allOf] 2 = false := by decide

theorem checker_refuses_unlisted_edge : check E left [⟨2,[0]⟩] 2 = false := by decide

def chain : Graph 3 := [⟨1,[0]⟩,⟨2,[1]⟩]

theorem checker_order_matters :
    check chain left [⟨1,[0]⟩,⟨2,[1]⟩] 2 = true ∧
    check chain left [⟨2,[1]⟩,⟨1,[0]⟩] 2 = false := by decide

theorem checker_completeness_inhabited : ∃ cert, check E both cert 2 = true :=
  checker_complete E both 2 AND_not_OR.2

/-- Repeatedly adding the previous total invents counts even without cycles. -/
def badCountStep (x : Count2) : Count2 := cAdd x 1

theorem nonidempotent_retention_double_counts :
    wNaive count2 ([] : List (Edge 1 × Count2)) (fun _ => 1) 2 0 = 1 ∧
    iterate badCountStep 0 2 = 2 := by decide

theorem capacity_is_not_convergence :
    iterate positiveCycle none 4 = some 3 ∧ positiveCycle (some 3) ≠ some 3 :=
  ⟨positive_cycle_iteration 3,positive_cycle_never_fixed (some 3)⟩

end Round2.HyperExamples
