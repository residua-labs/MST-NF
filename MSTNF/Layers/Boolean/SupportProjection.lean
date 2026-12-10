import MSTNF.Layers.Hyper.BooleanSemiring
namespace MSTNF.Boolean.SupportProjection

open Round2 Round2.Weighted Round2.Hypergraph

/-- These four operations are the ones used by the finite ground polynomial. -/
structure Hom (R : OrderedSemiring A) (S : OrderedSemiring B) where
  map : A → B
  zero : map R.zero = S.zero
  one : map R.one = S.one
  add : ∀ a b, map (R.add a b) = S.add (map a) (map b)
  mul : ∀ a b, map (R.mul a b) = S.mul (map a) (map b)

variable {R : OrderedSemiring A} {S : OrderedSemiring B}

def weights (h : Hom R S) (E : List (Edge n × A)) :=
  E.map fun (e,w) => (e,h.map w)

theorem map_product (h : Hom R S) (s : Fin n → A) (ps : List (Fin n)) :
    h.map (product R s ps) = product S (h.map ∘ s) ps := by
  induction ps with
  | nil => exact h.one
  | cons p ps ih => simp only [product,h.mul,ih,Function.comp_apply]

theorem map_contribution (h : Hom R S) (E : List (Edge n × A)) (s : Fin n → A) (v : Fin n) :
    h.map (contribution R E s v) = contribution S (weights h E) (h.map ∘ s) v := by
  induction E with
  | nil => exact h.zero
  | cons ew es ih =>
    obtain ⟨e,w⟩ := ew
    by_cases head : e.head = v <;>
      simp only [weights,List.map_cons,contribution,head,if_true,if_false,h.add,h.mul,
        map_product,h.zero,ih,weights]

theorem map_step (h : Hom R S) (E : List (Edge n × A)) (b s : Fin n → A) :
    h.map ∘ wStep R E b s = wStep S (weights h E) (h.map ∘ b) (h.map ∘ s) := by
  funext v
  exact (h.add _ _).trans (congrArg (S.add (h.map (b v))) (map_contribution h E s v))

theorem map_iteration (h : Hom R S) (E : List (Edge n × A)) (b : Fin n → A) (k : Nat) :
    h.map ∘ wNaive R E b k = wNaive S (weights h E) (h.map ∘ b) k := by
  induction k with
  | zero => funext v; exact h.zero
  | succ k ih =>
    change h.map ∘ wStep R E b (wNaive R E b k) = wStep S _ _ (wNaive S _ _ k)
    rw [map_step,ih]

/-- A checked source stabilization yields the target least solution, at the same
finite iteration. There is no convergence premise hidden in the homomorphism. -/
theorem mapped_least (h : Hom R S) (E : List (Edge n × A)) (b : Fin n → A) (k : Nat)
    (stable : wStep R E b (wNaive R E b k) = wNaive R E b k) :
    let answer := h.map ∘ wNaive R E b k
    let step := wStep S (weights h E) (h.map ∘ b)
    step answer = answer ∧ ∀ t, VLe S (step t) t → VLe S answer t := by
  dsimp only
  rw [map_iteration]
  apply weighted_least_fixed_point
  rw [← map_iteration,← map_step,stable]

def naturals : OrderedSemiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  le := Nat.le
  refl := Nat.le_refl
  trans := fun _ _ _ => Nat.le_trans
  antisymm := fun _ _ => Nat.le_antisymm
  bottom := Nat.zero_le
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  mul_one := Nat.mul_one
  mul_zero := Nat.mul_zero
  distrib := Nat.mul_add
  add_mono := fun _ _ _ _ => Nat.add_le_add
  mul_mono := fun _ _ _ _ => Nat.mul_le_mul

def support : Hom naturals boolean where
  map := fun n => decide (n ≠ 0)
  zero := rfl
  one := rfl
  add := by intro a b; cases a <;> cases b <;> simp [naturals,boolean]
  mul := by
    intro a b
    cases a <;> cases b <;> simp [naturals,boolean]
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem positive_weights (h : Hom R boolean) (E : List (Edge n × A))
    (active : ∀ p ∈ E, h.map p.2 = true) :
    weights h E = weightedTrue (E.map Prod.fst) := by
  induction E with
  | nil => rfl
  | cons ew es ih =>
    have head := active ew (List.mem_cons_self ..)
    have tail := ih (fun p m => active p (List.mem_cons_of_mem _ m))
    simpa only [weights,weightedTrue,List.map_cons,head,List.cons.injEq,true_and] using
      congrArg (List.cons (ew.1,true)) tail

theorem ground_round (h : Hom R boolean) (E : List (Edge n × A)) (b : Fin n → A) (k : Nat)
    (active : ∀ p ∈ E, h.map p.2 = true) :
    h.map ∘ wNaive R E b k = naive (E.map Prod.fst) (h.map ∘ b) k := by
  rw [map_iteration,positive_weights h E active,boolean_semiring_agrees]

/-- The support at the carrier-size round already answers the Boolean Horn query,
including on recursive counting programs whose numeric values keep increasing. -/
theorem ground_truth (h : Hom R boolean) (E : List (Edge n × A)) (b : Fin n → A)
    (active : ∀ p ∈ E, h.map p.2 = true) (v : Fin n) :
    h.map (wNaive R E b n v) = true ↔ Derives (E.map Prod.fst) (h.map ∘ b) v := by
  have eqv := congrFun (ground_round h E b n active) v
  change h.map (wNaive R E b n v) = closure _ _ v at eqv
  rw [eqv,membership_iff_derives]

theorem nat_ground_truth (E : List (Edge n × Nat)) (b : Fin n → Nat)
    (positive : ∀ p ∈ E, p.2 ≠ 0) (v : Fin n) :
    wNaive naturals E b n v ≠ 0 ↔ Derives (E.map Prod.fst) (fun u => decide (b u ≠ 0)) v := by
  have active : ∀ p ∈ E, support.map p.2 = true := fun p m => decide_eq_true (positive p m)
  simpa [support,Function.comp_def] using ground_truth support E b active v

end MSTNF.Boolean.SupportProjection
