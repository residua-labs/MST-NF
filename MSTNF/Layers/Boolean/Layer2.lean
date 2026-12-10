import MSTNF.Layers.Hyper.Provenance
import MSTNF.Layers.Hyper.BooleanSemiring
/-! Layer-2 ground semiring fixpoint algebra.

This module is the single audit entry point for the semiring instances used by
incrNF: Boolean, (max,+), non-negative (min,+), and finite-universe
which-provenance. It does not re-prove the fixpoint theorem; every row below
is a direct specialization of `Round2.Weighted.weighted_least_fixed_point`. -/

namespace Round2.Layer2
open Round2 Round2.Hypergraph Round2.Weighted

theorem boolean_least_fixed_point (E : List (Edge n × Bool))
    (b : Fin n → Bool) (N : Nat)
    (stable : wStep boolean E b (wNaive boolean E b N) = wNaive boolean E b N) :
    wStep boolean E b (wNaive boolean E b N) = wNaive boolean E b N ∧
      ∀ t, VLe boolean (wStep boolean E b t) t → VLe boolean (wNaive boolean E b N) t :=
  weighted_least_fixed_point boolean E b N stable

/-- The canonical Boolean weighting reaches the Horn closure at the carrier
bound. This uses the per-round equality of the two engines. -/
theorem boolean_bound_exact (E : Graph n) (b : BVec n) :
    wNaive boolean (weightedTrue E) b n = closure E b :=
  boolean_semiring_agrees E b n

/-- Finite Boolean height supplies the stabilization certificate required by
the generic weighted least-fixed-point theorem. -/
theorem boolean_bound_stable (E : Graph n) (b : BVec n) :
    wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b n) =
      wNaive boolean (weightedTrue E) b n := by
  calc
    wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b n) =
        wNaive boolean (weightedTrue E) b (n+1) := rfl
    _ = naive E b (n+1) := boolean_semiring_agrees E b (n+1)
    _ = naive E b n := closure_fixed E b
    _ = wNaive boolean (weightedTrue E) b n := (boolean_semiring_agrees E b n).symm

theorem boolean_bound_least (E : Graph n) (b : BVec n) :
    wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b n) =
        wNaive boolean (weightedTrue E) b n ∧
      ∀ t, VLe boolean (wStep boolean (weightedTrue E) b t) t →
        VLe boolean (wNaive boolean (weightedTrue E) b n) t :=
  boolean_least_fixed_point (weightedTrue E) b n (boolean_bound_stable E b)

/-- This one generic theorem is the uniqueness law for each of the four
semirings below whenever its run supplies a stabilization certificate. -/
theorem weighted_least_unique (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (N M : Nat)
    (stableN : wStep R E b (wNaive R E b N) = wNaive R E b N)
    (stableM : wStep R E b (wNaive R E b M) = wNaive R E b M) :
    wNaive R E b N = wNaive R E b M :=
  weighted_least_fixed_point_unique R E b N M stableN stableM

/-- Every later certified Boolean solution equals the canonical finite-height
answer; arbitrary fixed points are not claimed unique. -/
theorem boolean_bound_unique (E : Graph n) (b : BVec n) (M : Nat)
    (stableM : wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b M) =
      wNaive boolean (weightedTrue E) b M) :
    wNaive boolean (weightedTrue E) b n = wNaive boolean (weightedTrue E) b M :=
  weighted_least_unique boolean (weightedTrue E) b n M (boolean_bound_stable E b) stableM

/-- An arbitrary fixed point need not be unique: a self-loop with no base
fact accepts both Boolean values. Only the least fixed point is unique. -/
theorem boolean_other_fixed_points :
    ∃ E : List (Edge 1 × Bool), ∃ b x y : Fin 1 → Bool,
      wStep boolean E b x = x ∧ wStep boolean E b y = y ∧ x ≠ y := by
  let E : List (Edge 1 × Bool) := [(⟨0, [0]⟩, true)]
  let b : Fin 1 → Bool := fun _ => false
  let x : Fin 1 → Bool := fun _ => false
  let y : Fin 1 → Bool := fun _ => true
  refine ⟨E, b, x, y, ?_, ?_, ?_⟩
  · funext i
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    decide
  · funext i
    have hi : i = 0 := by apply Fin.ext; omega
    subst i
    decide
  · intro h
    have h0 := congrFun h (0 : Fin 1)
    cases h0

/-- The four semiring instances share one carrier of laws. This tuple is the
mechanical census row for layer 2: no consumer gets its own algebra. -/
def semiringInstances :
    (OrderedSemiring Bool) × (OrderedSemiring (Option Nat)) ×
    (OrderedSemiring (Option Nat)) × (OrderedSemiring (Prov 1)) :=
  (boolean,maxPlus,minPlus,provenance 1)

/-- Boolean views merge by pointwise union. These are the merge algebra laws;
the continuation law for using such a merged input is already
`insert_only_continuation` in `Round2.Hypergraph`. -/
theorem view_union_comm (x y : BVec n) : union x y = union y x := by
  funext v
  cases hx : x v <;> cases hy : y v <;> simp [union,hx,hy]

theorem view_union_assoc (x y z : BVec n) : union (union x y) z = union x (union y z) := by
  funext v
  cases hx : x v <;> cases hy : y v <;> cases hz : z v <;> simp [union,hx,hy,hz]

theorem view_union_idempotent (x : BVec n) : union x x = x := by
  funext v
  cases hx : x v <;> simp [union,hx]

theorem view_union_empty (x : BVec n) : union x empty = x ∧ union empty x = x := by
  constructor <;> funext v <;> cases hx : x v <;> simp [union,empty,hx]

/-- The diff of two Boolean views is exactly the part of `current` absent
from `old`; union with the old view reconstructs the current view. -/
theorem view_diff_exact (old current : BVec n) (v : Fin n) :
    delta old current v = (current v && !old v) := rfl

theorem view_union_diff (old current : BVec n) :
    union old (delta old current) = union old current := by
  funext v
  cases ho : old v <;> cases hc : current v <;> simp [union,delta,ho,hc]

theorem view_diff_not_old (old current : BVec n) (v : Fin n)
    (h : delta old current v = true) : old v = false := by
  cases ho : old v <;> cases hc : current v <;> simp [delta,ho,hc] at h ⊢

/-- Newly derived facts are monotone in the diff direction: every member of
the diff belongs to the current view. -/
theorem view_diff_in_current (old current : BVec n) (v : Fin n)
    (h : delta old current v = true) : current v = true := by
  cases ho : old v <;> cases hc : current v <;> simp [delta,ho,hc] at h ⊢

end Round2.Layer2
