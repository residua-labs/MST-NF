import MSTNF.Layers.Boolean.Layer2
/-! The ground semiring engine treats a union of rule lists by one algebra.
The equations below retain occurrence order and multiplicity; they do not
assert that independently materialized fixed points can simply be unioned. -/

namespace Round2.Layer2

open Round2.Hypergraph Round2.Weighted

def mergeValues (R : OrderedSemiring A) (x y : Fin n → A) : Fin n → A :=
  fun i => R.add (x i) (y i)

theorem mergeValues_comm (R : OrderedSemiring A) (x y : Fin n → A) :
    mergeValues R x y = mergeValues R y x := by
  funext i
  exact R.add_comm (x i) (y i)

theorem mergeValues_assoc (R : OrderedSemiring A) (x y z : Fin n → A) :
    mergeValues R (mergeValues R x y) z =
      mergeValues R x (mergeValues R y z) := by
  funext i
  exact R.add_assoc (x i) (y i) (z i)

theorem mergeValues_empty (R : OrderedSemiring A) (x : Fin n → A) :
    mergeValues R x (fun _ => R.zero) = x ∧
      mergeValues R (fun _ => R.zero) x = x := by
  constructor
  · funext i
    exact R.add_zero (x i)
  · funext i
    rw [mergeValues, R.add_comm]
    exact R.add_zero (x i)

theorem mergeValues_idempotent (R : OrderedSemiring A)
    (hadd : ∀ a, R.add a a = a) (x : Fin n → A) :
    mergeValues R x x = x := by
  funext i
  exact hadd (x i)

theorem mergeValues_boolean_eq_union (x y : BVec n) :
    mergeValues boolean x y = union x y := rfl

theorem mergeValues_boolean_idempotent (x : Fin n → Bool) :
    mergeValues boolean x x = x := by
  exact mergeValues_idempotent boolean (by intro a; cases a <;> rfl) x

theorem mergeValues_maxplus_idempotent (x : Fin n → Option Nat) :
    mergeValues maxPlus x x = x :=
  mergeValues_idempotent maxPlus maxplus_idempotent x

theorem mergeValues_minplus_idempotent (x : Fin n → Option Nat) :
    mergeValues minPlus x x = x :=
  mergeValues_idempotent minPlus minplus_idempotent x

private theorem provenance_add_idempotent (a : Prov k) : pAdd a a = a := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with h | h <;> exact h
  · intro h
    exact Or.inl h

theorem mergeValues_provenance_idempotent (x : Fin n → Prov k) :
    mergeValues (provenance k) x x = x :=
  mergeValues_idempotent (provenance k) provenance_add_idempotent x

/-- Unioning rule lists combines their contributions by semiring addition. -/
theorem contribution_append (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (s : Fin n → A) (v : Fin n) :
    contribution R (E ++ F) s v =
      R.add (contribution R E s v) (contribution R F s v) := by
  induction E with
  | nil =>
      change contribution R F s v = R.add R.zero (contribution R F s v)
      rw [R.add_comm, R.add_zero]
  | cons ew es ih =>
      rcases ew with ⟨e, w⟩
      change R.add (if e.head = v then R.mul w (product R s e.prem) else R.zero)
          (contribution R (es ++ F) s v) =
        R.add (R.add
          (if e.head = v then R.mul w (product R s e.prem) else R.zero)
          (contribution R es s v)) (contribution R F s v)
      rw [ih]
      exact (R.add_assoc _ _ _).symm

/-- One round over the union of rules adds each side's contribution once.
The base is counted once, including for non-idempotent semirings. -/
theorem wStep_append (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b s : Fin n → A) :
    wStep R (E ++ F) b s =
      mergeValues R (wStep R E b s) (contribution R F s) := by
  funext v
  change R.add (b v) (contribution R (E ++ F) s v) =
    R.add (R.add (b v) (contribution R E s v)) (contribution R F s v)
  rw [contribution_append]
  exact (R.add_assoc _ _ _).symm

/-- Adding a nonnegative contribution cannot remove an existing one. -/
private theorem le_add_right (R : OrderedSemiring A) (a b : A) :
    R.le a (R.add a b) := by
  have h := R.add_mono a a R.zero b (R.refl a) (R.bottom b)
  rw [R.add_zero] at h
  exact h

theorem contribution_append_left (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (s : Fin n → A) (v : Fin n) :
    R.le (contribution R E s v) (contribution R (E ++ F) s v) := by
  rw [contribution_append]
  exact le_add_right R _ _

theorem contribution_append_right (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (s : Fin n → A) (v : Fin n) :
    R.le (contribution R F s v) (contribution R (E ++ F) s v) := by
  rw [contribution_append, R.add_comm]
  exact le_add_right R _ _

theorem wStep_append_left (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b s : Fin n → A) :
    VLe R (wStep R E b s) (wStep R (E ++ F) b s) := by
  intro v
  exact R.add_mono _ _ _ _ (R.refl _) (contribution_append_left R E F s v)

theorem wStep_append_right (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b s : Fin n → A) :
    VLe R (wStep R F b s) (wStep R (E ++ F) b s) := by
  intro v
  exact R.add_mono _ _ _ _ (R.refl _) (contribution_append_right R E F s v)

/-- Idempotent addition counts the shared base only once. -/
private theorem add_dup_base (R : OrderedSemiring A)
    (hadd : ∀ a, R.add a a = a) (a x y : A) :
    R.add (R.add a x) (R.add a y) = R.add a (R.add x y) := by
  calc
    R.add (R.add a x) (R.add a y)
        = R.add a (R.add x (R.add a y)) := R.add_assoc a x (R.add a y)
    _ = R.add a (R.add (R.add x a) y) := by rw [← R.add_assoc x a y]
    _ = R.add a (R.add (R.add a x) y) := by rw [R.add_comm x a]
    _ = R.add a (R.add a (R.add x y)) := by rw [R.add_assoc a x y]
    _ = R.add (R.add a a) (R.add x y) := (R.add_assoc a a (R.add x y)).symm
    _ = R.add a (R.add x y) := by rw [hadd a]

/-- For idempotent instances, one union round is the join of the two rounds
at the same input vector. This does not join independently computed outputs. -/
theorem wStep_append_join (R : OrderedSemiring A)
    (hadd : ∀ a, R.add a a = a)
    (E F : List (Edge n × A)) (b s : Fin n → A) :
    wStep R (E ++ F) b s =
      mergeValues R (wStep R E b s) (wStep R F b s) := by
  funext v
  change R.add (b v) (contribution R (E ++ F) s v) =
    R.add (R.add (b v) (contribution R E s v))
      (R.add (b v) (contribution R F s v))
  rw [contribution_append]
  exact (add_dup_base R hadd (b v) _ _).symm

/-- A vector is prefixed for the merged rules exactly when it is prefixed
for both inputs, for each idempotent semiring instance. -/
theorem union_prefixed_iff_parts (R : OrderedSemiring A)
    (hadd : ∀ a, R.add a a = a)
    (E F : List (Edge n × A)) (b t : Fin n → A) :
    VLe R (wStep R (E ++ F) b t) t ↔
      VLe R (wStep R E b t) t ∧ VLe R (wStep R F b t) t := by
  constructor
  · intro h
    constructor
    · intro v
      exact R.trans _ _ _ (wStep_append_left R E F b t v) (h v)
    · intro v
      exact R.trans _ _ _ (wStep_append_right R E F b t v) (h v)
  · rintro ⟨hE, hF⟩ v
    rw [wStep_append_join R hadd E F b t]
    change R.le (R.add (wStep R E b t v) (wStep R F b t v)) (t v)
    rw [← hadd (t v)]
    exact R.add_mono _ _ _ _ (hE v) (hF v)

/-- A stable merged run is the least vector prefixed for both rule lists.
The theorem requires a checked stabilization certificate. -/
theorem stable_union_least_joint (R : OrderedSemiring A)
    (hadd : ∀ a, R.add a a = a)
    (E F : List (Edge n × A)) (b : Fin n → A) (N : Nat)
    (stable : wStep R (E ++ F) b (wNaive R (E ++ F) b N) =
      wNaive R (E ++ F) b N) :
    (VLe R (wStep R E b (wNaive R (E ++ F) b N))
      (wNaive R (E ++ F) b N) ∧
     VLe R (wStep R F b (wNaive R (E ++ F) b N))
      (wNaive R (E ++ F) b N)) ∧
    ∀ t, VLe R (wStep R E b t) t → VLe R (wStep R F b t) t →
      VLe R (wNaive R (E ++ F) b N) t := by
  have hMerged : VLe R (wStep R (E ++ F) b
      (wNaive R (E ++ F) b N)) (wNaive R (E ++ F) b N) := by
    rw [stable]
    intro v
    exact R.refl _
  refine ⟨(union_prefixed_iff_parts R hadd E F b _).mp hMerged, ?_⟩
  intro t hE hF
  exact wNaive_below_prefixed R (E ++ F) b t
    ((union_prefixed_iff_parts R hadd E F b t).mpr ⟨hE, hF⟩) N

/-- The shared reduction target for concrete semiring instances. -/
abbrev JointLeast (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b u : Fin n → A) : Prop :=
  (VLe R (wStep R E b u) u ∧ VLe R (wStep R F b u) u) ∧
    ∀ t, VLe R (wStep R E b t) t → VLe R (wStep R F b t) t → VLe R u t

theorem jointLeast_unique (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b u v : Fin n → A)
    (hu : JointLeast R E F b u) (hv : JointLeast R E F b v) : u = v := by
  have huv := hu.2 v hv.1.1 hv.1.2
  have hvu := hv.2 u hu.1.1 hu.1.2
  funext i
  exact R.antisymm _ _ (huv i) (hvu i)

/-- Each concrete instance below reduces its merged-rule law to the same
generic proof, with only its additive idempotence supplied. -/
theorem boolean_union_least_joint
    (E F : List (Edge n × Bool)) (b : Fin n → Bool) (N : Nat)
    (stable : wStep boolean (E ++ F) b (wNaive boolean (E ++ F) b N) =
      wNaive boolean (E ++ F) b N) :
    JointLeast boolean E F b (wNaive boolean (E ++ F) b N) :=
  stable_union_least_joint boolean (by intro a; cases a <;> rfl) E F b N stable

theorem maxplus_union_least_joint
    (E F : List (Edge n × Option Nat)) (b : Fin n → Option Nat) (N : Nat)
    (stable : wStep maxPlus (E ++ F) b (wNaive maxPlus (E ++ F) b N) =
      wNaive maxPlus (E ++ F) b N) :
    JointLeast maxPlus E F b (wNaive maxPlus (E ++ F) b N) :=
  stable_union_least_joint maxPlus maxplus_idempotent E F b N stable

theorem minplus_union_least_joint
    (E F : List (Edge n × Option Nat)) (b : Fin n → Option Nat) (N : Nat)
    (stable : wStep minPlus (E ++ F) b (wNaive minPlus (E ++ F) b N) =
      wNaive minPlus (E ++ F) b N) :
    JointLeast minPlus E F b (wNaive minPlus (E ++ F) b N) :=
  stable_union_least_joint minPlus minplus_idempotent E F b N stable

theorem provenance_union_least_joint
    (E F : List (Edge n × Prov k)) (b : Fin n → Prov k) (N : Nat)
    (stable : wStep (provenance k) (E ++ F) b
      (wNaive (provenance k) (E ++ F) b N) =
      wNaive (provenance k) (E ++ F) b N) :
    JointLeast (provenance k) E F b
      (wNaive (provenance k) (E ++ F) b N) :=
  stable_union_least_joint (provenance k) provenance_add_idempotent E F b N stable

/-- A certified stable run over the merged rule list contains every finite
round of either input. The merged run re-evaluates cross-rule dependencies. -/
theorem stable_union_contains_parts (R : OrderedSemiring A)
    (E F : List (Edge n × A)) (b : Fin n → A) (N M K : Nat)
    (stable : wStep R (E ++ F) b (wNaive R (E ++ F) b K) =
      wNaive R (E ++ F) b K) :
    VLe R (wNaive R E b N) (wNaive R (E ++ F) b K) ∧
      VLe R (wNaive R F b M) (wNaive R (E ++ F) b K) := by
  let t := wNaive R (E ++ F) b K
  have hStable : wStep R (E ++ F) b t = t := stable
  have hLeft : VLe R (wStep R E b t) t := by
    intro v
    simpa only [hStable] using (wStep_append_left R E F b t v)
  have hRight : VLe R (wStep R F b t) t := by
    intro v
    simpa only [hStable] using (wStep_append_right R E F b t v)
  exact ⟨wNaive_below_prefixed R E b t hLeft N,
    wNaive_below_prefixed R F b t hRight M⟩

end Round2.Layer2
