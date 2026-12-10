import MSTNF.Layers.Hyper.Iteration
namespace Round2.Hypergraph
open Round2

structure Edge (n : Nat) where
  head : Fin n
  prem : List (Fin n)
  deriving DecidableEq, Repr

abbrev Graph (n : Nat) := List (Edge n)
def empty : BVec n := fun _ => false
def union (x y : BVec n) : BVec n := fun v => x v || y v
def delta (old current : BVec n) : BVec n := fun v => current v && !old v
def enabled (s : BVec n) (e : Edge n) : Bool := e.prem.all s
def heads (E : Graph n) (s : BVec n) (v : Fin n) : Bool :=
  E.any (fun e => decide (e.head = v) && enabled s e)
/-- Boolean immediate consequences with retained facts. This is the
inflationary Horn form; do not add this retention term to non-idempotent counts. -/
def step (E : Graph n) (b s : BVec n) : BVec n :=
  fun v => b v || s v || heads E s v

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

@[simp] theorem enabled_iff (s : BVec n) (e : Edge n) :
    enabled s e = true ↔ ∀ p ∈ e.prem, s p = true := by
  simp [enabled,List.all_eq_true]

@[simp] theorem heads_iff (E : Graph n) (s : BVec n) (v : Fin n) :
    heads E s v = true ↔ ∃ e ∈ E, e.head = v ∧ ∀ p ∈ e.prem, s p = true := by
  simp [heads,List.any_eq_true,Bool.and_eq_true,enabled_iff]

@[simp] theorem step_iff (E : Graph n) (b s : BVec n) (v : Fin n) :
    step E b s v = true ↔ b v = true ∨ s v = true ∨ heads E s v = true := by
  simp only [step,Bool.or_eq_true,or_assoc]

theorem empty_le (s : BVec n) : Included empty s := by
  intro v h; cases h

theorem step_infl (E : Graph n) (b s : BVec n) : Included s (step E b s) := by
  intro v hv; exact (step_iff E b s v).mpr (Or.inr (Or.inl hv))

theorem base_step (E : Graph n) (b s : BVec n) : Included b (step E b s) := by
  intro v hv; exact (step_iff E b s v).mpr (Or.inl hv)

theorem heads_mono (E : Graph n) {s t : BVec n} (h : Included s t) :
    Included (heads E s) (heads E t) := by
  intro v hv
  obtain ⟨e,he,hh,hp⟩ := (heads_iff E s v).mp hv
  exact (heads_iff E t v).mpr ⟨e,he,hh,fun p hm => h p (hp p hm)⟩

theorem step_mono (E : Graph n) (b : BVec n) {s t : BVec n} (h : Included s t) :
    Included (step E b s) (step E b t) := by
  intro v hv
  rcases (step_iff E b s v).mp hv with hb | hs | he
  · exact (step_iff E b t v).mpr (Or.inl hb)
  · exact (step_iff E b t v).mpr (Or.inr (Or.inl (h v hs)))
  · exact (step_iff E b t v).mpr (Or.inr (Or.inr (heads_mono E h v he)))

def Saturated (E : Graph n) (b s : BVec n) : Prop :=
  Included b s ∧ ∀ e ∈ E, (∀ p ∈ e.prem, s p = true) → s e.head = true

theorem closed_iff_fixed (E : Graph n) (b s : BVec n) :
    Saturated E b s ↔ step E b s = s := by
  constructor
  · intro h
    apply included_antisymm
    · intro v hv
      rcases (step_iff E b s v).mp hv with hb | hs | he
      · exact h.1 v hb
      · exact hs
      · obtain ⟨e,hm,rfl,hp⟩ := (heads_iff E s v).mp he
        exact h.2 e hm hp
    · exact step_infl E b s
  · intro h
    constructor
    · intro v hb; rw [← h]; exact base_step E b s v hb
    · intro e he hp
      have hh : heads E s e.head = true := (heads_iff E s _).mpr ⟨e,he,rfl,hp⟩
      rw [← h]
      exact (step_iff E b s _).mpr (Or.inr (Or.inr hh))

def naive (E : Graph n) (b : BVec n) : Nat → BVec n := iterate (step E b) empty
def closure (E : Graph n) (b : BVec n) : BVec n := naive E b n

theorem closure_fixed (E : Graph n) (b : BVec n) : step E b (closure E b) = closure E b :=
  boolean_bound_fixed (step E b) (step_infl E b) empty

theorem closure_closed (E : Graph n) (b : BVec n) : Saturated E b (closure E b) :=
  (closed_iff_fixed E b _).mpr (closure_fixed E b)

theorem naive_le_closed (E : Graph n) (b t : BVec n) (h : Saturated E b t) (k : Nat) :
    Included (naive E b k) t := by
  induction k with
  | zero => exact empty_le t
  | succ k ih =>
      have hm := step_mono E b ih
      rw [(closed_iff_fixed E b t).mp h] at hm
      exact hm

theorem least_fixed_point (E : Graph n) (b : BVec n) :
    Saturated E b (closure E b) ∧ ∀ t, Saturated E b t → Included (closure E b) t :=
  ⟨closure_closed E b,fun t h => naive_le_closed E b t h n⟩

theorem closure_base (E : Graph n) (b : BVec n) : Included b (closure E b) :=
  (closure_closed E b).1

theorem closure_mono {E F : Graph n} {b c : BVec n}
    (edges : ∀ e ∈ E, e ∈ F) (bases : Included b c) : Included (closure E b) (closure F c) := by
  apply naive_le_closed
  constructor
  · exact included_trans bases (closure_base F c)
  · intro e he hp; exact (closure_closed F c).2 e (edges e he) hp

/-- Insert-only continuation, including added edges. Cached facts must come
from a subgraph and weaker base of THIS pinned query/trust interpretation. -/
theorem insert_only_continuation (E F : Graph n) (b c : BVec n)
    (edges : ∀ e ∈ E, e ∈ F) (bases : Included b c) :
    closure F (union (closure E b) c) = closure F c := by
  apply included_antisymm
  · apply naive_le_closed
    constructor
    · intro v hv
      have split : closure E b v = true ∨ c v = true := by simpa only [union,Bool.or_eq_true] using hv
      rcases split with ho | hn
      · exact closure_mono edges bases v ho
      · exact closure_base F c v hn
    · exact (closure_closed F c).2
  · apply closure_mono (fun _ h => h)
    intro v hv; simp only [union,hv,Bool.or_true]

/-- A logical derivation: ALL premises, alternatives across edges. -/
inductive Derives (E : Graph n) (b : BVec n) : Fin n → Prop where
  | base (v : Fin n) : b v = true → Derives E b v
  | edge (e : Edge n) : e ∈ E → (∀ p ∈ e.prem, Derives E b p) → Derives E b e.head

theorem derives_in_closure (E : Graph n) (b : BVec n) (v : Fin n)
    (h : Derives E b v) : closure E b v = true := by
  induction h with
  | base v hv => exact closure_base E b v hv
  | edge e he hp ih => exact (closure_closed E b).2 e he ih

theorem naive_derives (E : Graph n) (b : BVec n) (k : Nat) :
    ∀ v, naive E b k v = true → Derives E b v := by
  induction k with
  | zero => intro v hv; cases hv
  | succ k ih =>
      intro v hv
      rcases (step_iff E b (naive E b k) v).mp hv with hb | hs | he
      · exact Derives.base v hb
      · exact ih v hs
      · obtain ⟨e,hm,rfl,hp⟩ := (heads_iff E _ v).mp he
        exact Derives.edge e hm (fun p hm => ih p (hp p hm))

theorem membership_iff_derives (E : Graph n) (b : BVec n) (v : Fin n) :
    closure E b v = true ↔ Derives E b v :=
  ⟨naive_derives E b n v,derives_in_closure E b v⟩

end Round2.Hypergraph
