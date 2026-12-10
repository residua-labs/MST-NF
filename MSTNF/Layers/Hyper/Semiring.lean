import MSTNF.Layers.Hyper.Hypergraph
namespace Round2.Weighted
open Round2 Round2.Hypergraph

/-- Ordered commutative semiring, with zero as bottom. This is a special
case of POPS; no false identification of idempotence with stability. -/
structure OrderedSemiring (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
  antisymm : ∀ a b, le a b → le b a → a = b
  bottom : ∀ a, le zero a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_zero : ∀ a, mul a zero = zero
  distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mono : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  mul_mono : ∀ a b c d, le a b → le c d → le (mul a c) (mul b d)

def VLe (R : OrderedSemiring A) (x y : Fin n → A) : Prop := ∀ i, R.le (x i) (y i)
def product (R : OrderedSemiring A) (s : Fin n → A) : List (Fin n) → A
  | [] => R.one
  | p::ps => R.mul (s p) (product R s ps)

def contribution (R : OrderedSemiring A) (E : List (Edge n × A)) (s : Fin n → A) (v : Fin n) : A :=
  match E with
  | [] => R.zero
  | (e,w)::es => R.add (if e.head = v then R.mul w (product R s e.prem) else R.zero)
      (contribution R es s v)

/-- Exactly b + sum_e w_e * product_p x_p. There is NO extra old-state
accumulation term: such a term can double count for non-idempotent addition. -/
def wStep (R : OrderedSemiring A) (E : List (Edge n × A)) (b s : Fin n → A) : Fin n → A :=
  fun v => R.add (b v) (contribution R E s v)

def wNaive (R : OrderedSemiring A) (E : List (Edge n × A)) (b : Fin n → A) : Nat → Fin n → A :=
  iterate (wStep R E b) (fun _ => R.zero)

theorem product_mono (R : OrderedSemiring A) (x y : Fin n → A)
    (h : VLe R x y) (ps : List (Fin n)) : R.le (product R x ps) (product R y ps) := by
  induction ps with
  | nil => exact R.refl _
  | cons p ps ih => exact R.mul_mono _ _ _ _ (h p) ih

theorem contribution_mono (R : OrderedSemiring A) (E : List (Edge n × A))
    (x y : Fin n → A) (h : VLe R x y) (v : Fin n) :
    R.le (contribution R E x v) (contribution R E y v) := by
  induction E with
  | nil => exact R.refl _
  | cons ew es ih =>
      rcases ew with ⟨e,w⟩
      simp only [contribution]
      apply R.add_mono _ _ _ _ _ ih
      split
      · exact R.mul_mono _ _ _ _ (R.refl w) (product_mono R x y h e.prem)
      · exact R.refl _

theorem wStep_mono (R : OrderedSemiring A) (E : List (Edge n × A)) (b x y : Fin n → A)
    (h : VLe R x y) : VLe R (wStep R E b x) (wStep R E b y) := by
  intro v; exact R.add_mono _ _ _ _ (R.refl _) (contribution_mono R E x y h v)

theorem wNaive_ascending (R : OrderedSemiring A) (E : List (Edge n × A)) (b : Fin n → A) (k : Nat) :
    VLe R (wNaive R E b k) (wNaive R E b (k+1)) := by
  induction k with
  | zero => intro v; exact R.bottom _
  | succ k ih => exact wStep_mono R E b _ _ ih

theorem wNaive_below_prefixed (R : OrderedSemiring A) (E : List (Edge n × A))
    (b t : Fin n → A) (prefixed : VLe R (wStep R E b t) t) (k : Nat) : VLe R (wNaive R E b k) t := by
  induction k with
  | zero => intro v; exact R.bottom _
  | succ k ih =>
      have hm := wStep_mono R E b _ t ih
      intro v; exact R.trans _ _ _ (hm v) (prefixed v)

/-- A checked stabilization certificate yields the LEAST fixed point. Finding
that certificate requires a convergence condition; it is not assumed free. -/
theorem weighted_least_fixed_point (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (N : Nat)
    (stable : wStep R E b (wNaive R E b N) = wNaive R E b N) :
    wStep R E b (wNaive R E b N) = wNaive R E b N ∧
      ∀ t, VLe R (wStep R E b t) t → VLe R (wNaive R E b N) t :=
  ⟨stable,fun t ht => wNaive_below_prefixed R E b t ht N⟩

/-- Two checked stabilization rounds denote the same least fixed point.
This is uniqueness of the least solution, not uniqueness of every solution. -/
theorem weighted_least_fixed_point_unique (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (N M : Nat)
    (stableN : wStep R E b (wNaive R E b N) = wNaive R E b N)
    (stableM : wStep R E b (wNaive R E b M) = wNaive R E b M) :
    wNaive R E b N = wNaive R E b M := by
  have hN := weighted_least_fixed_point R E b N stableN
  have hM := weighted_least_fixed_point R E b M stableM
  have hpN : VLe R (wStep R E b (wNaive R E b N)) (wNaive R E b N) := by
    rw [stableN]
    intro i
    exact R.refl _
  have hpM : VLe R (wStep R E b (wNaive R E b M)) (wNaive R E b M) := by
    rw [stableM]
    intro i
    exact R.refl _
  funext i
  exact R.antisymm _ _ (hN.2 _ hpM i) (hM.2 _ hpN i)

/-- Abo Khamis et al. scalar stability: 1+u+...+u^p = 1+u+...+u^(p+1).
This definition is NOT a claim to have re-proved their general polynomial
convergence characterization. Finite-height instances are proved below. -/
def series (R : OrderedSemiring A) (u : A) (p : Nat) : A :=
  iterate (fun x => R.add R.one (R.mul u x)) R.zero (p+1)
def PStable (R : OrderedSemiring A) (p : Nat) : Prop := ∀ u, series R u p = series R u (p+1)
def Stable (R : OrderedSemiring A) : Prop := ∀ u, ∃ p, series R u p = series R u (p+1)

def mpAdd : Option Nat → Option Nat → Option Nat
  | none, y => y | x, none => x | some x, some y => some (max x y)
def mpMul : Option Nat → Option Nat → Option Nat
  | some x, some y => some (x+y) | _,_ => none
def mpLe : Option Nat → Option Nat → Prop
  | none,_ => True | some _,none => False | some x,some y => x ≤ y

def maxPlus : OrderedSemiring (Option Nat) where
  zero := none
  one := some 0
  add := mpAdd
  mul := mpMul
  le := mpLe
  refl := by intro a; cases a <;> simp [mpLe]
  trans := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mpLe] <;> omega
  antisymm := by intro a b; cases a <;> cases b <;> simp [mpLe] <;> omega
  bottom := by intro a; trivial
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mpAdd] <;> omega
  add_comm := by intro a b; cases a <;> cases b <;> simp [mpAdd] <;> omega
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mpMul,Nat.add_assoc]
  mul_comm := by intro a b; cases a <;> cases b <;> simp [mpMul,Nat.add_comm]
  mul_one := by intro a; cases a <;> simp [mpMul]
  mul_zero := by intro a; cases a <;> rfl
  distrib := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mpMul,mpAdd] <;> omega
  add_mono := by intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [mpLe,mpAdd] <;> omega
  mul_mono := by intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [mpLe,mpMul] <;> omega

theorem maxplus_idempotent (a : Option Nat) : mpAdd a a = a := by cases a <;> simp [mpAdd]

def positiveCycle (x : Option Nat) : Option Nat := mpAdd (some 0) (mpMul (some 1) x)

theorem positive_cycle_iteration (k : Nat) : iterate positiveCycle none (k+1) = some k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change positiveCycle (iterate positiveCycle none (k+1)) = some (k+1)
      rw [ih]
      simp [positiveCycle,mpAdd,mpMul,Nat.add_comm]

theorem positive_cycle_never_fixed (x : Option Nat) : positiveCycle x ≠ x := by
  cases x with
  | none => intro h; cases h
  | some x =>
      intro h
      have step : positiveCycle (some x) = some (x+1) := by
        simp only [positiveCycle,mpMul,mpAdd,Nat.zero_max,Nat.add_comm]
      rw [step] at h
      have bad : x+1 = x := Option.some.inj h
      omega

theorem maxplus_not_stable : ¬ Stable maxPlus := by
  intro h
  obtain ⟨p,hp⟩ := h (some 1)
  change iterate positiveCycle none (p+1) = iterate positiveCycle none (p+1+1) at hp
  rw [positive_cycle_iteration,positive_cycle_iteration] at hp
  have bad : p = p+1 := Option.some.inj hp
  omega

/-- This scalar recurrence is literally the single positive-weight self-loop
of the SAME weighted hypergraph equation. -/
theorem maxplus_hyperedge_equation (x : Fin 1 → Option Nat) :
    wStep maxPlus [(⟨0,[0]⟩,some 1)] (fun _ => some 0) x 0 = positiveCycle (x 0) := by
  simp [wStep,contribution,product,maxPlus,positiveCycle,mpMul,mpAdd]
  cases x 0 <;> rfl

/-- Non-negative (min,+), represented with `none` as infinity. The order is
the information order required by the least-fixed-point theorem: infinity is
bottom, and among finite values larger numeric cost is lower. -/
def mnAdd : Option Nat → Option Nat → Option Nat
  | none, y => y | x, none => x | some x, some y => some (min x y)
def mnMul : Option Nat → Option Nat → Option Nat
  | some x, some y => some (x+y) | _,_ => none
def mnLe : Option Nat → Option Nat → Prop
  | none,_ => True | some _,none => False | some x,some y => y ≤ x

def minPlus : OrderedSemiring (Option Nat) where
  zero := none
  one := some 0
  add := mnAdd
  mul := mnMul
  le := mnLe
  refl := by intro a; cases a <;> simp [mnLe]
  trans := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mnLe] <;> omega
  antisymm := by intro a b; cases a <;> cases b <;> simp [mnLe] <;> omega
  bottom := by intro a; trivial
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mnAdd] <;> omega
  add_comm := by intro a b; cases a <;> cases b <;> simp [mnAdd] <;> omega
  add_zero := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mnMul,Nat.add_assoc]
  mul_comm := by intro a b; cases a <;> cases b <;> simp [mnMul,Nat.add_comm]
  mul_one := by intro a; cases a <;> simp [mnMul]
  mul_zero := by intro a; cases a <;> rfl
  distrib := by intro a b c; cases a <;> cases b <;> cases c <;> simp [mnMul,mnAdd] <;> omega
  add_mono := by intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [mnLe,mnAdd] <;> omega
  mul_mono := by intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> simp [mnLe,mnMul] <;> omega

theorem minplus_idempotent (a : Option Nat) : mnAdd a a = a := by
  cases a <;> simp [mnAdd]

/-- Non-negative (min,+) is scalar-stable at the first round: the unit route
cost `0` dominates every non-negative extension of it. -/
theorem minplus_zero_stable : PStable minPlus 0 := by
  intro u
  cases u <;> simp [PStable,series,iterate,minPlus,mnAdd,mnMul]

theorem minplus_stable : Stable minPlus := by
  intro u; exact ⟨0,minplus_zero_stable u⟩

/-- Generic least-fixpoint law specialized to non-negative (min,+). This is
the layer-2 theorem consumers cite; convergence evidence is the separately
checked stabilization equality. -/
theorem minplus_least_fixed_point (E : List (Edge n × Option Nat))
    (b : Fin n → Option Nat) (N : Nat)
    (stable : wStep minPlus E b (wNaive minPlus E b N) = wNaive minPlus E b N) :
    wStep minPlus E b (wNaive minPlus E b N) = wNaive minPlus E b N ∧
      ∀ t, VLe minPlus (wStep minPlus E b t) t → VLe minPlus (wNaive minPlus E b N) t :=
  weighted_least_fixed_point minPlus E b N stable

/-- Generic least-fixpoint law specialized to (max,+). Stability is not
asserted: positive cycles are non-convergent and remain a named refusal. -/
theorem maxplus_least_fixed_point (E : List (Edge n × Option Nat))
    (b : Fin n → Option Nat) (N : Nat)
    (stable : wStep maxPlus E b (wNaive maxPlus E b N) = wNaive maxPlus E b N) :
    wStep maxPlus E b (wNaive maxPlus E b N) = wNaive maxPlus E b N ∧
      ∀ t, VLe maxPlus (wStep maxPlus E b t) t → VLe maxPlus (wNaive maxPlus E b N) t :=
  weighted_least_fixed_point maxPlus E b N stable

/-- Saturating counting at 2: finite, non-idempotent, genuinely a semiring. -/
abbrev Count2 := Fin 3
def cAdd (x y : Count2) : Count2 := ⟨min 2 (x.val+y.val),by omega⟩
def cMul (x y : Count2) : Count2 := ⟨min 2 (x.val*y.val),by omega⟩
def count2 : OrderedSemiring Count2 where
  zero := 0
  one := 1
  add := cAdd
  mul := cMul
  le := fun a b => a.val ≤ b.val
  refl := by decide
  trans := by decide
  antisymm := by decide
  bottom := by decide
  add_assoc := by decide
  add_comm := by decide
  add_zero := by decide
  mul_assoc := by decide
  mul_comm := by decide
  mul_one := by decide
  mul_zero := by decide
  distrib := by decide
  add_mono := by decide
  mul_mono := by decide

theorem bounded_count_not_idempotent : cAdd 1 1 ≠ (1 : Count2) := by decide
theorem bounded_count_one_stable : PStable count2 1 := by unfold PStable; decide
theorem bounded_count_cycle_converges :
    series count2 1 0 = 1 ∧ series count2 1 1 = 2 ∧ series count2 1 2 = 2 := by decide

end Round2.Weighted
