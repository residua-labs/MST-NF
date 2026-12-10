import MSTNF.Layers.Hyper.Semiring
/-! Finite-universe which-provenance (lineage) semiring.

A provenance variable is one of finitely many edge/fact identifiers `Fin k`.
A monomial is the finite subset of variables used together, represented as a
bit vector. A value is a set of such monomials. Addition is union; product is
pairwise union of monomials. This is the positive Boolean provenance semiring
used for lineage/support queries; unlike the empty one-element semiring it has
distinct zero and one and nontrivial finite values. -/

namespace Round2.Weighted
open Round2 Round2.Hypergraph

/-- A finite monomial over `k` provenance variables. -/
abbrev ProvMono (k : Nat) := Fin k → Bool

/-- Extensional finite provenance values. The finite universe makes every
value finitely representable; proof-level extensional equality is enough for
the algebra and keeps this layer independent of any container library. -/
structure Prov (k : Nat) where
  mem : ProvMono k → Prop

def pEmpty (k : Nat) : ProvMono k := fun _ => false
def pUnion (a b : ProvMono k) : ProvMono k := fun i => a i || b i

theorem pUnion_comm (a b : ProvMono k) : pUnion a b = pUnion b a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [pUnion,ha,hb]

theorem pUnion_assoc (a b c : ProvMono k) : pUnion (pUnion a b) c = pUnion a (pUnion b c) := by
  funext i
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [pUnion,ha,hb,hc]

def pZero (k : Nat) : Prov k := ⟨fun _ => False⟩
def pOne (k : Nat) : Prov k := ⟨fun s => s = fun _ => false⟩
def pAdd (a b : Prov k) : Prov k := ⟨fun s => a.mem s ∨ b.mem s⟩
def pMul (a b : Prov k) : Prov k :=
  ⟨fun s => ∃ x y, a.mem x ∧ b.mem y ∧ pUnion x y = s⟩
def pLe (a b : Prov k) : Prop := ∀ s, a.mem s → b.mem s

theorem prov_ext {a b : Prov k} (h : ∀ s, a.mem s ↔ b.mem s) : a = b := by
  cases a; cases b
  congr
  funext s
  exact propext (h s)

theorem pUnion_empty_right (a : ProvMono k) : pUnion a (fun _ => false) = a := by
  funext i
  cases ha : a i <;> simp [pUnion,ha]

theorem pUnion_empty_left (a : ProvMono k) : pUnion (fun _ => false) a = a := by
  funext i
  cases ha : a i <;> simp [pUnion,ha]

theorem padd_assoc (a b c : Prov k) : pAdd (pAdd a b) c = pAdd a (pAdd b c) := by
  apply prov_ext
  intro s
  constructor
  · intro h; rcases h with (hab | hc)
    · rcases hab with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc)
  · intro h; rcases h with (ha | hbc)
    · exact Or.inl (Or.inl ha)
    · rcases hbc with hb | hc
      · exact Or.inl (Or.inr hb)
      · exact Or.inr hc

theorem padd_comm (a b : Prov k) : pAdd a b = pAdd b a := by
  apply prov_ext
  intro s
  exact or_comm

theorem padd_zero (a : Prov k) : pAdd a (pZero k) = a := by
  apply prov_ext
  intro s
  constructor
  · intro h; rcases h with ha | hf
    · exact ha
    · cases hf
  · intro ha; exact Or.inl ha

theorem pmul_assoc (a b c : Prov k) : pMul (pMul a b) c = pMul a (pMul b c) := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with ⟨xy,z,hab,hc,hxyz⟩
    rcases hab with ⟨x,y,ha,hb,hxy⟩
    refine ⟨x,pUnion y z,ha,⟨y,z,hb,hc,rfl⟩, ?_⟩
    rw [← hxyz,← hxy,pUnion_assoc]
  · intro h
    rcases h with ⟨x,yz,ha,hbc,hxyz⟩
    rcases hbc with ⟨y,z,hb,hc,hyz⟩
    refine ⟨pUnion x y,z,⟨x,y,ha,hb,rfl⟩,hc, ?_⟩
    rw [← hxyz,← hyz,← pUnion_assoc]

theorem pmul_comm (a b : Prov k) : pMul a b = pMul b a := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with ⟨x,y,ha,hb,hxy⟩
    exact ⟨y,x,hb,ha,by rw [← hxy,pUnion_comm]⟩
  · intro h
    rcases h with ⟨y,x,hb,ha,hyx⟩
    exact ⟨x,y,ha,hb,by rw [← hyx,pUnion_comm]⟩

theorem pmul_one (a : Prov k) : pMul a (pOne k) = a := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with ⟨x,y,ha,hy,hxy⟩
    subst y
    rw [← hxy,pUnion_empty_right]
    exact ha
  · intro ha
    exact ⟨s,fun _ => false,ha,rfl,pUnion_empty_right s⟩

theorem pmul_zero (a : Prov k) : pMul a (pZero k) = pZero k := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with ⟨_,_,_,hf,_⟩
    cases hf
  · intro h
    cases h

theorem pmul_distrib (a b c : Prov k) :
    pMul a (pAdd b c) = pAdd (pMul a b) (pMul a c) := by
  apply prov_ext
  intro s
  constructor
  · intro h
    rcases h with ⟨x,y,ha,hbc,hxy⟩
    rcases hbc with hb | hc
    · exact Or.inl ⟨x,y,ha,hb,hxy⟩
    · exact Or.inr ⟨x,y,ha,hc,hxy⟩
  · intro h
    rcases h with h | h
    · rcases h with ⟨x,y,ha,hb,hxy⟩
      exact ⟨x,y,ha,Or.inl hb,hxy⟩
    · rcases h with ⟨x,y,ha,hc,hxy⟩
      exact ⟨x,y,ha,Or.inr hc,hxy⟩

theorem padd_mono (a b c d : Prov k) (hab : pLe a b) (hcd : pLe c d) :
    pLe (pAdd a c) (pAdd b d) := by
  intro s h
  rcases h with ha | hc
  · exact Or.inl (hab s ha)
  · exact Or.inr (hcd s hc)

theorem pmul_mono (a b c d : Prov k) (hab : pLe a b) (hcd : pLe c d) :
    pLe (pMul a c) (pMul b d) := by
  intro s h
  rcases h with ⟨x,y,ha,hc,hxy⟩
  exact ⟨x,y,hab x ha,hcd y hc,hxy⟩

/-- The finite-universe provenance instance. Its product unions supports, so
it is a semiring of positive provenance polynomials with Boolean coefficients
(which-provenance), not merely a truth lattice. -/
def provenance (k : Nat) : OrderedSemiring (Prov k) where
  zero := pZero k
  one := pOne k
  add := pAdd
  mul := pMul
  le := pLe
  refl := by intro a s h; exact h
  trans := by intro a b c hab hbc s h; exact hbc s (hab s h)
  antisymm := by
    intro a b hab hba
    apply prov_ext
    intro s
    exact ⟨fun h => hab s h,fun h => hba s h⟩
  bottom := by intro a s h; cases h
  add_assoc := padd_assoc
  add_comm := padd_comm
  add_zero := padd_zero
  mul_assoc := pmul_assoc
  mul_comm := pmul_comm
  mul_one := pmul_one
  mul_zero := pmul_zero
  distrib := pmul_distrib
  add_mono := padd_mono
  mul_mono := pmul_mono

/-- Generic least-fixpoint law specialized to finite-universe provenance.
The stabilization equality is the instance's convergence evidence; the least
property and uniqueness among prefixed points are proved once here. -/
theorem provenance_least_fixed_point (k : Nat) (E : List (Edge n × Prov k))
    (b : Fin n → Prov k) (N : Nat)
    (stable : wStep (provenance k) E b (wNaive (provenance k) E b N) =
      wNaive (provenance k) E b N) :
    wStep (provenance k) E b (wNaive (provenance k) E b N) =
      wNaive (provenance k) E b N ∧
      ∀ t, VLe (provenance k) (wStep (provenance k) E b t) t →
        VLe (provenance k) (wNaive (provenance k) E b N) t :=
  weighted_least_fixed_point (provenance k) E b N stable

end Round2.Weighted
