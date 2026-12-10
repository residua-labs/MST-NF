import MSTNF.Layers.Hyper.HyperExamples
namespace Round2.Weighted
open Round2 Round2.Hypergraph

def boolean : OrderedSemiring Bool where
  zero := false
  one := true
  add := Bool.or
  mul := Bool.and
  le := fun a b => a = true → b = true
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

theorem boolean_zero_stable : PStable boolean 0 := by unfold PStable; decide

def weightedTrue (E : Graph n) : List (Edge n × Bool) := E.map (fun e => (e,true))

theorem product_boolean (s : BVec n) (ps : List (Fin n)) : product boolean s ps = ps.all s := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      change (s p && product boolean s ps) = (s p && ps.all s)
      rw [ih]

theorem contribution_boolean (E : Graph n) (s : BVec n) (v : Fin n) :
    contribution boolean (weightedTrue E) s v = heads E s v := by
  induction E with
  | nil => rfl
  | cons e es ih =>
      change boolean.add (if e.head = v then boolean.mul true (product boolean s e.prem) else false)
        (contribution boolean (weightedTrue es) s v) = _
      rw [ih,product_boolean]
      by_cases h : e.head = v <;> simp [heads,enabled,boolean,h,List.any_cons]

theorem wStep_boolean (E : Graph n) (b s : BVec n) :
    wStep boolean (weightedTrue E) b s = fun v => b v || heads E s v := by
  funext v; exact congrArg (Bool.or (b v)) (contribution_boolean E s v)

/-- The inflationary Horn implementation and the pure semiring polynomial
agree at EVERY iteration from bottom, not just at their terminal values. -/
theorem boolean_semiring_agrees (E : Graph n) (b : BVec n) (k : Nat) :
    wNaive boolean (weightedTrue E) b k = naive E b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b k) =
        step E b (naive E b k)
      rw [ih,wStep_boolean]
      funext v
      have ha := wNaive_ascending boolean (weightedTrue E) b k v
      change wNaive boolean (weightedTrue E) b k v = true →
        wStep boolean (weightedTrue E) b (wNaive boolean (weightedTrue E) b k) v = true at ha
      rw [ih,wStep_boolean] at ha
      change (b v || heads E (naive E b k) v) = (b v || naive E b k v || heads E (naive E b k) v)
      cases hb : b v <;> cases hs : naive E b k v <;> cases hh : heads E (naive E b k) v <;>
        simp_all only [Bool.false_or,Bool.true_or,Bool.false_eq_true]

end Round2.Weighted
