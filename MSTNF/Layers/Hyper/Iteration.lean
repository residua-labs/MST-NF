import Lean.Elab.Tactic.Omega
namespace Round2

def iterate (F : A → A) (start : A) : Nat → A
  | 0 => start
  | n+1 => F (iterate F start n)

theorem iterate_fixed (F : A → A) (s : A) (h : F s = s) (n : Nat) :
    iterate F s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate, ih, h]

theorem iterate_add (F : A → A) (s : A) (n m : Nat) :
    iterate F s (n+m) = iterate F (iterate F s n) m := by
  induction m with
  | zero => simp [iterate]
  | succ m ih => exact congrArg F ih

/-- A rank bound is a sufficient finite-convergence certificate. It is not
claimed to be the full stable-semiring characterization of Abo Khamis et al. -/
theorem ranked_stabilizes [DecidableEq A] (F : A → A) (s : A)
    (rank : A → Nat) (bound : Nat)
    (bounded : ∀ x, rank x ≤ bound)
    (progress : ∀ x, F x ≠ x → rank x < rank (F x)) :
    ∃ k, k ≤ bound ∧ iterate F s (k+1) = iterate F s k := by
  have grow : ∀ n, (∃ k, k < n ∧ iterate F s (k+1) = iterate F s k) ∨
      rank s + n ≤ rank (iterate F s n) := by
    intro n
    induction n with
    | zero => exact Or.inr (by simp [iterate])
    | succ n ih =>
        rcases ih with ⟨k,hk,heq⟩ | hg
        · exact Or.inl ⟨k,by omega,heq⟩
        · by_cases he : F (iterate F s n) = iterate F s n
          · exact Or.inl ⟨n,by omega,he⟩
          · have hp := progress (iterate F s n) he
            exact Or.inr (by simp only [iterate]; omega)
  rcases grow (bound+1) with ⟨k,hk,he⟩ | hg
  · exact ⟨k,by omega,he⟩
  · have hb := bounded (iterate F s (bound+1)); omega

/-- After the first fixed point, all later iterations are equal. -/
theorem stable_after (F : A → A) (s : A) (k n : Nat)
    (fixed : iterate F s (k+1) = iterate F s k) (later : k ≤ n) :
    iterate F s n = iterate F s k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le later
  rw [iterate_add]
  exact iterate_fixed F _ fixed m

theorem ranked_bound_fixed [DecidableEq A] (F : A → A) (s : A)
    (rank : A → Nat) (bound : Nat)
    (bounded : ∀ x, rank x ≤ bound)
    (progress : ∀ x, F x ≠ x → rank x < rank (F x)) :
    F (iterate F s bound) = iterate F s bound := by
  obtain ⟨k,hk,hf⟩ := ranked_stabilizes F s rank bound bounded progress
  rw [stable_after F s k bound hf hk]
  exact hf

abbrev BVec (n : Nat) := Fin n → Bool

instance bvecDecidableEq : DecidableEq (BVec n) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨funext, congrFun⟩

def Included (x y : BVec n) : Prop := ∀ i, x i = true → y i = true

theorem included_refl (x : BVec n) : Included x x := fun _ h => h

theorem included_trans {x y z : BVec n} (h : Included x y) (k : Included y z) :
    Included x z := fun i hi => k i (h i hi)

theorem included_antisymm {x y : BVec n} (h : Included x y) (k : Included y x) : x = y := by
  funext i
  have hi := h i; have ki := k i
  cases hx : x i <;> cases hy : y i <;> simp_all

def weight : (n : Nat) → BVec n → Nat
  | 0, _ => 0
  | n+1, x => (if x 0 then 1 else 0) + weight n (fun i => x i.succ)

theorem weight_bound (x : BVec n) : weight n x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      have h := ih (fun i => x i.succ)
      simp only [weight]
      split <;> omega

theorem weight_mono {x y : BVec n} (h : Included x y) : weight n x ≤ weight n y := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      have ht := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
        (fun i hi => h i.succ hi)
      have hz := h 0
      simp only [weight]
      cases hx : x 0 <;> cases hy : y 0 <;> simp_all <;> omega

theorem weight_eq_of_included {x y : BVec n} (h : Included x y)
    (hw : weight n x = weight n y) : x = y := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
      have ht : Included (fun i => x i.succ) (fun i => y i.succ) := fun i hi => h i.succ hi
      have hm := weight_mono ht
      have hz := h 0
      have he0 : x 0 = y 0 := by
        simp only [weight] at hw
        cases hx : x 0 <;> cases hy : y 0 <;> simp_all <;> omega
      have heTail : weight n (fun i => x i.succ) = weight n (fun i => y i.succ) := by
        simp only [weight,he0] at hw; omega
      have eqTail := ih ht heTail
      funext i
      refine Fin.cases he0 (fun j => ?_) i
      exact congrFun eqTail j

theorem included_strict_weight {x y : BVec n} (h : Included x y) (ne : y ≠ x) :
    weight n x < weight n y := by
  have hm := weight_mono h
  have hn : weight n x ≠ weight n y := fun eq => ne (weight_eq_of_included h eq).symm
  omega

/-- Any inflationary transformer of n Boolean cells stabilizes by n rounds. -/
theorem boolean_bound_fixed (F : BVec n → BVec n)
    (infl : ∀ x, Included x (F x)) (s : BVec n) :
    F (iterate F s n) = iterate F s n := by
  exact ranked_bound_fixed F s (weight n) n weight_bound
    (fun x hx => included_strict_weight (infl x) hx)

end Round2
