import Lean
namespace MSTNF.Boolean.SCCBound

/-- Lean 4.14's array lookup lemma is already constructive. -/
theorem get_ofFn {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n)
    (h : i.val < (Array.ofFn f).size) : (Array.ofFn f)[i.val] = f i := by
  simp

/-- Check a finite universal with the array iterator. -/
def allFin (n : Nat) (p : Fin n → Bool) : Bool :=
  (Array.ofFn (id : Fin n → Fin n)).all p

theorem allFin_eq_true {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i, p i = true := by
  constructor
  · intro h i
    simpa using (Array.all_eq_true.mp h) ⟨i.val, by simpa using i.isLt⟩
  · intro h
    apply Array.all_eq_true.mpr
    intro i
    simpa using h ⟨i.val, by simpa using i.isLt⟩

end MSTNF.Boolean.SCCBound
