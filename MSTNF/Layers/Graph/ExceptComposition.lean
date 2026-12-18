import Init.Control.Lawful

namespace MSTNF.Graph.ExceptComposition

/-- Ordered representative-or-residue composition, using stock Except. -/
def seq (f : A → Except R B) (g : B → Except R C) : A → Except R C :=
  fun x => (f x).bind g

theorem seq_assoc (f : A → Except R B) (g : B → Except R C)
    (h : C → Except R D) : seq (seq f g) h = seq f (seq g h) := by
  funext x
  simp only [seq]
  cases f x <;> rfl

theorem seq_identity (f : A → Except R B) :
    seq Except.ok f = f ∧ seq f Except.ok = f := by
  constructor
  · rfl
  · funext x
    simp only [seq]
    cases f x <;> rfl

theorem first_residue_retained (f : A → Except R B) (g : B → Except R C)
    (x : A) (r : R) (h : f x = .error r) : seq f g x = .error r := by
  simp [seq,h,Except.bind]

def onLeft (f : A → Except R A) (s : A × B) : Except R (A × B) :=
  (f s.1).map (fun x => (x,s.2))
def onRight (g : B → Except R B) (s : A × B) : Except R (A × B) :=
  (g s.2).map (fun y => (s.1,y))

/-- Disjoint successful effects commute. With two failures, the diagnostic
must also agree; disjoint writes alone do not erase ordered error priority. -/
theorem independent_commute (f : A → Except R A) (g : B → Except R B)
    (sameError : ∀ x y r s, f x = .error r → g y = .error s → r = s) :
    seq (onLeft f) (onRight g) = seq (onRight g) (onLeft f) := by
  funext p
  rcases p with ⟨x,y⟩
  cases hf : f x with
  | error r =>
      cases hg : g y with
      | error s => simp [seq,onLeft,onRight,hf,hg,Except.map,Except.bind,sameError x y r s hf hg]
      | ok y' => simp [seq,onLeft,onRight,hf,hg,Except.map,Except.bind]
  | ok x' =>
      cases hg : g y <;> simp [seq,onLeft,onRight,hf,hg,Except.map,Except.bind]

theorem lifted_commute (f g : A → A) (commute : ∀ x, g (f x) = f (g x)) :
    seq (fun x => (Except.ok (f x) : Except R A)) (fun x => .ok (g x)) =
      seq (fun x => (Except.ok (g x) : Except R A)) (fun x => .ok (f x)) := by
  funext x; exact congrArg Except.ok (commute x)

#print axioms seq_assoc
#print axioms seq_identity
#print axioms first_residue_retained
#print axioms independent_commute
#print axioms lifted_commute

end MSTNF.Graph.ExceptComposition
