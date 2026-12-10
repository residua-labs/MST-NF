import MSTNF.Layers.Boolean.NamedCone
namespace MSTNF.Boolean.NamedSCC

open MSTNF.Boolean.NamedCone MSTNF.Boolean.Materialize

/-- A memoized row of the exact Boolean reachability relation for each vertex. -/
def rows (arcs : List (Arc n)) : Array (Bits n) :=
  Array.ofFn fun i : Fin n => cone arcs [i]

/-- Accept labels precisely when they identify mutual reachability classes. -/
def checkCandidate (arcs : List (Arc n)) (label : Fin n → Nat) : Bool :=
  let table := rows arcs
  decide (∀ i j : Fin n,
    label i = label j ↔
      (table[i.val]'(by simp [table, rows])).read j = true ∧
      (table[j.val]'(by simp [table, rows])).read i = true)

/-- Accepted labels are exactly the strongly connected components. -/
theorem checkCandidate_exact (arcs : List (Arc n)) (label : Fin n → Nat)
    (accepted : checkCandidate arcs label = true) (i j : Fin n) :
    label i = label j ↔ Reach arcs [i] j ∧ Reach arcs [j] i := by
  simp only [checkCandidate, decide_eq_true_eq] at accepted
  have pair := accepted i j
  simpa [rows, cone_exact] using pair

end MSTNF.Boolean.NamedSCC
