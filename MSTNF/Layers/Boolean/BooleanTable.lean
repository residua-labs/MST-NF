import MSTNF.Layers.Hyper.Hypergraph
import MSTNF.Layers.Compat.FiniteArrayLaws
namespace MSTNF.Boolean.Materialize

open Round2 Round2.Hypergraph
variable {n : Nat}

structure Bits (n : Nat) where
  cells : Array Bool
  sized : cells.size = n

private theorem Bits.eq_of_cells {a b : Bits n} (h : a.cells = b.cells) : a = b := by
  cases a
  cases b
  cases h
  rfl

def Bits.read (t : Bits n) (v : Fin n) : Bool :=
  t.cells[v.val]'(t.sized.symm ▸ v.isLt)

def Bits.members (table : Bits n) : List Nat :=
  (List.range n).filter (fun i => table.cells[i]?.getD false)

theorem Bits.mem_members (table : Bits n) (p : Fin n) :
    p.val ∈ table.members ↔ table.read p = true := by
  have h : p.val < table.cells.size := table.sized.symm ▸ p.isLt
  simp [Bits.members, Bits.read, p.isLt, Array.getElem?_eq_getElem h]

def store (f : BVec n) : Bits n := ⟨Array.ofFn f, by simp only [Array.size_ofFn]⟩

@[simp] theorem read_store (f : BVec n) : (store f).read = f := by
  funext v
  exact SCCBound.get_ofFn f v _

private theorem iterate_next (f : α → α) (s : α) (k : Nat) :
    iterate f s (k+1) = iterate f (f s) k := by
  rw [Nat.add_comm, iterate_add]
  rfl

structure Run (n : Nat) where
  bits : Bits n
  rounds : Nat

/-- Each round reads an immutable table. An unchanged table is a fixed point. -/
def run (rules : Graph n) (base : BVec n) (s : Bits n) : Nat → Run n
  | 0 => ⟨s, 0⟩
  | k+1 =>
    let next := store (step rules base s.read)
    if next.cells = s.cells then ⟨next, 1⟩ else
      let rest := run rules base next k
      ⟨rest.bits, rest.rounds + 1⟩

theorem run_exact (rules : Graph n) (base : BVec n) (s : Bits n) (k : Nat) :
    (run rules base s k).bits.read = iterate (step rules base) s.read k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [iterate_next]
    simp only [run]
    split
    next equal =>
      have fixed : step rules base s.read = s.read := by
        rw [← read_store (step rules base s.read)]
        rw [Bits.eq_of_cells equal]
      simp [read_store, fixed, iterate_fixed _ _ fixed]
    next => simpa using ih (store (step rules base s.read))

def solve (rules : Graph n) (base : BVec n) : Run n := run rules base (store empty) n

@[simp] theorem solve_exact (rules : Graph n) (base : BVec n) :
    (solve rules base).bits.read = closure rules base := by
  simpa [solve, closure, naive] using run_exact rules base (store empty) n

end MSTNF.Boolean.Materialize
