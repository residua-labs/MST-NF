import MSTNF.Layers.Boolean.BooleanTable
namespace MSTNF.Boolean.NamedCone

open Round2 Round2.Hypergraph MSTNF.Boolean.Materialize

/-- A dependency from `source` to `target` in a finite name table. -/
structure Arc (n : Nat) where
  source : Fin n
  target : Fin n
  deriving DecidableEq, Repr

inductive Reach (arcs : List (Arc n)) (roots : List (Fin n)) : Fin n → Prop where
  | root (v : Fin n) : v ∈ roots → Reach arcs roots v
  | next (a : Arc n) : a ∈ arcs → Reach arcs roots a.source → Reach arcs roots a.target

def rules (arcs : List (Arc n)) : Graph n :=
  arcs.map fun a => ⟨a.target, [a.source]⟩

def seeds (roots : List (Fin n)) : BVec n :=
  fun v => decide (v ∈ roots)

def cone (arcs : List (Arc n)) (roots : List (Fin n)) : Bits n :=
  (solve (rules arcs) (seeds roots)).bits

/-- The materialized bit is true exactly for a root or a transitive dependency. -/
theorem cone_exact (arcs : List (Arc n)) (roots : List (Fin n)) (v : Fin n) :
    (cone arcs roots).read v = true ↔ Reach arcs roots v := by
  simp only [cone, solve_exact, membership_iff_derives]
  constructor
  · intro h
    induction h with
    | base v hv => exact Reach.root v (by simpa [seeds] using hv)
    | edge e hm _ ih =>
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact Reach.next a ha (ih a.source (by simp))
  · intro h
    induction h with
    | root v hv =>
      exact Derives.base v (by simpa [seeds] using hv)
    | next a ha _ ih =>
      apply Derives.edge (E := rules arcs) ⟨a.target, [a.source]⟩
        (List.mem_map.mpr ⟨a, ha, rfl⟩)
      simpa using ih

/-- Restrict a proposed cone to its internal arcs before checking its members. -/
def internalArcs (arcs : List (Arc n)) (candidate : List (Fin n)) : List (Arc n) :=
  arcs.filter fun a => decide (a.source ∈ candidate ∧ a.target ∈ candidate)

/-- A proposed cone is accepted only when it contains the roots, is closed
under every original arc, and each of its members is reached by the proved
Boolean materializer on the smaller internal graph. -/
def checkCandidate (arcs : List (Arc n)) (roots candidate : List (Fin n)) : Bool :=
  let internal := internalArcs arcs candidate
  let reached := cone internal roots
  decide (∀ r ∈ roots, r ∈ candidate) &&
    decide (∀ a ∈ arcs, a.source ∈ candidate → a.target ∈ candidate) &&
    candidate.all (fun v => reached.read v)

theorem checkCandidate_exact (arcs : List (Arc n)) (roots candidate : List (Fin n))
    (accepted : checkCandidate arcs roots candidate = true) (v : Fin n) :
    v ∈ candidate ↔ Reach arcs roots v := by
  simp only [checkCandidate, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at accepted
  obtain ⟨⟨rootsInside, closed⟩, reached⟩ := accepted
  constructor
  · intro hv
    have sub := (cone_exact (internalArcs arcs candidate) roots v).mp (reached v hv)
    induction sub with
    | root x hx => exact Reach.root x hx
    | next a ha _ ih =>
      have hmem := List.mem_filter.mp ha
      have hinside : a.source ∈ candidate ∧ a.target ∈ candidate :=
        of_decide_eq_true hmem.2
      exact Reach.next a hmem.1 (ih hinside.1)
  · intro hv
    induction hv with
    | root x hx => exact rootsInside x hx
    | next a ha _ ih => exact closed a ha ih

end MSTNF.Boolean.NamedCone
