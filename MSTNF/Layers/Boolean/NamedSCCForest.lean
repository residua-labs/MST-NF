import MSTNF.Layers.Boolean.NamedCone
namespace MSTNF.Boolean.NamedSCCForest

open MSTNF.Boolean.NamedCone

/-- Indexed internal arcs give the checker constant-time access to each forest
witness. The two depths are finite descent measures, not producer authority. -/
structure Certificate (n m : Nat) where
  root : Fin n → Fin n
  forward : Fin n → Option (Fin m)
  forwardDepth : Fin n → Nat
  reverse : Fin n → Option (Fin m)
  reverseDepth : Fin n → Nat

def Forward (arcs : Array (Arc n)) (label : Fin n → Nat)
    (c : Certificate n arcs.size) (v : Fin n) : Prop :=
  match c.forward v with
    | none => c.root v = v
    | some e =>
        (arcs[e.val]).target = v ∧
        label (arcs[e.val]).source = label v ∧
        c.forwardDepth (arcs[e.val]).source < c.forwardDepth v

def Reverse (arcs : Array (Arc n)) (label : Fin n → Nat)
    (c : Certificate n arcs.size) (v : Fin n) : Prop :=
  match c.reverse v with
    | none => c.root v = v
    | some e =>
        (arcs[e.val]).source = v ∧
        label (arcs[e.val]).target = label v ∧
        c.reverseDepth (arcs[e.val]).target < c.reverseDepth v

def Valid (arcs : Array (Arc n)) (label : Fin n → Nat) (rank : Nat → Nat)
    (c : Certificate n arcs.size) : Prop :=
  (∀ v, label v = (c.root v).val) ∧
  (∀ v, Forward arcs label c v) ∧
  (∀ v, Reverse arcs label c v) ∧
  (∀ e : Fin arcs.size,
    label (arcs[e.val]).source = label (arcs[e.val]).target ∨
      rank (label (arcs[e.val]).target) < rank (label (arcs[e.val]).source))

private def checkForward (arcs : Array (Arc n)) (label : Fin n → Nat)
    (c : Certificate n arcs.size) : Bool :=
  (Array.ofFn (fun v : Fin n => v)).all fun v =>
    match c.forward v with
    | none => decide (c.root v = v)
    | some e => decide ((arcs[e.val]).target = v ∧
        label (arcs[e.val]).source = label v ∧
        c.forwardDepth (arcs[e.val]).source < c.forwardDepth v)

private def checkReverse (arcs : Array (Arc n)) (label : Fin n → Nat)
    (c : Certificate n arcs.size) : Bool :=
  (Array.ofFn (fun v : Fin n => v)).all fun v =>
    match c.reverse v with
    | none => decide (c.root v = v)
    | some e => decide ((arcs[e.val]).source = v ∧
        label (arcs[e.val]).target = label v ∧
        c.reverseDepth (arcs[e.val]).target < c.reverseDepth v)

private theorem checkForward_sound {arcs : Array (Arc n)} {label : Fin n → Nat}
    {c : Certificate n arcs.size} (ok : checkForward arcs label c = true) :
    ∀ v, Forward arcs label c v := by
  intro v
  have atVertex := (Array.all_eq_true.mp (by simpa only [checkForward] using ok))
    ⟨v.val, by simp⟩
  have atVertex' : (match c.forward v with
    | none => decide (c.root v = v)
    | some e => decide ((arcs[e.val]).target = v ∧
        label (arcs[e.val]).source = label v ∧
        c.forwardDepth (arcs[e.val]).source < c.forwardDepth v)) = true := by
    simpa using atVertex
  cases hp : c.forward v with
  | none =>
      simpa only [Forward, hp] using
        (of_decide_eq_true (by simpa [hp] using atVertex') : c.root v = v)
  | some e =>
      simpa only [Forward, hp] using
        (of_decide_eq_true (by simpa [hp] using atVertex') :
          (arcs[e.val]).target = v ∧
          label (arcs[e.val]).source = label v ∧
          c.forwardDepth (arcs[e.val]).source < c.forwardDepth v)

private theorem checkReverse_sound {arcs : Array (Arc n)} {label : Fin n → Nat}
    {c : Certificate n arcs.size} (ok : checkReverse arcs label c = true) :
    ∀ v, Reverse arcs label c v := by
  intro v
  have atVertex := (Array.all_eq_true.mp (by simpa only [checkReverse] using ok))
    ⟨v.val, by simp⟩
  have atVertex' : (match c.reverse v with
    | none => decide (c.root v = v)
    | some e => decide ((arcs[e.val]).source = v ∧
        label (arcs[e.val]).target = label v ∧
        c.reverseDepth (arcs[e.val]).target < c.reverseDepth v)) = true := by
    simpa using atVertex
  cases hp : c.reverse v with
  | none =>
      simpa only [Reverse, hp] using
        (of_decide_eq_true (by simpa [hp] using atVertex') : c.root v = v)
  | some e =>
      simpa only [Reverse, hp] using
        (of_decide_eq_true (by simpa [hp] using atVertex') :
          (arcs[e.val]).source = v ∧
          label (arcs[e.val]).target = label v ∧
          c.reverseDepth (arcs[e.val]).target < c.reverseDepth v)

/-- This is the complete finite check. The caller supplies the array made from
the admitted incidence graph, independently of the proposed forest. -/
def check (arcs : Array (Arc n)) (label : Fin n → Nat) (rank : Nat → Nat)
    (c : Certificate n arcs.size) : Bool :=
  SCCBound.allFin n (fun v => decide (label v = (c.root v).val)) &&
    checkForward arcs label c && checkReverse arcs label c &&
    SCCBound.allFin arcs.size (fun e =>
      decide (label (arcs[e.val]).source = label (arcs[e.val]).target ∨
        rank (label (arcs[e.val]).target) < rank (label (arcs[e.val]).source)))

theorem check_sound {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (accepted : check arcs label rank c = true) : Valid arcs label rank c :=
  by
    simp only [check, Bool.and_eq_true, SCCBound.allFin_eq_true, decide_eq_true_eq] at accepted
    rcases accepted with ⟨⟨⟨roots, out⟩, inn⟩, order⟩
    exact ⟨roots, checkForward_sound out, checkReverse_sound inn, order⟩

private theorem roots_equal {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (valid : Valid arcs label rank c) {u v : Fin n}
    (same : label u = label v) : c.root u = c.root v :=
  Fin.ext ((valid.1 u).symm.trans (same.trans (valid.1 v)))

private theorem reach_trans {arcs : List (Arc n)} {u v w : Fin n}
    (first : Reach arcs [u] v) (second : Reach arcs [v] w) :
    Reach arcs [u] w := by
  induction second with
  | root x hx =>
      have : x = v := by simpa using hx
      subst x
      exact first
  | next a ha _ ih => exact Reach.next a ha ih

private theorem forward_path {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (valid : Valid arcs label rank c) (v : Fin n) :
    Reach arcs.toList [c.root v] v := by
  have hv := valid.2.1 v
  cases hp : c.forward v with
  | none =>
      have same : c.root v = v := by simpa only [Forward, hp] using hv
      rw [same]
      exact Reach.root v (by simp)
  | some e =>
      let a := arcs[e.val]
      have h : a.target = v ∧ label a.source = label v ∧
          c.forwardDepth a.source < c.forwardDepth v := by
        simpa only [Forward, hp] using hv
      have previous := forward_path valid a.source
      have sameRoot : c.root a.source = c.root v := roots_equal valid h.2.1
      have previous' : Reach arcs.toList [c.root v] a.source := by
        simpa only [sameRoot] using previous
      have next := Reach.next a (Array.getElem_mem_toList arcs e.isLt) previous'
      simpa only [h.1] using next
termination_by c.forwardDepth v
decreasing_by simpa only [a] using h.2.2

private theorem reverse_path {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (valid : Valid arcs label rank c) (v : Fin n) :
    Reach arcs.toList [v] (c.root v) := by
  have hv := valid.2.2.1 v
  cases hp : c.reverse v with
  | none =>
      have same : c.root v = v := by simpa only [Reverse, hp] using hv
      rw [same]
      exact Reach.root v (by simp)
  | some e =>
      let a := arcs[e.val]
      have h : a.source = v ∧ label a.target = label v ∧
          c.reverseDepth a.target < c.reverseDepth v := by
        simpa only [Reverse, hp] using hv
      have start : Reach arcs.toList [v] a.source := by
        rw [h.1]
        exact Reach.root v (by simp)
      have step := Reach.next a (Array.getElem_mem_toList arcs e.isLt) start
      have tail := reverse_path valid a.target
      have sameRoot : c.root a.target = c.root v := roots_equal valid h.2.1
      have tail' : Reach arcs.toList [a.target] (c.root v) := by
        simpa only [sameRoot] using tail
      exact reach_trans step tail'
termination_by c.reverseDepth v
decreasing_by simpa only [a] using h.2.2

private theorem edge_order {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (valid : Valid arcs label rank c) {a : Arc n} (member : a ∈ arcs.toList) :
    label a.source = label a.target ∨
      rank (label a.target) < rank (label a.source) := by
  obtain ⟨i, bound, found⟩ := Array.getElem_of_mem (Array.mem_toList.mp member)
  let e : Fin arcs.size := ⟨i, bound⟩
  simpa only [found] using valid.2.2.2 e

private theorem reach_rank {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (valid : Valid arcs label rank c) {u v : Fin n}
    (reached : Reach arcs.toList [u] v) :
    rank (label v) ≤ rank (label u) ∧
      (rank (label v) = rank (label u) → label v = label u) := by
  induction reached with
  | root x hx =>
      have same : x = u := by simpa using hx
      subst x
      exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | next a ha _ ih =>
      have order := edge_order valid ha
      have le : rank (label a.target) ≤ rank (label a.source) := by
        rcases order with same | strict
        · simp only [same, Nat.le_refl]
        · exact Nat.le_of_lt strict
      refine ⟨Nat.le_trans le ih.1, ?_⟩
      intro equal
      have sourceEqual : rank (label a.source) = rank (label u) :=
        Nat.le_antisymm ih.1 (by
          calc
            rank (label u) = rank (label a.target) := equal.symm
            _ ≤ rank (label a.source) := le)
      have stepEqual : rank (label a.target) = rank (label a.source) :=
        Nat.le_antisymm le (Nat.le_of_eq (sourceEqual.trans equal.symm))
      have same : label a.target = label a.source := by
        rcases order with same | strict
        · exact same.symm
        · exact False.elim (Nat.ne_of_lt strict stepEqual)
      exact same.trans (ih.2 sourceEqual)

/-- Accepted roots are exactly the mutual-reachability classes. No closure row
per vertex is computed by this checker. -/
theorem accepted_exact {arcs : Array (Arc n)} {label : Fin n → Nat}
    {rank : Nat → Nat} {c : Certificate n arcs.size}
    (accepted : check arcs label rank c = true) (u v : Fin n) :
    label u = label v ↔
      Reach arcs.toList [u] v ∧ Reach arcs.toList [v] u := by
  have valid := check_sound accepted
  constructor
  · intro same
    have roots : c.root u = c.root v := roots_equal valid same
    have uv : Reach arcs.toList [u] v := by
      have out : Reach arcs.toList [c.root u] v := by
        simpa only [roots] using forward_path valid v
      exact reach_trans (reverse_path valid u) out
    have vu : Reach arcs.toList [v] u := by
      have out : Reach arcs.toList [c.root v] u := by
        simpa only [roots] using forward_path valid u
      exact reach_trans (reverse_path valid v) out
    exact ⟨uv, vu⟩
  · rintro ⟨uv, vu⟩
    have forward := reach_rank valid uv
    have backward := reach_rank valid vu
    exact (forward.2 (Nat.le_antisymm forward.1 backward.1)).symm

/-- Build a proposed pair of spanning forests from the full indexed arc
array. Every forest edge is subsequently checked, so this DFS is untrusted. -/
def propose (arcs : Array (Arc n)) (label : Fin n → Nat) :
    Certificate n arcs.size := Id.run do
  let mut outgoing : Array (Array (Fin arcs.size)) := Array.mkArray n #[]
  let mut incoming : Array (Array (Fin arcs.size)) := Array.mkArray n #[]
  for e in Array.ofFn (fun e : Fin arcs.size => e) do
    let a := arcs[e.val]
    outgoing := outgoing.modify a.source.val (·.push e)
    incoming := incoming.modify a.target.val (·.push e)
  let names := Array.ofFn (fun v : Fin n => v)
  let roots := names.filter (fun v => label v == v.val)
  let root := fun (v : Fin n) => (names[label v]?).getD v
  let mut outParent : Array (Option (Fin arcs.size)) := Array.mkArray n none
  let mut outDepth : Array Nat := Array.mkArray n 0
  let mut seenOut : Array Bool := Array.mkArray n false
  let mut pending := roots.toList
  for r in roots do
    seenOut := seenOut.set! r.val true
  for _ in [:n] do
    match pending with
    | [] => pure ()
    | v :: rest =>
      pending := rest
      for e in outgoing[v.val]! do
        let a := arcs[e.val]
        let w := a.target
        if label w == label v && !seenOut[w.val]! then
          seenOut := seenOut.set! w.val true
          outParent := outParent.set! w.val (some e)
          outDepth := outDepth.set! w.val (outDepth[v.val]! + 1)
          pending := w :: pending
  let mut inParent : Array (Option (Fin arcs.size)) := Array.mkArray n none
  let mut inDepth : Array Nat := Array.mkArray n 0
  let mut seenIn : Array Bool := Array.mkArray n false
  pending := roots.toList
  for r in roots do
    seenIn := seenIn.set! r.val true
  for _ in [:n] do
    match pending with
    | [] => pure ()
    | v :: rest =>
      pending := rest
      for e in incoming[v.val]! do
        let a := arcs[e.val]
        let w := a.source
        if label w == label v && !seenIn[w.val]! then
          seenIn := seenIn.set! w.val true
          inParent := inParent.set! w.val (some e)
          inDepth := inDepth.set! w.val (inDepth[v.val]! + 1)
          pending := w :: pending
  return ⟨root, fun v => outParent[v.val]!, fun v => outDepth[v.val]!,
    fun v => inParent[v.val]!, fun v => inDepth[v.val]!⟩

private def cycle : Array (Arc 2) := #[⟨0, 1⟩, ⟨1, 0⟩]
private def chain : Array (Arc 3) := #[⟨0, 1⟩, ⟨1, 2⟩]

#guard check cycle (fun _ => 0) (fun _ => 0) (propose cycle (fun _ => 0))
#guard check chain (fun v => v.val) (fun r => 2 - r)
  (propose chain (fun v => v.val))
#guard !(check chain (fun _ => 0) (fun _ => 0)
  (propose chain (fun _ => 0)))
#guard !(check chain (fun v => v.val) (fun _ => 0)
  (propose chain (fun v => v.val)))
#guard !(check cycle (fun _ => 0) (fun _ => 0)
  { (propose cycle (fun _ => 0)) with forward := fun _ => none })

end MSTNF.Boolean.NamedSCCForest
