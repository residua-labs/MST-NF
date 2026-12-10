import MSTNF.Layers.Hyper.WeightedConvergence
/-!
Parallel precedence in max-plus. A selected task graph contributes one unary
weighted rule per predecessor arc. Each task contributes its own duration as
a base value. This encodes the precedence recurrence for parallel work while
leaving the AND semantics of the original hypergraph unchanged.
-/

namespace Round2.Weighted.Span

open Round2.Hypergraph

structure Arc (n : Nat) where
  predecessor : Fin n
  task : Fin n

def rules (duration : Fin n → Nat) (arcs : List (Arc n)) :
    List (Edge n × Option Nat) :=
  arcs.map fun a => (⟨a.task, [a.predecessor]⟩, some (duration a.task))

def base (duration : Fin n → Nat) (v : Fin n) : Option Nat :=
  some (duration v)

/-- Maximum of the available values at the predecessors of a task. -/
def predecessorMax (arcs : List (Arc n)) (value : Fin n → Option Nat)
    (v : Fin n) : Option Nat :=
  arcs.foldr (fun a best =>
    if a.task = v then maxPlus.add (value a.predecessor) best else best) maxPlus.zero

/-- Maximum predecessor completion time, with zero for a task with no predecessors. -/
def maxPredecessorTime (arcs : List (Arc n)) (time : Fin n → Nat) (v : Fin n) : Nat :=
  arcs.foldr (fun a best => if a.task = v then max (time a.predecessor) best else best) 0

def step (duration : Fin n → Nat) (arcs : List (Arc n)) (time : Fin n → Nat)
    (v : Fin n) : Nat :=
  duration v + maxPredecessorTime arcs time v

private theorem predecessorMax_some (arcs : List (Arc n)) (time : Fin n → Nat)
    (v : Fin n) :
    (predecessorMax arcs (fun u => some (time u)) v).getD 0 =
      maxPredecessorTime arcs time v := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    change (if a.task = v then maxPlus.add (some (time a.predecessor))
        (predecessorMax rest (fun u => some (time u)) v)
      else predecessorMax rest (fun u => some (time u)) v).getD 0 =
        if a.task = v then max (time a.predecessor) (maxPredecessorTime rest time v)
        else maxPredecessorTime rest time v
    by_cases head : a.task = v
    · simp only [head, if_true]
      rw [← ih]
      cases predecessorMax rest (fun u => some (time u)) v <;>
        simp [maxPlus, mpAdd]
    · simpa only [head, if_false] using ih

private theorem contribution_eq (duration : Fin n → Nat) (arcs : List (Arc n))
    (value : Fin n → Option Nat) (v : Fin n) :
    contribution maxPlus (rules duration arcs) value v =
      maxPlus.mul (some (duration v)) (predecessorMax arcs value v) := by
  induction arcs with
  | nil => rfl
  | cons a rest ih =>
    change maxPlus.add
      (if a.task = v then maxPlus.mul (some (duration a.task))
        (maxPlus.mul (value a.predecessor) maxPlus.one) else maxPlus.zero)
      (contribution maxPlus (rules duration rest) value v) =
        maxPlus.mul (some (duration v))
          (if a.task = v then maxPlus.add (value a.predecessor) (predecessorMax rest value v)
            else predecessorMax rest value v)
    by_cases head : a.task = v
    · simp only [head, if_true, maxPlus.mul_one, ih]
      exact (maxPlus.distrib _ _ _).symm
    · simpa only [head, if_false, maxPlus.add_comm maxPlus.zero, maxPlus.add_zero] using ih

/-- One weighted round is the duration plus the maximum reached predecessor
time, with a zero predecessor time when none has been reached. -/
theorem wStep_eq (duration : Fin n → Nat) (arcs : List (Arc n))
    (value : Fin n → Option Nat) (v : Fin n) :
    wStep maxPlus (rules duration arcs) (base duration) value v =
      some (duration v + (predecessorMax arcs value v).getD 0) := by
  change maxPlus.add (some (duration v))
      (contribution maxPlus (rules duration arcs) value v) = _
  rw [contribution_eq]
  cases maximum : predecessorMax arcs value v with
  | none => rfl
  | some t =>
    change some (max (duration v) (duration v + t)) = some (duration v + t)
    rw [Nat.max_eq_right (Nat.le_add_right _ _)]

theorem wStep_eq_step (duration : Fin n → Nat) (arcs : List (Arc n))
    (time : Fin n → Nat) (v : Fin n) :
    wStep maxPlus (rules duration arcs) (base duration) (fun u => some (time u)) v =
      some (step duration arcs time v) := by
  rw [wStep_eq, step, predecessorMax_some]

theorem ranked_fixed (duration rank : Fin n → Nat) (arcs : List (Arc n)) (rounds : Nat)
    (earlier : ∀ a ∈ arcs, rank a.predecessor < rank a.task)
    (bounded : ∀ v, rank v < rounds) :
    wStep maxPlus (rules duration arcs) (base duration)
      (wNaive maxPlus (rules duration arcs) (base duration) rounds) =
        wNaive maxPlus (rules duration arcs) (base duration) rounds := by
  refine weighted_dag_fixed maxPlus (rules duration arcs) (base duration) rank rounds ?_ bounded
  intro ew admitted p hp
  unfold rules at admitted
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp admitted
  have same : p = a.predecessor := List.mem_singleton.mp hp
  subst p
  exact earlier a member

/-- The common weighted iteration supplies the least solution of the parallel
precedence recurrence. Every task is finite at a stabilized result. -/
theorem ranked_least (duration rank : Fin n → Nat) (arcs : List (Arc n)) (rounds : Nat)
    (earlier : ∀ a ∈ arcs, rank a.predecessor < rank a.task)
    (bounded : ∀ v, rank v < rounds) :
    let answer := wNaive maxPlus (rules duration arcs) (base duration) rounds
    let times := fun v => (answer v).getD 0
    (∀ v, answer v = some (times v) ∧ times v = step duration arcs times v) ∧
      ∀ other : Fin n → Nat, (∀ v, step duration arcs other v ≤ other v) →
        ∀ v, times v ≤ other v := by
  let answer := wNaive maxPlus (rules duration arcs) (base duration) rounds
  let times := fun v => (answer v).getD 0
  have fixed := ranked_fixed duration rank arcs rounds earlier bounded
  have finite (v : Fin n) : answer v = some (times v) := by
    have each := (congrFun fixed v).symm.trans (wStep_eq duration arcs answer v)
    change answer v = _ at each
    change answer v = some ((answer v).getD 0)
    rw [each] <;> rfl
  have values : answer = fun v => some (times v) := funext finite
  refine ⟨fun v => ⟨finite v, ?_⟩, ?_⟩
  · apply Option.some.inj
    calc
      some (times v) = answer v := (finite v).symm
      _ = wStep maxPlus (rules duration arcs) (base duration) answer v :=
        (congrFun fixed v).symm
      _ = wStep maxPlus (rules duration arcs) (base duration) (fun u => some (times u)) v :=
        congrArg (fun state => wStep maxPlus (rules duration arcs) (base duration) state v) values
      _ = some (step duration arcs times v) := wStep_eq_step duration arcs times v
  · intro other prefixed v
    have bound : VLe maxPlus (wStep maxPlus (rules duration arcs) (base duration)
        (fun u => some (other u))) (fun u => some (other u)) := by
      intro u
      rw [wStep_eq_step]
      exact prefixed u
    have least := (weighted_least_fixed_point maxPlus (rules duration arcs)
      (base duration) rounds fixed).2 _ bound v
    change maxPlus.le (answer v) (some (other v)) at least
    rw [finite v] at least
    exact least

private def parallelDuration (v : Fin 3) : Nat :=
  if v = 0 then 2 else if v = 1 then 3 else 1

theorem parallel_predecessors_span :
    let answer := wNaive maxPlus
      (rules parallelDuration [⟨0, 2⟩, ⟨1, 2⟩]) (base parallelDuration) 3
    max ((answer 0).getD 0) (max ((answer 1).getD 0) ((answer 2).getD 0)) = 4 := by
  decide

end Round2.Weighted.Span
