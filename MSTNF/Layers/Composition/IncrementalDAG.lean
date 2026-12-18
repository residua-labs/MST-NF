/-!
Pure incremental stabilization over a finite, height-indexed graph.

Q represents the consumer's complete content identity; supplying that complete
boundary is an adapter obligation. Key comparison has no user equality predicate.
Bodies consume complete input identities and return arbitrary complete values.
Memo entries carry local evaluation evidence; untrusted serialized caches need
their own admission proof. There is no hash-injectivity axiom; local cache
validity is explicit proof data.
-/
namespace Residua.Incr

abbrev Q := String
abbrev Vec (α : Type) (n : Nat) := Fin n → α

inductive Outcome (α : Type) where
  | value (result : α)
  | exhausted
  | missing
  deriving DecidableEq, Repr

def Outcome.map {α β : Type} (q : α → β) : Outcome α → Outcome β
  | .value result => .value (q result)
  | .exhausted => .exhausted
  | .missing => .missing

/-- One recompute performs at most `fuel` transitions of this pure machine. -/
structure Machine (α : Type) where
  State : Type
  initial : List (Outcome Q) → State
  step : State → Sum α State

def Machine.steps (machine : Machine α) : Nat → machine.State → Outcome α
  | 0, _ => .exhausted
  | fuel + 1, state =>
      match machine.step state with
      | .inl value => .value value
      | .inr next => machine.steps fuel next

structure Node (α : Type) (height : Nat) where
  bodyQ : Q
  fuel : Nat
  machine : Machine α
  deps : List (Fin height)

def Node.run (node : Node α n) (args : List (Outcome Q)) : Outcome α :=
  node.machine.steps node.fuel (node.machine.initial args)

structure MemoKey where
  bodyQ : Q
  fuel : Nat
  inputQs : List (Outcome Q)
  deriving DecidableEq, Repr

def Node.key (node : Node α n) (args : List (Outcome Q)) : MemoKey :=
  ⟨node.bodyQ, node.fuel, args⟩

/-- The key includes fuel, since exhaustion is observable. -/
structure Entry (node : Node α n) where
  args : List (Outcome Q)
  value : Outcome α
  valid : value = node.run args

def Entry.key {node : Node α n} (entry : Entry node) : MemoKey := node.key entry.args

inductive Graph (α : Type) : Nat → Type 1 where
  | empty : Graph α 0
  | push (priorGraph : Graph α n) (node : Node α n) : Graph α (n + 1)

def Cache : {n : Nat} → Graph α n → Type
  | _, .empty => Unit
  | _, .push priorGraph node => Cache priorGraph × Option (Entry node)

def cold : (graph : Graph α n) → Cache graph
  | .empty => ()
  | .push priorGraph _ => (cold priorGraph, none)

def entryValue {node : Node α n} : Option (Entry node) → Outcome α
  | none => .missing
  | some entry => entry.value

def values : (graph : Graph α n) → Cache graph → Vec (Outcome α) n
  | .empty, _ => Fin.elim0
  | .push priorGraph _, cache => Fin.cases (entryValue cache.2) (values priorGraph cache.1)

def arguments (q : α → Q) (node : Node α n) (input : Q)
    (prior : Vec (Outcome α) n) : List (Outcome Q) :=
  .value input :: node.deps.map (fun dep => (prior dep).map q)

def full (q : α → Q) : (graph : Graph α n) → Vec Q n → Vec (Outcome α) n
  | .empty, _ => Fin.elim0
  | .push priorGraph node, inputs =>
      let prior := full q priorGraph (fun dep => inputs dep.succ)
      Fin.cases (node.run (arguments q node (inputs 0) prior)) prior

def required (node : Node α n) (observers : Vec Bool (n + 1)) : Vec Bool n :=
  fun dep => observers dep.succ || (observers 0 && node.deps.contains dep)

def necessity : (graph : Graph α n) → Vec Bool n → Vec Bool n
  | .empty, _ => Fin.elim0
  | .push priorGraph node, observers =>
      Fin.cases (observers 0) (necessity priorGraph (required node observers))

def hit (node : Node α n) (entry : Option (Entry node))
    (args : List (Outcome Q)) : Bool :=
  match entry with
  | none => false
  | some old => decide (old.key = node.key args)

def refresh (node : Node α n) (entry : Option (Entry node))
    (args : List (Outcome Q)) (needed : Bool) : Option (Entry node) :=
  if needed then
    if hit node entry args then entry
    else some ⟨args, node.run args, rfl⟩
  else entry

structure Result (graph : Graph α n) where
  cache : Cache graph
  recomputed : Vec Bool n

def stabilize (q : α → Q) : (graph : Graph α n) → Cache graph →
    Vec Q n → Vec Bool n → Result graph
  | .empty, _, _, _ => ⟨(), Fin.elim0⟩
  | .push priorGraph node, cache, inputs, observers =>
      let prior := stabilize q priorGraph cache.1 (fun dep => inputs dep.succ)
        (required node observers)
      let args := arguments q node (inputs 0) (values priorGraph prior.cache)
      ⟨(prior.cache, refresh node cache.2 args (observers 0)),
        Fin.cases (observers 0 && !hit node cache.2 args) prior.recomputed⟩

/-- Seeds include cold entries and stale dependency snapshots, not only the
latest raw input delta. This retains invalidation across unobserved epochs. -/
def changedCone (q : α → Q) : (graph : Graph α n) → Cache graph → Vec Q n → Vec Bool n
  | .empty, _, _ => Fin.elim0
  | .push priorGraph node, cache, inputs =>
      let prior := changedCone q priorGraph cache.1 (fun dep => inputs dep.succ)
      let seed :=  !hit node cache.2 (arguments q node (inputs 0) (values priorGraph cache.1))
      Fin.cases (seed || node.deps.any prior) prior

theorem key_args {node : Node α n} {old : Entry node} {args}
    (h : old.key = node.key args) : old.args = args :=
  congrArg MemoKey.inputQs h

theorem refresh_correct (node : Node α n) (entry : Option (Entry node)) (args)
    (needed : Bool) (hn : needed = true) :
    entryValue (refresh node entry args needed) = node.run args := by
  subst needed
  cases entry with
  | none => rfl
  | some old =>
      by_cases h : old.key = node.key args
      · have sameOutcome := congrArg (node.run) (key_args h)
        simpa [refresh, hit, h, entryValue] using old.valid.trans sameOutcome
      · simp [refresh, hit, h, entryValue]

theorem refresh_hit (node : Node α n) (entry : Option (Entry node)) (args)
    (needed : Bool) (h : hit node entry args = true) :
    refresh node entry args needed = entry := by
  cases needed <;> simp [refresh, h]

theorem required_observer (node : Node α n) (observers) (dep : Fin n)
    (h : observers dep.succ = true) : required node observers dep = true := by
  simp [required, h]

theorem necessity_observer (graph : Graph α n) (observers) (i : Fin n)
    (h : observers i = true) : necessity graph observers i = true := by
  induction graph with
  | empty => exact Fin.elim0 i
  | push priorGraph node ih =>
      revert h
      refine Fin.cases (fun h => h) (fun dep h => ?_) i
      exact ih _ dep (required_observer node observers dep h)

theorem arguments_congr (q : α → Q) (node : Node α n) (input) (a b : Vec (Outcome α) n)
    (h : ∀ dep, dep ∈ node.deps → a dep = b dep) :
    arguments q node input a = arguments q node input b := by
  exact congrArg (List.cons (.value input)) (List.map_congr_left
    (fun dep hd => congrArg (Outcome.map q) (h dep hd)))

/-- Complete results agree with full recomputation throughout the necessary cone. -/
theorem parity (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) (i : Fin n)
    (hn : necessity graph observers i = true) :
    values graph (stabilize q graph cache inputs observers).cache i = full q graph inputs i := by
  induction graph with
  | empty => exact Fin.elim0 i
  | push priorGraph node ih =>
      revert hn
      refine Fin.cases (fun hn => ?_) (fun dep hn => ?_) i
      · change observers 0 = true at hn
        have ha := arguments_congr q node (inputs 0)
          (values priorGraph (stabilize q priorGraph cache.1
            (fun dep => inputs dep.succ) (required node observers)).cache)
          (full q priorGraph (fun dep => inputs dep.succ)) (by
            intro dep hd
            apply ih
            apply necessity_observer
            simp [required, hn, hd])
        exact (refresh_correct node cache.2 _ (observers 0) hn).trans
          (congrArg node.run ha)
      · exact ih cache.1 (fun dep => inputs dep.succ) (required node observers) dep hn

theorem quiet (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) (i : Fin n)
    (hc : changedCone q graph cache inputs i = false) :
    values graph (stabilize q graph cache inputs observers).cache i = values graph cache i ∧
      (stabilize q graph cache inputs observers).recomputed i = false := by
  induction graph with
  | empty => exact Fin.elim0 i
  | push priorGraph node ih =>
      revert hc
      refine Fin.cases (fun hc => ?_) (fun dep hc => ?_) i
      · have hparts :
            hit node cache.2 (arguments q node (inputs 0) (values priorGraph cache.1)) = true ∧
              node.deps.any (changedCone q priorGraph cache.1 (fun dep => inputs dep.succ)) = false := by
            simpa [changedCone] using hc
        have ha := arguments_congr q node (inputs 0)
          (values priorGraph (stabilize q priorGraph cache.1
            (fun dep => inputs dep.succ) (required node observers)).cache)
          (values priorGraph cache.1) (by
            intro dep hd
            apply (ih cache.1 (fun dep => inputs dep.succ) (required node observers) dep ?_).1
            have h := List.any_eq_false.mp hparts.2 dep hd
            exact Bool.eq_false_iff.mpr h)
        have hh : hit node cache.2 (arguments q node (inputs 0)
            (values priorGraph (stabilize q priorGraph cache.1
              (fun dep => inputs dep.succ) (required node observers)).cache)) = true := by
          rw [ha]
          exact hparts.1
        constructor
        · exact congrArg entryValue (refresh_hit node cache.2 _ (observers 0) hh)
        · change (observers 0 && !hit node cache.2 _) = false
          simp [hh]
      · exact ih cache.1 (fun dep => inputs dep.succ) (required node observers) dep hc

theorem recomputed_necessary (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) (i : Fin n)
    (hr : (stabilize q graph cache inputs observers).recomputed i = true) :
    necessity graph observers i = true := by
  induction graph with
  | empty => exact Fin.elim0 i
  | push priorGraph node ih =>
      revert hr
      refine Fin.cases (fun hr => ?_) (fun dep hr => ?_) i
      · change (observers 0 && _) = true at hr
        exact (Bool.and_eq_true_iff.mp hr).1
      · exact ih cache.1 (fun dep => inputs dep.succ) (required node observers) dep hr

/-- Executions are confined to the changed-dependent and necessary intersection. -/
theorem cone (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) (i : Fin n)
    (hr : (stabilize q graph cache inputs observers).recomputed i = true) :
    changedCone q graph cache inputs i = true ∧ necessity graph observers i = true := by
  constructor
  · cases hc : changedCone q graph cache inputs i with
    | true => rfl
    | false =>
        have h := (quiet q graph cache inputs observers i hc).2
        rw [hr] at h
        contradiction
  · exact recomputed_necessary q graph cache inputs observers i hr

theorem observed_parity (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) (i : Fin n)
    (ho : observers i = true) :
    values graph (stabilize q graph cache inputs observers).cache i = full q graph inputs i :=
  parity q graph cache inputs observers i (necessity_observer graph observers i ho)

/-- The graph's newest node is zero. The trace lists recomputations in
dependency-first order, shifting the prior graph's indices on each push. -/
def recomputationTrace : {n : Nat} → Vec Bool n → List (Fin n)
  | 0, _ => []
  | n + 1, mask =>
    (recomputationTrace (fun i : Fin n => mask i.succ)).map Fin.succ ++
      (if mask 0 then [0] else [])

theorem mem_recomputationTrace {n : Nat} (mask : Vec Bool n) (i : Fin n) :
    i ∈ recomputationTrace mask ↔ mask i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · by_cases h : mask 0 = true <;> simp [recomputationTrace, h, Fin.succ_ne_zero]
    · by_cases h : mask 0 = true <;> simp [recomputationTrace, ih, h, Fin.succ_ne_zero]

private theorem recomputationTrace_ordered {n : Nat} (mask : Vec Bool n) :
    (recomputationTrace mask).Pairwise (fun i j => j.val < i.val) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [recomputationTrace, List.pairwise_append]
    refine ⟨List.Pairwise.map _ (fun _ _ h => Nat.succ_lt_succ h) (ih _), ?_, ?_⟩
    · by_cases h : mask 0 = true <;> simp [h]
    · intro i hi j hj
      obtain ⟨prior, _, rfl⟩ := List.mem_map.mp hi
      by_cases h : mask 0 = true
      · have hj' : j = 0 := by simpa [h] using hj
        subst j
        exact Nat.zero_lt_succ prior.val
      · simp [h] at hj

theorem trace_ordered (q : α → Q) (graph : Graph α n) (cache : Cache graph)
    (inputs : Vec Q n) (observers : Vec Bool n) :
    (recomputationTrace (stabilize q graph cache inputs observers).recomputed).Pairwise
      (fun i j => j.val < i.val) :=
  recomputationTrace_ordered _

#print axioms parity
#print axioms cone
#print axioms mem_recomputationTrace
#print axioms trace_ordered

end Residua.Incr
