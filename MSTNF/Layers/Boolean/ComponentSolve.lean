import MSTNF.Layers.Boolean.BooleanTable
namespace MSTNF.Boolean.ComponentSolve

open Round2 Round2.Hypergraph MSTNF.Boolean.Materialize
variable {n : Nat}

/-- Along a premise-to-head arc the upstream pop rank does not increase. -/
def Ordered (rules : Graph n) (rank : Fin n → Nat) : Prop :=
  ∀ e ∈ rules, ∀ p ∈ e.prem, rank e.head ≤ rank p

def owned (rules : Graph n) (rank : Fin n → Nat) (k : Nat) : Graph n :=
  rules.filter (fun e => decide (rank e.head = k))

def boundary (base prior : BVec n) (rank : Fin n → Nat) (k : Nat) : BVec n :=
  fun v => prior v || (base v && decide (rank v = k))

/-- Read prior components and the current block's seeds. Replay whole AND rules. -/
def block (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) (k : Nat)
    (prior : Bits n) : Run n :=
  solve (owned rules rank k) (boundary base prior.read rank k)

theorem retains (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) (k : Nat)
    (prior : Bits n) : Included prior.read (block rules base rank k prior).bits.read := by
  intro v hv
  rw [block, solve_exact]
  apply closure_base
  simp [boundary, hv]

theorem below_global (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) (k : Nat)
    (prior : Bits n) (sound : Included prior.read (closure rules base)) :
    Included (block rules base rank k prior).bits.read (closure rules base) := by
  rw [block, solve_exact]
  apply naive_le_closed
  constructor
  · intro v h
    simp only [boundary, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with previous | localSeed
    · exact sound v previous
    · exact closure_base rules base v localSeed.1
  · intro e h prem
    exact (closure_closed rules base).2 e (List.mem_filter.mp h).1 prem

private theorem local_derivation {rules : Graph n} {base : BVec n} {rank : Fin n → Nat}
    {k : Nat} {prior : Bits n} (ordered : Ordered rules rank)
    (ready : ∀ p, k < rank p → closure rules base p = true → prior.read p = true)
    {v : Fin n} (derived : Derives rules base v) :
    rank v = k → (block rules base rank k prior).bits.read v = true := by
  induction derived with
  | base v seed =>
    intro own
    rw [block, solve_exact]
    apply closure_base
    simp [boundary, seed, own]
  | edge e he prev ih =>
    intro own
    rw [block, solve_exact]
    apply (closure_closed _ _).2 e (List.mem_filter.mpr ⟨he, decide_eq_true own⟩)
    intro p hp
    by_cases same : rank p = k
    · simpa only [block, solve_exact, owned] using ih p hp same
    · have later := ordered e he p hp
      have strict : k < rank p := by omega
      exact closure_base _ _ p (by simp [boundary, ready p strict (derives_in_closure _ _ _ (prev p hp))])

/-- Pop ranks decrease along edges. Evaluate all blocks from high to low. -/
def descend (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) : Nat → Bits n → Bits n
  | 0, prior => prior
  | k+1, prior => descend rules base rank k (block rules base rank k prior).bits

theorem descend_exact (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (ordered : Ordered rules rank) (k : Nat) (prior : Bits n)
    (sound : Included prior.read (closure rules base))
    (ready : ∀ p, k ≤ rank p → closure rules base p = true → prior.read p = true) :
    (descend rules base rank k prior).read = closure rules base := by
  induction k generalizing prior with
  | zero => exact included_antisymm sound (fun p => ready p (Nat.zero_le _))
  | succ k ih =>
    apply ih _ (below_global _ _ _ _ _ sound)
    intro p above h
    by_cases self : rank p = k
    · exact local_derivation ordered ready ((membership_iff_derives _ _ _).mp h) self
    · exact retains _ _ _ _ _ p (ready p (by omega) h)

theorem schedule_exact (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) (count : Nat)
    (ordered : Ordered rules rank) (bounds : ∀ p, rank p < count) :
    (descend rules base rank count (store empty)).read = closure rules base := by
  apply descend_exact _ _ _ ordered
  · simpa only [read_store] using empty_le (closure rules base)
  · intro p passed
    exact False.elim (Nat.not_le_of_lt (bounds p) passed)

/-- Run only the components above `stop`. The returned state is the boundary
seen by the component at `stop - 1`; lower components have not run yet. -/
def descendTo (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (stop : Nat) : Nat → Bits n → Bits n
  | 0, prior => prior
  | k+1, prior =>
      if k < stop then prior
      else descendTo rules base rank stop k (block rules base rank k prior).bits

theorem descendTo_sound (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (stop count : Nat) (prior : Bits n)
    (sound : Included prior.read (closure rules base)) :
    Included (descendTo rules base rank stop count prior).read (closure rules base) := by
  induction count generalizing prior with
  | zero => simpa [descendTo] using sound
  | succ k ih =>
    by_cases h : k < stop
    · simpa [descendTo, h] using sound
    · simpa [descendTo, h] using
        ih (block rules base rank k prior).bits (below_global _ _ _ _ _ sound)

/-- Once the higher components are complete, a local block establishes every
true port at its rank. Stopping early preserves this fact for the processed
prefix of the condensation order. -/
theorem descendTo_ready (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (ordered : Ordered rules rank) (stop count : Nat) (prior : Bits n)
    (ready : ∀ p, count ≤ rank p → closure rules base p = true → prior.read p = true) :
    ∀ p, stop ≤ rank p → closure rules base p = true →
      (descendTo rules base rank stop count prior).read p = true := by
  induction count generalizing prior with
  | zero =>
    intro p _ hp
    simpa [descendTo] using ready p (Nat.zero_le _) hp
  | succ k ih =>
    by_cases h : k < stop
    · intro p above hp
      have passed : k + 1 ≤ rank p := by omega
      simpa [descendTo, h] using ready p passed hp
    · have nextReady : ∀ p, k ≤ rank p → closure rules base p = true →
          (block rules base rank k prior).bits.read p = true := by
        intro p above hp
        by_cases self : rank p = k
        · exact local_derivation ordered ready
            ((membership_iff_derives _ _ _).mp hp) self
        · exact retains _ _ _ _ _ p (ready p (by omega) hp)
      intro p above hp
      simpa [descendTo, h] using
        ih (block rules base rank k prior).bits nextReady p above hp

/-- Every exported port at or above `stop` already agrees with the global
least model before the lower components run. -/
theorem descendTo_exact (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (ordered : Ordered rules rank) (count stop : Nat)
    (bounds : ∀ p, rank p < count) (p : Fin n) (above : stop ≤ rank p) :
    (descendTo rules base rank stop count (store empty)).read p =
      closure rules base p := by
  have sound : Included
      (descendTo rules base rank stop count (store empty)).read
      (closure rules base) :=
    descendTo_sound _ _ _ _ _ _ (by simpa only [read_store] using empty_le (closure rules base))
  have ready : ∀ v, count ≤ rank v → closure rules base v = true →
      (store empty : Bits n).read v = true := by
    intro v passed _
    exact False.elim (Nat.not_le_of_lt (bounds v) passed)
  have complete := descendTo_ready rules base rank ordered stop count
    (store empty) ready p above
  cases hclosure : closure rules base p <;>
    cases hresult : (descendTo rules base rank stop count (store empty)).read p <;>
    simp_all [Included]

/-- With the completed predecessors fixed, solving one owned block gives the
global least-model value at each member of that block. -/
theorem block_target_exact (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (ordered : Ordered rules rank) (count target : Nat)
    (bounds : ∀ p, rank p < count) (p : Fin n) (member : rank p = target) :
    (block rules base rank target
      (descendTo rules base rank (target + 1) count (store empty))).bits.read p =
      closure rules base p := by
  let prior := descendTo rules base rank (target + 1) count (store empty)
  have priorSound : Included prior.read (closure rules base) :=
    descendTo_sound _ _ _ _ _ _
      (by simpa only [read_store] using empty_le (closure rules base))
  have sound : Included (block rules base rank target prior).bits.read
      (closure rules base) := below_global _ _ _ _ _ priorSound
  have predecessors : ∀ v, target < rank v → closure rules base v = true →
      prior.read v = true := by
    intro v higher established
    have exact := descendTo_exact rules base rank ordered count (target + 1)
      bounds v (by omega)
    rw [exact]
    exact established
  have complete : closure rules base p = true →
      (block rules base rank target prior).bits.read p = true := by
    intro established
    exact local_derivation ordered predecessors
      ((membership_iff_derives _ _ _).mp established) member
  cases hclosure : closure rules base p <;>
    cases hresult : (block rules base rank target prior).bits.read p <;>
    simp_all [Included, prior]

/-- An owned block can add facts only at its own rank. -/
theorem block_other_eq (rules : Graph n) (base : BVec n) (rank : Fin n → Nat)
    (target : Nat) (prior : Bits n) (p : Fin n) (outside : rank p ≠ target) :
    (block rules base rank target prior).bits.read p = prior.read p := by
  have kept := retains rules base rank target prior p
  have noNew : (block rules base rank target prior).bits.read p = true →
      prior.read p = true := by
    rw [block, solve_exact]
    intro present
    cases (membership_iff_derives _ _ _).mp present with
    | base _ seed =>
        simpa [boundary, outside] using seed
    | edge e ownedRule _ =>
        have owns : rank e.head = target := by
          simpa [owned] using (List.mem_filter.mp ownedRule).2
        exact False.elim (outside owns)
  cases hprior : prior.read p <;>
    cases hresult : (block rules base rank target prior).bits.read p <;>
    simp_all [Included]

def checkOrder (rules : Graph n) (rank : Fin n → Nat) (count : Nat) : Bool :=
  decide (count ≤ n) && SCCBound.allFin n (fun p => decide (rank p < count)) &&
    rules.all (fun e => e.prem.all (fun p => decide (rank e.head ≤ rank p)))

theorem checked_order {rules : Graph n} {rank : Fin n → Nat} {count : Nat}
    (ok : checkOrder rules rank count = true) : Ordered rules rank ∧ ∀ p, rank p < count := by
  simp only [checkOrder, Bool.and_eq_true, SCCBound.allFin_eq_true, decide_eq_true_eq,
    List.all_eq_true] at ok
  exact ⟨ok.2, ok.1.2⟩

/-- A finite decoder can pass ranks from another runtime. Validate them against
the exact graph passed to this invocation before using the component schedule. -/
def checkedSolve (rules : Graph n) (base : BVec n) (rank : Fin n → Nat) (count : Nat) :
    Option (Bits n) :=
  if checkOrder rules rank count then some (descend rules base rank count (store empty)) else none

theorem accepted_equals_least {rules : Graph n} {base : BVec n} {rank : Fin n → Nat}
    {count : Nat} {answer : Bits n} (accepted : checkedSolve rules base rank count = some answer) :
    answer.read = closure rules base := by
  unfold checkedSolve at accepted
  split at accepted
  · rename_i ok
    cases accepted
    exact schedule_exact _ _ _ _ (checked_order ok).1 (checked_order ok).2
  · contradiction

theorem accepted_least_fixed_point {rules : Graph n} {base : BVec n} {rank : Fin n → Nat}
    {count : Nat} {answer : Bits n} (ok : checkedSolve rules base rank count = some answer) :
    Saturated rules base answer.read ∧ ∀ t, Saturated rules base t → Included answer.read t := by
  rw [accepted_equals_least ok]
  exact least_fixed_point rules base

end MSTNF.Boolean.ComponentSolve
