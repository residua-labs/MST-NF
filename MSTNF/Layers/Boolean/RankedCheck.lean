import MSTNF.Layers.Boolean.RankedSelection
namespace MSTNF.Boolean.RankedCheck

open Round2 Round2.Hypergraph RankedSelection

structure Table (n : Nat) (α : Type) where
  cells : Array (Option (Mark n α))
  width : cells.size = n

private theorem table_eq {a b : Table n α} (same : a.cells = b.cells) : a = b := by
  cases a
  cases b
  cases same
  rfl

def Table.read (t : Table n α) : Cells n α := fun v => t.cells[v.val]'(t.width.symm ▸ v.isLt)

def tabulate (f : Cells n α) : Table n α := ⟨Array.ofFn f, Array.size_ofFn _⟩

@[simp] theorem tabulate_read (f : Cells n α) : (tabulate f).read = f := by
  funext v
  exact SCCBound.get_ofFn f v _

/-- Synchronous rounds use two finite arrays and stop when every cell is unchanged. -/
def run [DecidableEq α] (c : Program n α) (t : Table n α) : Nat → Table n α
  | 0 => t
  | fuel + 1 =>
    let next := tabulate (tick c t.read)
    if next.cells = t.cells then t else run c next fuel

theorem run_eq [DecidableEq α] (c : Program n α) (t : Table n α) (fuel : Nat) :
    (run c t fuel).read = iterate (tick c) t.read fuel := by
  induction fuel generalizing t with
  | zero => rfl
  | succ k ih =>
    have shift : iterate (tick c) t.read (k+1) = iterate (tick c) (tick c t.read) k := by
      rw [Nat.add_comm k 1, iterate_add]; rfl
    rw [shift]
    change (run c t (k+1)).read = iterate (tick c) (tick c t.read) k
    simp only [run]
    split
    next same =>
      have eq : tabulate (tick c t.read) = t := table_eq same
      have fixed := tabulate_read (tick c t.read)
      rw [eq] at fixed
      rw [← fixed, iterate_fixed _ _ fixed.symm]
    next _ => simpa using ih (tabulate (tick c t.read))

def solve [DecidableEq α] (c : Program n α) := run c (tabulate (initial c)) n

@[simp] theorem solve_eq [DecidableEq α] (c : Program n α) : (solve c).read = stage c n := by
  simp [solve, run_eq, stage]

/-- The cells whose claimed derivations have arrived by round `k`. -/
def rankCut (s : Cells n α) (k : Nat) : Cells n α :=
  fun v => (s v).filter (fun m => decide (m.rank ≤ k))

@[simp] theorem rankCut_none {s : Cells n α} {v : Fin n} (h : s v = none) (k : Nat) :
    rankCut s k v = none := by simp [rankCut, h, Option.filter]

@[simp] theorem rankCut_keep {s : Cells n α} {v : Fin n} {m : Mark n α} {k : Nat}
    (read : s v = some m) (bound : m.rank ≤ k) : rankCut s k v = some m := by
  simp [rankCut, read, Option.filter, bound]

@[simp] theorem rankCut_wait {s : Cells n α} {v : Fin n} {m : Mark n α} {k : Nat}
    (read : s v = some m) (early : k < m.rank) : rankCut s k v = none := by
  simp [rankCut, read, Option.filter, Nat.not_le.mpr early]

private theorem first_none_of_included (c : Program n α) (v : Fin n) {s t : Cells n α}
    (incl : Included (present s) (present t)) (absent : first c t v = none) :
    first c s v = none := by
  apply List.find?_eq_none.mpr
  intro r member on
  apply List.find?_eq_none.mp absent r member
  exact List.all_eq_true.mpr (fun p premise => incl p (List.all_eq_true.mp on p premise))

private theorem rankCut_sub (s : Cells n α) (k : Nat) :
    Included (present (rankCut s k)) (present s) := by
  intro v h
  cases read : s v with
  | none => simp [present, rankCut_none read] at h
  | some m => simp [present, read]

private theorem rankCut_mono (s : Cells n α) {k j : Nat} (le : k ≤ j) :
    Included (present (rankCut s k)) (present (rankCut s j)) := by
  intro v h
  cases read : s v with
  | none => simp [present, rankCut_none read] at h
  | some m =>
    by_cases bound : m.rank ≤ k
    · simp [present, rankCut_keep read (Nat.le_trans bound le)]
    · simp [present, rankCut_wait read (Nat.lt_of_not_ge bound)] at h

/-- Check the start, first derivation round, ordered witness, and absence
against the complete program. Once a rule is ready it stays ready, so checking
the round immediately before a claimed birth also rules out every earlier birth. -/
def checkCanonicalRow [DecidableEq α] (c : Program n α) (s : Cells n α) (v : Fin n) : Bool :=
  decide (rankCut s 0 v = initial c v) &&
    match s v with
    | none => (first c s v).isNone
    | some m =>
      decide (m.rank ≤ n) &&
        match m.rank with
        | 0 => true
        | j + 1 =>
          decide (tick c (rankCut s j) v = some m) &&
            match j with
            | 0 => true
            | i + 1 => (first c (rankCut s i) v).isNone

def checkCanonical [DecidableEq α] (c : Program n α) (s : Cells n α) : Bool :=
  (vertices n).all (checkCanonicalRow c s)

private theorem rankCut_step [DecidableEq α] (c : Program n α) (s : Cells n α)
    (k : Nat) (v : Fin n) (ok : checkCanonicalRow c s v = true) :
    tick c (rankCut s k) v = rankCut s (k+1) v := by
  cases read : s v with
  | none =>
    simp only [checkCanonicalRow, read, Bool.and_eq_true, decide_eq_true_eq] at ok
    have absent : first c s v = none := by simpa using ok.2
    have absentCut := first_none_of_included c v (rankCut_sub s k) absent
    simp [tick, rankCut_none read, absentCut]
  | some m =>
    by_cases kept : m.rank ≤ k
    · rw [retained c _ (rankCut_keep read kept), rankCut_keep read (Nat.le_succ_of_le kept)]
    · have waiting : rankCut s k v = none := rankCut_wait read (Nat.lt_of_not_ge kept)
      cases rank : m.rank with
      | zero => exact False.elim (kept (by simp [rank]))
      | succ j =>
        simp only [checkCanonicalRow, read, rank, Bool.and_eq_true, decide_eq_true_eq] at ok
        have birth : tick c (rankCut s j) v = some m := ok.2.2.1
        by_cases now : j = k
        · subst j
          exact birth.trans (rankCut_keep read (by omega)).symm
        · have early : k < j := by omega
          cases j with
          | zero => omega
          | succ i =>
            have absent : first c (rankCut s i) v = none := by simpa using ok.2.2.2
            have absentCut := first_none_of_included c v (rankCut_mono s (show k ≤ i by omega)) absent
            rw [rankCut_wait read (show k+1 < m.rank by omega)]
            simp [tick, waiting, absentCut]

/-- The check determines the exact ranked cells, including the selection
policy. The exact Boolean support check also admits other valid witnesses. -/
theorem checkCanonical_sound [DecidableEq α] (c : Program n α) (s : Cells n α)
    (ok : checkCanonical c s = true) : s = (solve c).read := by
  have atCell (v : Fin n) : checkCanonicalRow c s v = true :=
    List.all_eq_true.mp ok v (mem_vertices v)
  have stages (k : Nat) : rankCut s k = stage c k := by
    induction k with
    | zero =>
      funext v
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp (atCell v)).1
    | succ k ih =>
      change rankCut s (k+1) = tick c (stage c k)
      rw [← ih]
      funext v
      exact (rankCut_step c s k v (atCell v)).symm
  rw [solve_eq, ← stages n]
  funext v
  cases read : s v with
  | none => simp [rankCut_none read]
  | some m =>
    have test := atCell v
    simp only [checkCanonicalRow, read, Bool.and_eq_true, decide_eq_true_eq] at test
    exact (rankCut_keep read test.2.1).symm

private theorem rankCut_stage (c : Program n α) {early late : Nat} (le : early ≤ late) :
    rankCut (stage c late) early = stage c early := by
  funext v
  cases read : stage c late v with
  | none =>
    rw [rankCut_none read]
    cases earlier : stage c early v with
    | none => rfl
    | some m =>
      have impossible := read.symm.trans (persists c le earlier)
      cases impossible
  | some m =>
    by_cases bound : m.rank ≤ early
    · rw [rankCut_keep read bound, persists c bound (rank_attained c read)]
    · have wait := Nat.lt_of_not_ge bound
      rw [rankCut_wait read wait, before_rank c read wait]

private theorem first_none_of_tick_none (c : Program n α) {s : Cells n α} {v : Fin n}
    (off : tick c s v = none) : (first c s v).isNone = true := by
  cases firstRule : first c s v with
  | none => rfl
  | some r => cases read : s v <;> simp [tick, read, firstRule] at off

/-- A canonical fresh table always passes the rank and occurrence check. -/
theorem checkCanonical_complete [DecidableEq α] (c : Program n α) :
    checkCanonical c (solve c).read = true := by
  rw [solve_eq]
  apply List.all_eq_true.mpr
  intro v _
  have atZero : rankCut (stage c n) 0 = initial c := rankCut_stage c (Nat.zero_le n)
  unfold checkCanonicalRow
  refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (congrFun atZero v), ?_⟩
  cases final : stage c n v with
  | none =>
    have nextTruth : present (stage c (n + 1)) = closure c.graph c.seed := by
      rw [stage_present]
      change step c.graph c.seed (iterate (step c.graph c.seed) c.seed n) = _
      rw [← stage_present c n, exact_truth, closure_fixed]
    have absent : (stage c (n + 1) v).isSome = false := by
      change present (stage c (n + 1)) v = false
      rw [nextTruth, ← exact_truth c]
      simp [present, final]
    have noTick : stage c (n + 1) v = none := by
      cases next : stage c (n + 1) v with
      | none => rfl
      | some m => simp [next] at absent
    exact first_none_of_tick_none c noTick
  | some m =>
    have within := rank_bounded c final
    refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true within, ?_⟩
    cases rank : m.rank with
    | zero => rfl
    | succ j =>
      have arrival := rank_attained c final
      rw [rank] at arrival
      change tick c (stage c j) v = some m at arrival
      have birth : decide (tick c (rankCut (stage c n) j) v = some m) = true := by
        rw [rankCut_stage c (show j ≤ n by omega)]
        exact decide_eq_true arrival
      refine (Bool.and_eq_true _ _).mpr ⟨birth, ?_⟩
      cases j with
      | zero => rfl
      | succ i =>
        change (first c (rankCut (stage c n) i) v).isNone = true
        rw [rankCut_stage c (show i ≤ n by omega)]
        exact first_none_of_tick_none c (s := stage c i)
          (before_rank c final (show i + 1 < m.rank by omega))

def checkRow [DecidableEq α] (c : Program n α) (s : Cells n α) (v : Fin n) : Bool :=
  match s v with
  | none => true
  | some m => match m.via with
    | none => c.seed v && decide (m.rank = 0)
    | some r => decide (r ∈ c.rules v) && decide (m.rank = maximum s r.premises + 1) && ready s r

def checkRanks [DecidableEq α] (c : Program n α) (s : Cells n α) :=
  (vertices n).all (checkRow c s)

theorem checkRanks_iff [DecidableEq α] (c : Program n α) (s : Cells n α) :
    checkRanks c s = true ↔ Valid c s := by
  simp only [checkRanks, List.all_eq_true, mem_vertices, true_implies]
  constructor
  · intro checked v m read
    have h := checked v
    obtain ⟨rk, via⟩ := m
    cases via with
    | none =>
      simp [checkRow, read] at h
      obtain ⟨hb, rfl⟩ := h
      exact .inl ⟨hb, rfl⟩
    | some r =>
      simp [checkRow, read, ready, List.all_eq_true] at h
      exact .inr ⟨r, h.1.1, rfl, h.1.2, h.2⟩
  · intro valid v
    cases read : s v with
    | none => simp [checkRow, read]
    | some m =>
      rcases valid v m read with ⟨hb, rfl⟩ | ⟨r, member, via, rank, ps⟩
      · simp [checkRow, read, hb]
      · simpa [checkRow, read, via, rank, member, ready, List.all_eq_true] using ps

def checkModel (c : Program n α) (m : BVec n) : Bool := (vertices n).all fun v =>
  m v || (!c.seed v && !(c.rules v).any (fun r => r.premises.all m))

theorem checkModel_iff (c : Program n α) (m : BVec n) :
    checkModel c m = true ↔ Saturated c.graph c.seed m := by
  simp only [checkModel, List.all_eq_true, mem_vertices, true_implies]
  constructor
  · intro check
    constructor
    · intro v seed
      simpa [seed] using check v
    · intro e mem enabled
      obtain ⟨r, hr, hp⟩ := (graph_members _ _).mp mem
      have h : (c.rules e.head).any (fun r => r.premises.all m) = true :=
        List.any_eq_true.mpr ⟨r, hr, List.all_eq_true.mpr (hp ▸ enabled)⟩
      simpa [h] using check e.head
  · intro sat v
    cases hv : m v with
    | true => simp
    | false =>
      have ns : c.seed v = false := by
        cases hb : c.seed v with
        | false => rfl
        | true => have yes := sat.1 v hb; simp [hv] at yes
      simp only [Bool.false_or, ns, Bool.not_false, Bool.true_and, Bool.not_eq_true']
      apply List.any_eq_false.mpr
      intro r hr
      cases on : r.premises.all m with
      | false => decide
      | true =>
        have yes := sat.2 ⟨v, r.premises⟩ ((graph_members _ _).mpr ⟨r, hr, rfl⟩)
          (List.all_eq_true.mp on)
        simp [hv] at yes

theorem valid_sound (c : Program n α) (s : Cells n α) (valid : Valid c s) :
    Included (present s) (closure c.graph c.seed) := by
  suffices aux : ∀ k v (m : Mark n α), m.rank = k → s v = some m → closure c.graph c.seed v = true by
    intro v presentV
    cases hv : s v with
    | none => simp [present, hv] at presentV
    | some m => exact aux m.rank v m rfl hv
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v m eq read
    rcases valid v m read with seed | ⟨r, mem, _, rank, ps⟩
    · exact closure_base _ _ v seed.1
    · apply (closure_closed _ _).2 ⟨v, r.premises⟩ ((graph_members _ _).mpr ⟨r, mem, rfl⟩)
      intro p hp
      cases pm : s p with
      | none => simpa [present, pm] using ps p hp
      | some earlier =>
        have le : earlier.rank ≤ maximum s r.premises := by
          simpa [level, pm] using (below_maximum s hp)
        exact ih earlier.rank (by omega) p earlier rfl pm

def positive [DecidableEq α] (c : Program n α) (s : Cells n α) (goal : Fin n) :=
  checkRanks c s && present s goal

def exactSet [DecidableEq α] (c : Program n α) (s : Cells n α) :=
  checkRanks c s && checkModel c (present s)

def negative (c : Program n α) (m : BVec n) (goal : Fin n) := checkModel c m && !m goal

theorem positive_sound [DecidableEq α] (c : Program n α) (s : Cells n α) (goal : Fin n)
    (accepted : positive c s goal = true) : Derives c.graph c.seed goal := by
  obtain ⟨checked, member⟩ := (Bool.and_eq_true _ _).mp accepted
  exact (membership_iff_derives _ _ _).mp (valid_sound _ _ ((checkRanks_iff _ _).mp checked) _ member)

/-- A checked captured derivation transfers when its seeds and rules belong to the full program. -/
theorem positive_admitted_sound [DecidableEq α]
    (captured : Program n α) (full : Program n β) (s : Cells n α) (goal : Fin n)
    (seed_sound : Included captured.seed full.seed)
    (rule_sound : ∀ e ∈ captured.graph, e ∈ full.graph)
    (accepted : positive captured s goal = true) : Derives full.graph full.seed goal := by
  have selected : Derives captured.graph captured.seed goal :=
    positive_sound captured s goal accepted
  have inCaptured : closure captured.graph captured.seed goal = true :=
    derives_in_closure _ _ _ selected
  have inFull : closure full.graph full.seed goal = true :=
    closure_mono rule_sound seed_sound goal inCaptured
  exact (membership_iff_derives _ _ _).mp inFull

theorem exactSet_sound [DecidableEq α] (c : Program n α) (s : Cells n α)
    (accepted : exactSet c s = true) : present s = closure c.graph c.seed := by
  obtain ⟨checked, closed⟩ := (Bool.and_eq_true _ _).mp accepted
  exact included_antisymm (valid_sound _ _ ((checkRanks_iff _ _).mp checked))
    ((least_fixed_point _ _).2 _ ((checkModel_iff _ _).mp closed))

theorem negative_sound (c : Program n α) (m : BVec n) (goal : Fin n)
    (accepted : negative c m goal = true) : ¬ Derives c.graph c.seed goal := by
  obtain ⟨closed, absent⟩ := (Bool.and_eq_true _ _).mp accepted
  intro derives
  have found := (least_fixed_point _ _).2 _ ((checkModel_iff _ _).mp closed) goal
    ((membership_iff_derives _ _ _).mpr derives)
  simp [found] at absent

theorem solve_checked [DecidableEq α] (c : Program n α) : exactSet c (solve c).read = true := by
  simp only [solve_eq, exactSet, Bool.and_eq_true, checkRanks_iff, checkModel_iff, exact_truth]
  exact ⟨stage_valid _ _, closure_closed _ _⟩

theorem positive_complete [DecidableEq α] (c : Program n α) (goal : Fin n)
    (h : Derives c.graph c.seed goal) : positive c (solve c).read goal = true := by
  simp only [positive, Bool.and_eq_true, solve_eq, checkRanks_iff, exact_truth]
  exact ⟨stage_valid _ _, (membership_iff_derives _ _ _).mpr h⟩

theorem negative_complete [DecidableEq α] (c : Program n α) (goal : Fin n)
    (h : ¬ Derives c.graph c.seed goal) : negative c (present (solve c).read) goal = true := by
  have missing : closure c.graph c.seed goal = false := by
    cases value : closure c.graph c.seed goal with
    | false => rfl
    | true => exact False.elim (h ((membership_iff_derives _ _ _).mp value))
  simp [negative, exact_truth, checkModel_iff, closure_closed, missing]

/-- Opening a head requires every premise of every alternative, including false alternatives. -/
def closedScope (c : Program n α) (scope : BVec n) : Bool := (vertices n).all fun v =>
  !scope v || (c.rules v).all fun r => r.premises.all scope

theorem closedScope_iff (c : Program n α) (scope : BVec n) :
    closedScope c scope = true ↔
      ∀ v, scope v = true → ∀ r ∈ c.rules v, ∀ p ∈ r.premises, scope p = true := by
  simp only [closedScope, List.all_eq_true, mem_vertices, true_implies]
  constructor
  · intro h v yes
    simpa [yes] using h v
  · intro h v
    cases yes : scope v with
    | false => simp
    | true => simpa using h v yes

/-- Outside the scoped reads the extended model admits everything. Thus no other head is read. -/
def scopedNegative (c : Program n α) (scope m : BVec n) (goal : Fin n) :=
  scope goal && closedScope c scope && negative c (fun v => !scope v || m v) goal

theorem scopedNegative_sound (c : Program n α) (scope m : BVec n) (goal : Fin n)
    (accepted : scopedNegative c scope m goal = true) : ¬ Derives c.graph c.seed goal :=
  negative_sound _ _ _ ((Bool.and_eq_true _ _).mp accepted).2

/-- A captured negative answer also applies to the full program when its
scoped reads include every full seed and rule with a head in the scope.
The model is true outside the scope, so no outside head range is needed. -/
theorem scopedNegative_completeRead_sound
    (captured : Program n α) (full : Program n β)
    (scope m : BVec n) (goal : Fin n)
    (seed_complete : ∀ v, scope v = true → full.seed v = true → captured.seed v = true)
    (rule_complete : ∀ e, scope e.head = true → e ∈ full.graph → e ∈ captured.graph)
    (accepted : scopedNegative captured scope m goal = true) :
    ¬ Derives full.graph full.seed goal := by
  let extended : BVec n := fun v => !scope v || m v
  have checked : negative captured extended goal = true :=
    ((Bool.and_eq_true _ _).mp accepted).2
  have model : checkModel captured extended = true :=
    ((Bool.and_eq_true _ _).mp checked).1
  have absent : (!extended goal) = true :=
    ((Bool.and_eq_true _ _).mp checked).2
  have capturedSat : Saturated captured.graph captured.seed extended :=
    (checkModel_iff captured extended).mp model
  have fullSat : Saturated full.graph full.seed extended := by
    constructor
    · intro v hseed
      cases hs : scope v with
      | false => simp [extended, hs]
      | true => exact capturedSat.1 v (seed_complete v hs hseed)
    · intro e he hp
      cases hs : scope e.head with
      | false => simp [extended, hs]
      | true => exact capturedSat.2 e (rule_complete e hs he) hp
  have fullChecked : negative full extended goal = true :=
    (Bool.and_eq_true _ _).mpr ⟨(checkModel_iff full extended).mpr fullSat, absent⟩
  exact negative_sound full extended goal fullChecked

theorem scopedNegative_complete [DecidableEq α] (c : Program n α) (goal : Fin n)
    (h : ¬ Derives c.graph c.seed goal) :
    scopedNegative c (fun _ => true) (present (solve c).read) goal = true := by
  simpa [scopedNegative, closedScope_iff] using negative_complete c goal h

end MSTNF.Boolean.RankedCheck
