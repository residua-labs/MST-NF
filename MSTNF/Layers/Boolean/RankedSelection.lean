import MSTNF.Layers.Boolean.BooleanTable
namespace MSTNF.Boolean.RankedSelection

open Round2 Round2.Hypergraph

/-- The payload names the entire selected occurrence. Its ordered premises retain repeats. -/
structure Rule (n : Nat) (α : Type) where
  premises : List (Fin n)
  occurrence : α
  deriving DecidableEq, Repr

structure Program (n : Nat) (α : Type) where
  seed : BVec n
  /-- The order of an authenticated head range breaks ties in the same derivation round. -/
  rules : Fin n → List (Rule n α)

def vertices (n : Nat) : List (Fin n) :=
  (List.range n).attach.map fun i => ⟨i.val, List.mem_range.mp i.property⟩

theorem mem_vertices (v : Fin n) : v ∈ vertices n :=
  List.mem_map.mpr ⟨⟨v.val, List.mem_range.mpr v.isLt⟩, List.mem_attach _ _, rfl⟩

def Program.graph (c : Program n α) : Graph n :=
  (vertices n).flatMap fun v => (c.rules v).map fun r => ⟨v, r.premises⟩

theorem graph_members (c : Program n α) (e : Edge n) :
    e ∈ c.graph ↔ ∃ r ∈ c.rules e.head, r.premises = e.prem := by
  cases e with
  | mk h ps =>
    simp only [Program.graph, List.mem_flatMap, mem_vertices, true_and, List.mem_map]
    constructor
    · rintro ⟨v, r, mem, eq⟩
      cases eq
      exact ⟨r, mem, rfl⟩
    · rintro ⟨r, mem, same⟩
      exact ⟨h, r, mem, congrArg (Edge.mk h) same⟩

structure Mark (n : Nat) (α : Type) where
  rank : Nat
  via : Option (Rule n α)
  deriving DecidableEq, Repr

abbrev Cells (n : Nat) (α : Type) := Fin n → Option (Mark n α)

def present (s : Cells n α) : BVec n := fun p => (s p).isSome

def level (s : Cells n α) (p : Fin n) := ((s p).map Mark.rank).getD 0

def maximum (s : Cells n α) : List (Fin n) → Nat
  | [] => 0
  | p :: ps => max (level s p) (maximum s ps)

theorem below_maximum (s : Cells n α) {ps : List (Fin n)} {p : Fin n} (mem : p ∈ ps) :
    level s p ≤ maximum s ps := by
  induction ps with
  | nil => cases mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maximum_le (s : Cells n α) (ps : List (Fin n)) (k : Nat) :
    maximum s ps ≤ k ↔ ∀ p ∈ ps, level s p ≤ k := by
  induction ps with
  | nil => simp [maximum]
  | cons p ps ih => simp [maximum, ih, Nat.max_le]

def ready (s : Cells n α) (r : Rule n α) := r.premises.all (present s)

def first (c : Program n α) (s : Cells n α) (v : Fin n) :=
  (c.rules v).find? (ready s)

def initial (c : Program n α) : Cells n α :=
  fun v => if c.seed v then some ⟨0, none⟩ else none

def tick (c : Program n α) (s : Cells n α) : Cells n α := fun v =>
  match s v with
  | some m => some m
  | none => (first c s v).map fun r => ⟨maximum s r.premises + 1, some r⟩

def stage (c : Program n α) : Nat → Cells n α := iterate (tick c) (initial c)

theorem retained (c : Program n α) (s : Cells n α) {v : Fin n} {m : Mark n α}
    (h : s v = some m) : tick c s v = some m := by simp [tick, h]

theorem persists (c : Program n α) {i j : Nat} (le : i ≤ j) {v : Fin n} {m : Mark n α}
    (h : stage c i v = some m) : stage c j v = some m := by
  induction le with
  | refl => exact h
  | step _ ih => exact retained c _ ih

private theorem first_some (c : Program n α) (s : Cells n α) (v : Fin n) :
    (first c s v).isSome = heads c.graph (present s) v := by
  apply bool_ext
  simp only [first, List.find?_isSome, ready, List.all_eq_true, heads_iff]
  constructor
  · rintro ⟨r, hr, ps⟩
    exact ⟨⟨v, r.premises⟩, (graph_members _ _).mpr ⟨r, hr, rfl⟩, rfl, ps⟩
  · rintro ⟨e, he, rfl, ps⟩
    obtain ⟨r, hr, same⟩ := (graph_members _ _).mp he
    exact ⟨r, hr, same ▸ ps⟩

@[simp] theorem initial_present (c : Program n α) : present (initial c) = c.seed := by
  funext v
  cases h : c.seed v <;> simp [present, initial, h]

theorem tick_present (c : Program n α) (s : Cells n α) (seeds : Included c.seed (present s)) :
    present (tick c s) = step c.graph c.seed (present s) := by
  funext v
  cases h : s v with
  | some m => simp [present, tick, h, step]
  | none =>
    have notSeed : c.seed v = false := by
      cases hb : c.seed v with
      | false => rfl
      | true => simpa [present, h] using seeds v hb
    simp [present, tick, h, step, notSeed, first_some]

theorem stage_present (c : Program n α) (k : Nat) :
    present (stage c k) = iterate (step c.graph c.seed) c.seed k := by
  have both : (present (stage c k) = iterate (step c.graph c.seed) c.seed k) ∧
      Included c.seed (present (stage c k)) := by
    induction k with
    | zero => exact ⟨initial_present c, (initial_present c).symm ▸ included_refl _⟩
    | succ k ih =>
      change present (tick c (stage c k)) = _ ∧ Included c.seed (present (tick c (stage c k)))
      rw [tick_present _ _ ih.2]
      exact ⟨congrArg (step _ _) ih.1, base_step _ _ _⟩
  exact both.1

/-- Run the stock finite-height and leastness theorems starting from the admitted seeds at rank zero. -/
theorem exact_truth (c : Program n α) : present (stage c n) = closure c.graph c.seed := by
  rw [stage_present]
  let f := step c.graph c.seed
  have fixed : f (iterate f c.seed n) = iterate f c.seed n :=
    boolean_bound_fixed f (step_infl _ _) _
  apply included_antisymm
  · have below : ∀ i, Included (iterate f c.seed i) (closure c.graph c.seed) := by
      intro i
      induction i with
      | zero => exact closure_base _ _
      | succ i ih =>
        have inc := step_mono c.graph c.seed ih
        rw [closure_fixed] at inc
        exact inc
    exact below n
  · exact (least_fixed_point _ _).2 _ ((closed_iff_fixed _ _ _).mpr fixed)

/-- Every selected occurrence is a member of its head's list, with its exact original payload. -/
def Valid (c : Program n α) (s : Cells n α) : Prop :=
  ∀ v m, s v = some m →
    (c.seed v = true ∧ m = ⟨0, none⟩) ∨
    ∃ r ∈ c.rules v, m.via = some r ∧ m.rank = maximum s r.premises + 1 ∧
      ∀ p ∈ r.premises, present s p = true

private theorem maximum_agrees {s t : Cells n α} {ps : List (Fin n)}
    (same : ∀ p ∈ ps, s p = t p) : maximum s ps = maximum t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := same p (by simp)
    simp only [maximum, level, h, ih (fun q hq => same q (List.mem_cons_of_mem p hq))]

private theorem enabled_retained (c : Program n α) (s : Cells n α) {p : Fin n}
    (h : present s p = true) : tick c s p = s p := by
  cases hp : s p with
  | none => simp [present, hp] at h
  | some m => exact retained _ _ hp

private theorem tick_valid (c : Program n α) (s : Cells n α) (old : Valid c s) :
    Valid c (tick c s) := by
  intro v m read
  cases hv : s v with
  | some prior =>
    rw [retained _ _ hv] at read
    cases read
    rcases old v _ hv with seed | ⟨r, mem, via, rank, ps⟩
    · exact .inl seed
    · have eqs := fun p hp => enabled_retained c s (ps p hp)
      exact .inr ⟨r, mem, via, (maximum_agrees eqs).symm ▸ rank,
        fun p hp => by simpa only [present, eqs p hp] using ps p hp⟩
  | none =>
    cases hf : first c s v with
    | none => simp [tick, hv, hf] at read
    | some r =>
      simp [tick, hv, hf] at read
      subst m
      have mem := List.mem_of_find?_eq_some hf
      have ps := List.all_eq_true.mp (List.find?_some hf : ready s r = true)
      have eqs := fun p hp => enabled_retained c s (ps p hp)
      exact .inr ⟨r, mem, rfl, by rw [maximum_agrees eqs],
        fun p hp => by simpa only [present, eqs p hp] using ps p hp⟩

theorem stage_valid (c : Program n α) (k : Nat) : Valid c (stage c k) := by
  induction k with
  | zero =>
    intro v m read
    change (if c.seed v then some ⟨0, none⟩ else none) = some m at read
    split at read
    · cases read; exact .inl ⟨by assumption, rfl⟩
    · contradiction
  | succ k ih => exact tick_valid c _ ih

theorem rank_bounded (c : Program n α) {k : Nat} {v : Fin n} {m : Mark n α}
    (read : stage c k v = some m) : m.rank ≤ k := by
  induction k generalizing v m with
  | zero =>
    change (if c.seed v then some ⟨0, none⟩ else none) = some m at read
    split at read
    · cases read; exact Nat.zero_le _
    · contradiction
  | succ k ih =>
    change tick c (stage c k) v = some m at read
    cases old : stage c k v with
    | some prior =>
      rw [retained _ _ old] at read
      cases read
      exact Nat.le_succ_of_le (ih old)
    | none =>
      cases chosen : first c (stage c k) v with
      | none => simp [tick, old, chosen] at read
      | some r =>
        simp [tick, old, chosen] at read
        subst m
        apply Nat.succ_le_succ
        apply (maximum_le _ _ _).mpr
        intro p _
        cases h : stage c k p with
        | none => simp [level, h]
        | some pm => simpa [level, h] using ih h

private theorem fires (c : Program n α) {v : Fin n} {k : Nat} {r : Rule n α}
    (member : r ∈ c.rules v) (on : ready (stage c k) r = true) :
    ∃ m, stage c (k+1) v = some m := by
  have h : (first c (stage c k) v).isSome := List.find?_isSome.mpr ⟨r, member, on⟩
  cases prev : stage c k v with
  | some m => exact ⟨m, retained _ _ prev⟩
  | none =>
    cases hf : first c (stage c k) v with
    | none => simp [hf] at h
    | some r => exact ⟨⟨maximum (stage c k) r.premises + 1, some r⟩, by
      change tick c (stage c k) v = _
      simp [tick, prev, hf]⟩

/-- Each stored rank is the first round in which its head was reached. -/
theorem rank_attained (c : Program n α) {k : Nat} {v : Fin n} {m : Mark n α}
    (read : stage c k v = some m) : stage c m.rank v = some m := by
  induction k generalizing v m with
  | zero =>
    have eq : m.rank = 0 := Nat.eq_zero_of_le_zero (rank_bounded c read)
    simpa [eq] using read
  | succ k ih =>
    cases prior : stage c k v with
    | some prev =>
      have same := (retained c _ prior).symm.trans read
      cases same
      exact ih prior
    | none =>
      change tick c (stage c k) v = some m at read
      cases hf : first c (stage c k) v with
      | none => simp [tick, prior, hf] at read
      | some chosen =>
        simp [tick, prior, hf] at read
        subst m
        have readyNow := List.all_eq_true.mp (List.find?_some hf : ready _ chosen = true)
        let d := maximum (stage c k) chosen.premises
        have next : ready (stage c d) chosen = true := by
          apply List.all_eq_true.mpr
          intro p hp
          cases h : stage c k p with
          | none => simpa [present, h] using readyNow p hp
          | some pm =>
            have le : pm.rank ≤ d := by simpa [level, h, d] using below_maximum (stage c k) hp
            simp [present, persists c le (ih h)]
        obtain ⟨other, early⟩ := fires c (List.mem_of_find?_eq_some hf) next
        have oldRead : stage c (k+1) v = some ⟨d+1, some chosen⟩ := by
          change tick c (stage c k) v = _
          simp [tick, prior, hf, d]
        have late := persists c (rank_bounded c oldRead) early
        have eq := Option.some.inj (late.symm.trans oldRead)
        exact early.trans (congrArg some eq)

theorem before_rank (c : Program n α) {k j : Nat} {v : Fin n} {m : Mark n α}
    (read : stage c k v = some m) (early : j < m.rank) : stage c j v = none := by
  cases hj : stage c j v with
  | none => rfl
  | some other =>
    have later := persists c (Nat.le_trans (Nat.le_of_lt early) (rank_bounded c read)) hj
    have same := Option.some.inj (later.symm.trans read)
    subst other
    exact False.elim (Nat.not_le_of_lt early (rank_bounded c hj))

/-- The first eligible occurrence in the previous round wins every equal-rank tie.
An alternative that becomes ready later cannot replace the earlier proof. -/
theorem first_at_rank (c : Program n α) {k : Nat} {v : Fin n} {m : Mark n α} {r : Rule n α}
    (read : stage c k v = some m) (via : m.via = some r) :
    ∃ j, m.rank = j + 1 ∧ stage c j v = none ∧ first c (stage c j) v = some r := by
  obtain seed | ⟨_, _, _, rank, _⟩ := stage_valid c k v m read
  · obtain ⟨_, rfl⟩ := seed; contradiction
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show m.rank ≠ 0 by omega)
    have prev := before_rank c read (show j < m.rank by omega)
    have atRank := rank_attained c read
    rw [hj] at atRank
    change tick c (stage c j) v = some m at atRank
    cases hr : first c (stage c j) v with
    | none => simp [tick, prev, hr] at atRank
    | some chosen =>
      simp [tick, prev, hr] at atRank
      subst m
      cases via
      exact ⟨j, hj, prev, hr⟩

end MSTNF.Boolean.RankedSelection
