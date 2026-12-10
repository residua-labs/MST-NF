import MSTNF.Layers.Hyper.Hypergraph
namespace MSTNF.Boolean.SeedWithdrawal

open Round2 Round2.Hypergraph
variable {n : Nat}

/-- Represent the selected seeds as nullary rules at the existing repair boundary. -/
def program (rules : Graph n) (seeds : List (Fin n)) : Graph n :=
  rules ++ seeds.map (fun q => ⟨q, []⟩)

def fresh (rules : Graph n) (seeds : List (Fin n)) : BVec n :=
  closure (program rules seeds) empty

def survivors (old drops : List (Fin n)) : List (Fin n) :=
  old.filter (fun q => decide (q ∉ drops))

@[simp] theorem mem_survivors {old drops : List (Fin n)} {q : Fin n} :
    q ∈ survivors old drops ↔ q ∈ old ∧ q ∉ drops := by
  simp [survivors]

/-- For overdeletion only, each premise occurrence reaches its old-established head.
The actual repair below evaluates the original AND-rules. -/
def forwardArcs (rules : Graph n) (previous : BVec n) : Graph n :=
  (rules.filter (fun e => previous e.head)).flatMap
    (fun e => e.prem.map (fun p => ⟨e.head, [p]⟩))

def dirty (rules : Graph n) (previous : BVec n) (old drops : List (Fin n)) : BVec n :=
  closure (forwardArcs rules previous) (fun v => decide (v ∈ old ∧ v ∈ drops))

def clean (rules : Graph n) (previous : BVec n) (old drops : List (Fin n)) : BVec n :=
  fun v => !(dirty rules previous old drops v)

theorem seed_true (rules : Graph n) {seeds : List (Fin n)} {v : Fin n} (h : v ∈ seeds) :
    fresh rules seeds v = true := by
  apply (closure_closed (program rules seeds) empty).2 ⟨v, []⟩
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, h, rfl⟩)
  · simp

theorem dirty_seed (rules : Graph n) (previous : BVec n) {old drops : List (Fin n)} {v : Fin n}
    (h : v ∈ old) (lost : v ∈ drops) : dirty rules previous old drops v = true :=
  closure_base _ _ v (by simpa using And.intro h lost)

theorem dirty_step {rules : Graph n} {previous : BVec n} {old drops : List (Fin n)}
    {e : Edge n} (rule : e ∈ rules) (active : previous e.head = true) {p : Fin n}
    (prem : p ∈ e.prem) (hit : dirty rules previous old drops p = true) :
    dirty rules previous old drops e.head = true := by
  apply (closure_closed (forwardArcs rules previous) _).2 ⟨e.head, [p]⟩
  · apply List.mem_flatMap.mpr
    exact ⟨e, List.mem_filter.mpr ⟨rule, active⟩, List.mem_map.mpr ⟨p, prem, rfl⟩⟩
  · intro q h
    simpa only [List.mem_singleton.mp h] using hit

theorem dirty_established (rules : Graph n) (old drops : List (Fin n)) :
    Included (dirty rules (fresh rules old) old drops) (fresh rules old) := by
  apply naive_le_closed
  constructor
  · intro v h
    exact seed_true rules (of_decide_eq_true h).1
  · intro arc h _
    obtain ⟨e, hm, ha⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact (List.mem_filter.mp hm).2

private theorem retained_derives (rules : Graph n) (old drops : List (Fin n)) {v : Fin n}
    (derived : Derives (program rules old) empty v) :
    dirty rules (fresh rules old) old drops v = false →
      Derives (program rules (survivors old drops)) empty v := by
  induction derived with
  | base v impossible => cases impossible
  | edge e he prior ih =>
    intro unmarked
    have established := derives_in_closure _ _ _ (.edge e he prior)
    rcases List.mem_append.mp he with rule | seed
    · apply Derives.edge e (List.mem_append_left _ rule)
      intro p hp
      apply ih p hp
      cases marked : dirty rules (fresh rules old) old drops p with
      | false => rfl
      | true => exact Bool.noConfusion (unmarked.symm.trans (dirty_step rule established hp marked))
    · obtain ⟨q, wasSeed, rfl⟩ := List.mem_map.mp seed
      have keep : q ∉ drops := fun lost =>
        Bool.noConfusion (unmarked.symm.trans (dirty_seed rules _ wasSeed lost))
      apply Derives.edge ⟨q, []⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨q, mem_survivors.mpr ⟨wasSeed, keep⟩, rfl⟩)
      · simp

theorem retained_unchanged (rules : Graph n) (old drops : List (Fin n)) (v : Fin n)
    (kept : clean rules (fresh rules old) old drops v = true) :
    fresh rules old v = fresh rules (survivors old drops) v := by
  apply bool_ext
  constructor
  · intro h
    apply derives_in_closure
    exact retained_derives rules old drops ((membership_iff_derives _ _ v).mp h)
      (by simpa [clean] using kept)
  · apply closure_mono _ (empty_le empty) v
    intro e he
    rcases List.mem_append.mp he with rule | seed
    · exact List.mem_append_left _ rule
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp seed
      exact List.mem_append_right _ (List.mem_map.mpr ⟨q, (mem_survivors.mp hq).1, rfl⟩)

/-- The produced overdelete region contains every truth value lost by a
positive seed withdrawal. False positives are allowed: repair re-evaluates
the original AND-rules on that region. -/
theorem overdelete_complete (rules : Graph n) (old drops : List (Fin n))
    (v : Fin n) (was : fresh rules old v = true)
    (lost : fresh rules (survivors old drops) v = false) :
    dirty rules (fresh rules old) old drops v = true := by
  cases marked : dirty rules (fresh rules old) old drops v with
  | true => rfl
  | false =>
      have kept : clean rules (fresh rules old) old drops v = true := by
        simp [clean, marked]
      have same := retained_unchanged rules old drops v kept
      rw [was, lost] at same
      cases same

/-- Filter out heads certified unchanged by the withdrawal walk. -/
def dirtyGraph (cleanBits : BVec n) (rules : Graph n) : Graph n :=
  rules.filter (fun e => !cleanBits e.head)

def keptBase (cleanBits previous : BVec n) : BVec n :=
  fun v => cleanBits v && previous v

/-- Re-evaluate the dirty heads with the original AND-rule closure. -/
def repair (rules : Graph n) (cleanBits previous : BVec n) : BVec n :=
  closure (dirtyGraph cleanBits rules) (keptBase cleanBits previous)

theorem repair_sound (rules : Graph n) (cleanBits previous : BVec n)
    (keep : Included (keptBase cleanBits previous) (closure rules empty)) :
    Included (repair rules cleanBits previous) (closure rules empty) := by
  apply naive_le_closed
  constructor
  · exact keep
  · intro e he hp
    exact (closure_closed rules empty).2 e (List.mem_filter.mp he).1 hp

theorem repair_from_scratch (rules : Graph n) (cleanBits previous : BVec n)
    (unchanged : ∀ v, cleanBits v = true → previous v = closure rules empty v) :
    repair rules cleanBits previous = closure rules empty := by
  have keep : Included (keptBase cleanBits previous) (closure rules empty) := by
    intro v hv
    have parts : cleanBits v = true ∧ previous v = true := by
      simpa only [keptBase, Bool.and_eq_true] using hv
    rw [← unchanged v parts.1]
    exact parts.2
  have sound := repair_sound rules cleanBits previous keep
  apply included_antisymm sound
  apply naive_le_closed
  constructor
  · exact empty_le _
  · intro e he hp
    cases hc : cleanBits e.head with
    | false =>
      apply (closure_closed (dirtyGraph cleanBits rules) (keptBase cleanBits previous)).2 e
      · exact List.mem_filter.mpr ⟨he, by simp [hc]⟩
      · exact hp
    | true =>
      have full : closure rules empty e.head = true :=
        (closure_closed rules empty).2 e he (fun p hm => sound p (hp p hm))
      have cached : previous e.head = true := (unchanged e.head hc).trans full
      exact closure_base (dirtyGraph cleanBits rules) (keptBase cleanBits previous)
        e.head (by simp [keptBase, hc, cached])

/-- Positive seed withdrawal retains the engine-produced clean region. Call on
a previously validated materialization of this exact old view. -/
def withdraw (rules : Graph n) (previous : BVec n) (old drops : List (Fin n)) : BVec n :=
  repair (program rules (survivors old drops))
    (clean rules previous old drops) previous

theorem withdraw_equals_fresh (rules : Graph n) (old drops : List (Fin n)) (previous : BVec n)
    (valid : previous = fresh rules old) :
    withdraw rules previous old drops = fresh rules (survivors old drops) := by
  subst previous
  exact repair_from_scratch _ _ _ (retained_unchanged rules old drops)

end MSTNF.Boolean.SeedWithdrawal
