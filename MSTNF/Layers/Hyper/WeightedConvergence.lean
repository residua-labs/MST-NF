import MSTNF.Layers.Hyper.Semiring
namespace Round2.Weighted

open Round2.Hypergraph

private theorem product_eq_of_ports (R : OrderedSemiring A) (x y : Fin n → A)
    (ports : List (Fin n)) (agree : ∀ p ∈ ports, x p = y p) :
    product R x ports = product R y ports := by
  induction ports with
  | nil => rfl
  | cons p rest ih =>
    simp only [product]
    rw [agree p (List.mem_cons_self ..), ih (fun q hq => agree q (List.mem_cons_of_mem _ hq))]

private theorem contribution_eq_of_head_ports (R : OrderedSemiring A)
    (E : List (Edge n × A)) (x y : Fin n → A) (v : Fin n)
    (agree : ∀ ew ∈ E, ew.1.head = v → ∀ p ∈ ew.1.prem, x p = y p) :
    contribution R E x v = contribution R E y v := by
  induction E with
  | nil => rfl
  | cons ew rest ih =>
    obtain ⟨e, w⟩ := ew
    simp only [contribution]
    rw [ih (fun ew hm => agree ew (List.mem_cons_of_mem _ hm))]
    by_cases head : e.head = v
    · simp only [head, if_true]
      rw [product_eq_of_ports R x y e.prem (agree (e, w) (List.mem_cons_self ..) head)]
    · simp [head]

/-- Induct on depth to certify the original polynomial iteration. Each premise
port is required to precede the head, including ports of repeated premises. -/
theorem weighted_dag_fixed (R : OrderedSemiring A) (E : List (Edge n × A))
    (b : Fin n → A) (rank : Fin n → Nat) (rounds : Nat)
    (beforeHead : ∀ ew ∈ E, ∀ p ∈ ew.1.prem, rank p < rank ew.1.head)
    (bounded : ∀ v, rank v < rounds) :
    wStep R E b (wNaive R E b rounds) = wNaive R E b rounds := by
  have settled : ∀ k v, rank v < k →
      wNaive R E b (k + 1) v = wNaive R E b k v := by
    intro k
    induction k with
    | zero =>
      intro v h
      exact False.elim (Nat.not_lt_zero _ h)
    | succ k ih =>
      intro v hv
      change R.add (b v) (contribution R E (wNaive R E b (k + 1)) v) =
        R.add (b v) (contribution R E (wNaive R E b k) v)
      apply congrArg (R.add (b v))
      apply contribution_eq_of_head_ports
      intro ew hem hhead p hp
      have earlier := beforeHead ew hem p hp
      rw [hhead] at earlier
      exact ih p (by omega)
  funext v
  exact settled rounds v (bounded v)

private theorem vector_improvement_wellFounded (R : OrderedSemiring A)
    [DecidableEq A]
    (scalar : WellFounded (fun next prior : A => R.le prior next ∧ next ≠ prior)) :
    WellFounded (fun next prior : Fin n → A => VLe R prior next ∧ next ≠ prior) := by
  induction n with
  | zero =>
    refine ⟨fun prior => Acc.intro _ (fun next h => False.elim (h.2 ?_))⟩
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let first : WellFoundedRelation A := ⟨_, scalar⟩
    let rest : WellFoundedRelation (Fin n → A) := ⟨_, ih⟩
    let splitVector (x : Fin (n + 1) → A) := (x 0, fun i : Fin n => x i.succ)
    apply Subrelation.wf ?_ (InvImage.wf splitVector (Prod.lex first rest).wf)
    intro next prior improved
    change Prod.Lex first.rel rest.rel (splitVector next) (splitVector prior)
    apply Prod.lex_def.mpr
    by_cases sameHead : next 0 = prior 0
    · refine Or.inr ⟨sameHead, (fun i => improved.1 i.succ), ?_⟩
      intro sameRest
      apply improved.2
      funext i
      exact Fin.cases sameHead (fun j => congrFun sameRest j) i
    · exact Or.inl ⟨improved.1 0, sameHead⟩

private theorem minplus_improvement_wellFounded :
    WellFounded (fun next prior => mnLe prior next ∧ next ≠ prior) := by
  let improves (next prior : Option Nat) := mnLe prior next ∧ next ≠ prior
  change WellFounded improves
  have finite (cost : Nat) : Acc improves (some cost) := by
    induction cost using Nat.strongRecOn with
    | ind cost ih =>
      apply Acc.intro
      intro next better
      cases next with
      | none => exact False.elim better.1
      | some next =>
        apply ih next
        exact Nat.lt_of_le_of_ne better.1 (fun eq => better.2 (congrArg some eq))
  refine ⟨fun prior => ?_⟩
  cases prior with
  | some cost => exact finite cost
  | none =>
    apply Acc.intro
    intro next better
    cases next with
    | none => exact False.elim (better.2 rfl)
    | some cost => exact finite cost

/-- Finite ground graphs over nonnegative min-plus converge, including with
zero-cost cycles. After discovering a finite cost at a cell, each strict
improvement there decreases a natural number. -/
theorem minplus_eventually_fixed (E : List (Edge n × Option Nat))
    (b : Fin n → Option Nat) :
    ∃ rounds, wStep minPlus E b (wNaive minPlus E b rounds) = wNaive minPlus E b rounds := by
  letI : DecidableEq (Fin n → Option Nat) := fun x y =>
    decidable_of_iff (∀ i, x i = y i) ⟨funext, congrFun⟩
  have wf := vector_improvement_wellFounded (n := n) minPlus minplus_improvement_wellFounded
  let reaches (state : Fin n → Option Nat) :=
    ∀ k, wNaive minPlus E b k = state →
      ∃ rounds, wStep minPlus E b (wNaive minPlus E b rounds) = wNaive minPlus E b rounds
  have reachFrom (state : Fin n → Option Nat) : reaches state := by
    refine wf.induction (C := reaches) state ?_
    intro current ih k eqCurrent
    by_cases same : wNaive minPlus E b (k + 1) = current
    · exact ⟨k, same.trans eqCurrent.symm⟩
    · have le := wNaive_ascending minPlus E b k
      rw [eqCurrent] at le
      exact ih _ ⟨le, same⟩ (k + 1) rfl
  exact reachFrom _ 0 rfl

end Round2.Weighted
