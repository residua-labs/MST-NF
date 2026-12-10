import MSTNF.Layers.Boolean.WeightedChecked
import MSTNF.Layers.Hyper.FiniteHeight
/-!
An executable finite representation of the proof-level provenance semiring.
The support list may contain repeated monomials in any order. Its meaning is
set membership, so stabilization compares supports in both directions rather
than comparing list bytes. Every operation below refines the one `Prov`
semiring in `Round2.Provenance`.
-/

namespace Round2.Layer2

open Round2.Hypergraph Round2.Weighted

/-- The proof-side monomial is a finite Boolean function. Equality is decided
by inspecting each of its `Fin k` coordinates, with no classical choice. -/
instance (k : Nat) : DecidableEq (ProvMono k) :=
  fun a b => decidable_of_iff (∀ i : Fin k, a i = b i)
    ⟨fun h => funext h, fun h i => congrFun h i⟩

abbrev ProvRows (k : Nat) := List (ProvMono k)

def rowsDenote (xs : ProvRows k) : Prov k := ⟨fun s => s ∈ xs⟩
def rowsZero (k : Nat) : ProvRows k := []
def rowsOne (k : Nat) : ProvRows k := [pEmpty k]
def rowsAdd (xs ys : ProvRows k) : ProvRows k := xs ++ ys
def rowsMul (xs ys : ProvRows k) : ProvRows k :=
  xs.flatMap (fun x => ys.map (pUnion x))

theorem rowsDenote_zero (k : Nat) : rowsDenote (rowsZero k) = pZero k := by
  apply prov_ext
  intro s
  simp [rowsDenote, rowsZero, pZero]

theorem rowsDenote_one (k : Nat) : rowsDenote (rowsOne k) = pOne k := by
  apply prov_ext
  intro s
  simp only [rowsDenote, rowsOne, List.mem_singleton, pOne]
  rfl

theorem rowsDenote_add (xs ys : ProvRows k) :
    rowsDenote (rowsAdd xs ys) = pAdd (rowsDenote xs) (rowsDenote ys) := by
  apply prov_ext
  intro s
  simp [rowsDenote, rowsAdd, pAdd]

theorem rowsDenote_mul (xs ys : ProvRows k) :
    rowsDenote (rowsMul xs ys) = pMul (rowsDenote xs) (rowsDenote ys) := by
  apply prov_ext
  intro s
  simp only [rowsDenote, rowsMul, pMul, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, y, hx, hy, hxy⟩
  · rintro ⟨x, y, hx, hy, hxy⟩
    exact ⟨x, hx, y, hy, hxy⟩

/-- A finite support comparison is insensitive to duplicate rows or order. -/
def rowsSame (xs ys : ProvRows k) : Bool :=
  decide (∀ s ∈ xs, s ∈ ys) && decide (∀ s ∈ ys, s ∈ xs)

theorem rowsSame_iff (xs ys : ProvRows k) :
    rowsSame xs ys = true ↔ rowsDenote xs = rowsDenote ys := by
  simp only [rowsSame, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hyx⟩
    apply prov_ext
    intro s
    exact ⟨hxy s, hyx s⟩
  · intro h
    constructor
    · intro s hs
      have hm := congrArg (fun p : Prov k => p.mem s) h
      change (s ∈ xs) = (s ∈ ys) at hm
      exact Eq.mp hm hs
    · intro s hs
      have hm := congrArg (fun p : Prov k => p.mem s) h.symm
      change (s ∈ ys) = (s ∈ xs) at hm
      exact Eq.mp hm hs

def rowsProduct (s : Fin n → ProvRows k) : List (Fin n) → ProvRows k
  | [] => rowsOne k
  | p :: ps => rowsMul (s p) (rowsProduct s ps)

def rowsContribution (E : List (Edge n × ProvRows k))
    (s : Fin n → ProvRows k) (v : Fin n) : ProvRows k :=
  match E with
  | [] => rowsZero k
  | (e, w) :: es =>
      rowsAdd (if e.head = v then rowsMul w (rowsProduct s e.prem)
        else rowsZero k) (rowsContribution es s v)

def rowsStep (E : List (Edge n × ProvRows k))
    (b s : Fin n → ProvRows k) : Fin n → ProvRows k :=
  fun v => rowsAdd (b v) (rowsContribution E s v)

/-- Reuse the same `iterate` recurrence as the ground semiring engine. The
row operators refine its provenance polynomial pointwise below. -/
def rowsNaive (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) : Nat → Fin n → ProvRows k :=
  iterate (rowsStep E b) (fun _ => rowsZero k)

def rowsWeights (E : List (Edge n × ProvRows k)) :
    List (Edge n × Prov k) :=
  E.map (fun ew => (ew.1, rowsDenote ew.2))

theorem rowsProduct_refines (s : Fin n → ProvRows k)
    (ps : List (Fin n)) :
    rowsDenote (rowsProduct s ps) =
      product (provenance k) (rowsDenote ∘ s) ps := by
  induction ps with
  | nil => exact rowsDenote_one k
  | cons p ps ih =>
      change rowsDenote (rowsMul (s p) (rowsProduct s ps)) =
        pMul (rowsDenote (s p))
          (product (provenance k) (rowsDenote ∘ s) ps)
      rw [rowsDenote_mul, ih]

theorem rowsContribution_refines (E : List (Edge n × ProvRows k))
    (s : Fin n → ProvRows k) (v : Fin n) :
    rowsDenote (rowsContribution E s v) =
      contribution (provenance k) (rowsWeights E)
        (rowsDenote ∘ s) v := by
  induction E with
  | nil => exact rowsDenote_zero k
  | cons ew es ih =>
      rcases ew with ⟨e, w⟩
      by_cases h : e.head = v
      · simp only [rowsContribution, rowsWeights, List.map_cons,
          contribution, h, if_pos, rowsDenote_add,
          rowsDenote_mul, rowsProduct_refines, ih]
        rfl
      · simp only [rowsContribution, rowsWeights, List.map_cons,
          contribution, h, if_neg, rowsDenote_add,
          rowsDenote_zero, ih]
        simp only [ite_false]
        rw [rowsDenote_zero]
        rfl

theorem rowsStep_refines (E : List (Edge n × ProvRows k))
    (b s : Fin n → ProvRows k) :
    rowsDenote ∘ rowsStep E b s =
      wStep (provenance k) (rowsWeights E)
        (rowsDenote ∘ b) (rowsDenote ∘ s) := by
  funext v
  exact (rowsDenote_add (b v) (rowsContribution E s v)).trans
    (congrArg (pAdd (rowsDenote (b v)))
      (rowsContribution_refines E s v))

theorem rowsNaive_refines (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds : Nat) :
    rowsDenote ∘ rowsNaive E b rounds =
      wNaive (provenance k) (rowsWeights E)
        (rowsDenote ∘ b) rounds := by
  induction rounds with
  | zero =>
      funext v
      exact rowsDenote_zero k
  | succ t ih =>
      change rowsDenote ∘ rowsStep E b (rowsNaive E b t) =
        wStep (provenance k) (rowsWeights E)
          (rowsDenote ∘ b)
          (wNaive (provenance k) (rowsWeights E)
            (rowsDenote ∘ b) t)
      rw [rowsStep_refines, ih]

/-- Evaluate the finite rows and certify one chosen round by exact semantic
support equality. No stability is inferred from a round budget. -/
def checkedProvenanceRound (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds : Nat) :
    Option (Fin n → ProvRows k) :=
  let x := rowsNaive E b rounds
  if ∀ i : Fin n, rowsSame (rowsStep E b x i) (x i) = true
  then some x else none

theorem checkedProvenanceRound_some_iff
    (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds : Nat)
    (answer : Fin n → ProvRows k) :
    checkedProvenanceRound E b rounds = some answer ↔
      answer = rowsNaive E b rounds ∧
      wStep (provenance k) (rowsWeights E)
        (rowsDenote ∘ b) (rowsDenote ∘ answer) =
        rowsDenote ∘ answer := by
  by_cases h : ∀ i : Fin n,
      rowsSame (rowsStep E b (rowsNaive E b rounds) i)
        (rowsNaive E b rounds i) = true
  · constructor
    · intro accepted
      have ha : rowsNaive E b rounds = answer := by
        simpa [checkedProvenanceRound, h] using accepted
      subst answer
      refine ⟨rfl, ?_⟩
      rw [← rowsStep_refines]
      funext i
      exact (rowsSame_iff _ _).mp (h i)
    · rintro ⟨ha, _⟩
      subst answer
      simp [checkedProvenanceRound, h]
  · constructor
    · intro accepted
      have bad : False := by
        simpa [checkedProvenanceRound, h] using accepted
      exact False.elim bad
    · rintro ⟨ha, stable⟩
      subst answer
      apply False.elim (h ?_)
      intro i
      apply (rowsSame_iff _ _).mpr
      exact (congrFun (rowsStep_refines E b (rowsNaive E b rounds)) i).trans
        (congrFun stable i)

/-- Rejection is exactly instability of this round in the proof-side
provenance semantics. Later rounds remain unconstrained. -/
theorem checkedProvenanceRound_none_iff
    (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds : Nat) :
    checkedProvenanceRound E b rounds = none ↔
      wStep (provenance k) (rowsWeights E) (rowsDenote ∘ b)
        (rowsDenote ∘ rowsNaive E b rounds) ≠
          rowsDenote ∘ rowsNaive E b rounds := by
  by_cases h : ∀ i : Fin n,
      rowsSame (rowsStep E b (rowsNaive E b rounds) i)
        (rowsNaive E b rounds i) = true
  · have stable : wStep (provenance k) (rowsWeights E)
        (rowsDenote ∘ b) (rowsDenote ∘ rowsNaive E b rounds) =
        rowsDenote ∘ rowsNaive E b rounds := by
      rw [← rowsStep_refines]
      funext i
      exact (rowsSame_iff _ _).mp (h i)
    simp [checkedProvenanceRound, h, stable]
  · constructor
    · intro _ stable
      apply h
      intro i
      apply (rowsSame_iff _ _).mpr
      exact (congrFun (rowsStep_refines E b (rowsNaive E b rounds)) i).trans
        (congrFun stable i)
    · intro _
      simp [checkedProvenanceRound, h]

/-- Two accepted rounds may have different raw lists, but they have exactly
the same provenance support at every node. -/
theorem checkedProvenanceRound_unique
    (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds₁ rounds₂ : Nat)
    (answer₁ answer₂ : Fin n → ProvRows k)
    (accepted₁ : checkedProvenanceRound E b rounds₁ = some answer₁)
    (accepted₂ : checkedProvenanceRound E b rounds₂ = some answer₂) :
    ∀ i : Fin n, rowsSame (answer₁ i) (answer₂ i) = true := by
  obtain ⟨ha₁, stable₁⟩ :=
    (checkedProvenanceRound_some_iff E b rounds₁ answer₁).mp accepted₁
  obtain ⟨ha₂, stable₂⟩ :=
    (checkedProvenanceRound_some_iff E b rounds₂ answer₂).mp accepted₂
  rw [ha₁, rowsNaive_refines] at stable₁
  rw [ha₂, rowsNaive_refines] at stable₂
  have unique := weighted_least_fixed_point_unique (provenance k)
    (rowsWeights E) (rowsDenote ∘ b) rounds₁ rounds₂ stable₁ stable₂
  have denoted : rowsDenote ∘ answer₁ = rowsDenote ∘ answer₂ := by
    calc
      rowsDenote ∘ answer₁ =
          wNaive (provenance k) (rowsWeights E) (rowsDenote ∘ b) rounds₁ := by
        rw [ha₁, rowsNaive_refines]
      _ = wNaive (provenance k) (rowsWeights E)
          (rowsDenote ∘ b) rounds₂ := unique
      _ = rowsDenote ∘ answer₂ := by
        rw [ha₂, rowsNaive_refines]
  intro i
  exact (rowsSame_iff (answer₁ i) (answer₂ i)).mpr (congrFun denoted i)

/-- An accepted finite representation denotes the least provenance fixed
point of the original Layer 2 polynomial over admitted weighted edges. -/
theorem checkedProvenanceRound_least
    (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) (rounds : Nat)
    (answer : Fin n → ProvRows k)
    (accepted : checkedProvenanceRound E b rounds = some answer) :
    wStep (provenance k) (rowsWeights E)
        (rowsDenote ∘ b) (rowsDenote ∘ answer) =
          rowsDenote ∘ answer ∧
      ∀ t, VLe (provenance k)
          (wStep (provenance k) (rowsWeights E) (rowsDenote ∘ b) t) t →
        VLe (provenance k) (rowsDenote ∘ answer) t := by
  obtain ⟨ha, stable⟩ :=
    (checkedProvenanceRound_some_iff E b rounds answer).mp accepted
  subst answer
  rw [rowsNaive_refines] at stable ⊢
  exact weighted_least_fixed_point (provenance k)
    (rowsWeights E) (rowsDenote ∘ b) rounds stable

private def monomials : (k : Nat) → List (ProvMono k)
  | 0 => [pEmpty 0]
  | k + 1 =>
    let rest := monomials k
    rest.map (fun t => Fin.cases false t) ++ rest.map (fun t => Fin.cases true t)

private theorem mem_monomials (m : ProvMono k) : m ∈ monomials k := by
  induction k with
  | zero =>
    have same : m = pEmpty 0 := by
      funext i
      exact Fin.elim0 i
    simp [monomials, same]
  | succ k ih =>
    let tail (i : Fin k) := m i.succ
    have split : Fin.cases (m 0) tail = m := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp [tail]
    simp only [monomials, List.mem_append, List.mem_map]
    cases head : m 0 with
    | false => exact Or.inl ⟨tail, ih tail, head ▸ split⟩
    | true => exact Or.inr ⟨tail, ih tail, head ▸ split⟩

private theorem monomials_length (k : Nat) : (monomials k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [monomials, ih, Nat.pow_succ, Nat.mul_two]

private def support (xs : ProvRows k) : ProvRows k :=
  (monomials k).filter (fun m => decide (m ∈ xs))

private theorem support_denotes (xs : ProvRows k) : rowsDenote (support xs) = rowsDenote xs := by
  apply prov_ext
  intro m
  simp [rowsDenote, support, mem_monomials m]

/-- The canonical finite presentation of a support, ordered by the fixed
    enumeration of monomials. -/
def canonicalRows (xs : ProvRows k) : ProvRows k := support xs

@[simp] theorem canonicalRows_denotes (xs : ProvRows k) :
    rowsDenote (canonicalRows xs) = rowsDenote xs :=
  support_denotes xs

theorem canonicalRows_of_same_denotation {xs ys : ProvRows k}
    (same : rowsDenote xs = rowsDenote ys) : canonicalRows xs = canonicalRows ys := by
  unfold canonicalRows support
  apply congrArg (fun keep : ProvMono k → Bool => (monomials k).filter keep)
  funext m
  apply Round2.Hypergraph.bool_ext
  simp only [decide_eq_true_eq]
  have membership : (m ∈ xs) = (m ∈ ys) := congrArg (fun p : Prov k => p.mem m) same
  rw [membership]

theorem canonicalRows_eq_iff {xs ys : ProvRows k} :
    canonicalRows xs = canonicalRows ys ↔ rowsDenote xs = rowsDenote ys := by
  constructor
  · intro same
    simpa only [canonicalRows_denotes] using congrArg rowsDenote same
  · exact canonicalRows_of_same_denotation

def canonicalProvenanceResult (result : Option (Fin n → ProvRows k)) :
    Option (Fin n → ProvRows k) :=
  result.map (fun answer => canonicalRows ∘ answer)

/-- Exact checked execution factors through the supports of the weights and
    seed. Canonicalizing the result makes semantic equality exact equality. -/
theorem canonicalProvenanceResult_congr
    {left right : List (Edge n × ProvRows k)} {b c : Fin n → ProvRows k}
    (rules : rowsWeights left = rowsWeights right) (seeds : rowsDenote ∘ b = rowsDenote ∘ c)
    (rounds : Nat) :
    canonicalProvenanceResult (checkedProvenanceRound left b rounds) =
      canonicalProvenanceResult (checkedProvenanceRound right c rounds) := by
  have iterate_eq : rowsDenote ∘ rowsNaive left b rounds =
      rowsDenote ∘ rowsNaive right c rounds := by
    rw [rowsNaive_refines, rowsNaive_refines, rules, seeds]
  cases checked : checkedProvenanceRound left b rounds with
  | none =>
    have unstable := (checkedProvenanceRound_none_iff left b rounds).mp checked
    rw [rules, seeds, iterate_eq] at unstable
    rw [(checkedProvenanceRound_none_iff right c rounds).mpr unstable]
  | some answer =>
    obtain ⟨answer_eq, stable⟩ := (checkedProvenanceRound_some_iff left b rounds answer).mp checked
    subst answer
    rw [rules, seeds, iterate_eq] at stable
    rw [(checkedProvenanceRound_some_iff right c rounds _).mpr ⟨rfl, stable⟩]
    apply congrArg some
    funext i
    exact canonicalRows_of_same_denotation (congrFun iterate_eq i)

private theorem support_sublist (xs ys : ProvRows k)
    (included : ∀ m ∈ xs, m ∈ ys) : List.Sublist (support xs) (support ys) := by
  apply List.sublist_filter_iff.mpr
  refine ⟨support xs, List.filter_sublist _, ?_⟩
  symm
  apply List.filter_eq_self.mpr
  intro m hm
  exact decide_eq_true (included m (of_decide_eq_true (List.mem_filter.mp hm).2))

/-- On n nodes with k finite tokens, every strict semantic round adds at
least one of the n * 2^k possible node/monomial memberships. -/
theorem provenance_rows_bound_fixed (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) :
    let rounds := n * 2 ^ k
    wStep (provenance k) (rowsWeights E) (rowsDenote ∘ b)
      (wNaive (provenance k) (rowsWeights E) (rowsDenote ∘ b) rounds) =
      wNaive (provenance k) (rowsWeights E) (rowsDenote ∘ b) rounds := by
  let state := wNaive (provenance k) (rowsWeights E) (rowsDenote ∘ b)
  let rows := rowsNaive E b
  let sizes (t : Nat) (i : Fin n) : Fin (2 ^ k + 1) :=
    ⟨(support (rows t i)).length, by
      apply Nat.lt_succ_of_le
      rw [← monomials_length k]
      exact (List.filter_sublist (monomials k)).length_le⟩
  have sub (t : Nat) (i : Fin n) :
      List.Sublist (support (rows t i)) (support (rows (t + 1) i)) := by
    have asc := wNaive_ascending (provenance k) (rowsWeights E) (rowsDenote ∘ b) t
    rw [← rowsNaive_refines E b t, ← rowsNaive_refines E b (t + 1)] at asc
    exact support_sublist _ _ (asc i)
  have sizesAsc (t : Nat) : VecLE (sizes t) (sizes (t + 1)) := fun i => (sub t i).length_le
  have progress (t : Nat) (hne : sizes (t + 1) ≠ sizes t) :
      sumRank n (sizes t) < sumRank n (sizes (t + 1)) := by
    have le := sumRank_mono (sizesAsc t)
    have ne : sumRank n (sizes t) ≠ sumRank n (sizes (t + 1)) :=
      fun eq => hne (sumRank_equal (sizesAsc t) eq).symm
    omega
  letI : DecidableEq (FVector n (2 ^ k)) := fun x y =>
    decidable_of_iff (∀ i, x i = y i) ⟨funext, congrFun⟩
  obtain ⟨t, ht, sameSizes⟩ := chain_rank_stabilizes sizes (sumRank n) (n * 2 ^ k)
    (fun s => sumRank_bound (sizes s)) progress
  have stable : state (t + 1) = state t := by
    change wNaive _ _ _ (t + 1) = wNaive _ _ _ t
    rw [← rowsNaive_refines E b (t + 1), ← rowsNaive_refines E b t]
    funext i
    have lengthEq : (support (rows t i)).length = (support (rows (t + 1) i)).length :=
      congrArg Fin.val (congrFun sameSizes i).symm
    have sameSupport := (sub t i).eq_of_length lengthEq
    exact (support_denotes _).symm.trans
      ((congrArg rowsDenote sameSupport.symm).trans (support_denotes _))
  change state (n * 2 ^ k + 1) = state (n * 2 ^ k)
  exact (Round2.stable_after _ _ _ _ stable (Nat.le_trans ht (Nat.le_succ _))).trans
    (Round2.stable_after _ _ _ _ stable ht).symm

theorem checkedProvenanceRound_bound (E : List (Edge n × ProvRows k))
    (b : Fin n → ProvRows k) :
    checkedProvenanceRound E b (n * 2 ^ k) = some (rowsNaive E b (n * 2 ^ k)) := by
  apply (checkedProvenanceRound_some_iff E b _ _).mpr
  refine ⟨rfl, ?_⟩
  rw [rowsNaive_refines]
  exact provenance_rows_bound_fixed E b

/-- Duplicates are deliberately ignored by the semantic check. -/
example : rowsSame [pEmpty 1, pEmpty 1] [pEmpty 1] = true := by decide

/-- A provenance self-loop whose only support is the empty monomial is
stable after the base fact appears, even though rows accumulate duplicates. -/
example :
    (checkedProvenanceRound
      ([(⟨0, [0]⟩, rowsOne 1)] : List (Edge 1 × ProvRows 1))
      (fun _ => rowsOne 1) 3).isSome = true := by decide

/-- The base fact is not present at round zero, so that chosen round is
correctly rejected before it reaches the fixed point. -/
example :
    (checkedProvenanceRound ([] : List (Edge 1 × ProvRows 1))
      (fun _ => rowsOne 1) 0).isNone = true := by decide

end Round2.Layer2
