import MSTNF.Layers.Hyper.Authority

/-! HYPER-7. Fair schedules, min-id witnesses, admission only by a passing check.
The edge id in this model is the index in the pinned graph list. A round's
witness is that minimum, so two evaluation orders that both cover the firing
set emit the same ids. closure_claim = 0. -/
namespace Round2.Hypergraph
open Round2

/-- Fire one edge. A foreign edge, or one whose premises are not all true,
changes nothing. -/
def fire (E : Graph n) (s : BVec n) (e : Edge n) : BVec n :=
  if decide (e ∈ E) && enabled s e then mark s e.head else s

def runSched (E : Graph n) (s : BVec n) : List (Edge n) → BVec n
  | [] => s
  | e :: es => runSched E (fire E s e) es

/-- Fair: the run, which fires an edge only when it is enabled, has reached
a saturated state. Stopping earlier leaves an enabled edge whose head is
still false. Every such run is the closure, so the order does not matter. -/
def Fair (E : Graph n) (b : BVec n) (sched : List (Edge n)) : Prop :=
  Saturated E b (runSched E b sched)

theorem fire_infl (E : Graph n) (s : BVec n) (e : Edge n) : Included s (fire E s e) := by
  intro v hv
  by_cases h : (decide (e ∈ E) && enabled s e) = true
  · simp [fire, h, mark, hv]
  · simp [fire, h, hv]

theorem run_infl (E : Graph n) (s : BVec n) (sched : List (Edge n)) :
    Included s (runSched E s sched) := by
  induction sched generalizing s with
  | nil => exact included_refl s
  | cons e es ih => exact included_trans (fire_infl E s e) (ih (fire E s e))

theorem fire_le_closure (E : Graph n) (b s : BVec n) (e : Edge n)
    (hs : Included s (closure E b)) : Included (fire E s e) (closure E b) := by
  intro v hv
  by_cases hfire : (decide (e ∈ E) && enabled s e) = true
  · rw [Bool.and_eq_true] at hfire
    have hem : e ∈ E := of_decide_eq_true hfire.1
    have hen : enabled s e = true := hfire.2
    have hv' : fire E s e v = mark s e.head v := by simp [fire, hfire]
    rw [hv'] at hv
    have split : s v = true ∨ v = e.head := by simpa [mark, Bool.or_eq_true] using hv
    rcases split with hv | rfl
    · exact hs v hv
    · exact (closure_closed E b).2 e hem
        (fun p hp => hs p ((enabled_iff s e).mp hen p hp))
  · have hv' : fire E s e v = s v := by simp [fire, hfire]
    rw [hv'] at hv
    exact hs v hv

theorem run_le_aux (E : Graph n) (b s : BVec n) (hs : Included s (closure E b))
    (sched : List (Edge n)) : Included (runSched E s sched) (closure E b) := by
  induction sched generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (fire E s e) (fire_le_closure E b s e hs)

theorem run_le_closure (E : Graph n) (b : BVec n) (sched : List (Edge n)) :
    Included (runSched E b sched) (closure E b) :=
  run_le_aux E b b (closure_base E b) sched

theorem schedule_independence (E : Graph n) (b : BVec n) (sched : List (Edge n))
    (fair : Fair E b sched) : runSched E b sched = closure E b := by
  apply included_antisymm
  · exact run_le_closure E b sched
  · exact naive_le_closed E b (runSched E b sched) fair n

/-- `f i` means graph index `i` is an edge enabled for this head in this round. -/
def scan (f : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | i :: rest =>
    match scan f rest with
    | none => if f i then some i else none
    | some m => if f i then (if i ≤ m then some i else some m) else some m

theorem scan_none_mem (f : Nat → Bool) :
    ∀ xs, scan f xs = none → ∀ i ∈ xs, f i = false
  | [], _, _, hi => nomatch hi
  | x :: xs, h, i, hi => by
      unfold scan at h
      cases htail : scan f xs with
      | none =>
          cases hfx : f x with
          | true => simp [htail, hfx] at h
          | false =>
              simp [htail, hfx] at h
              rcases List.mem_cons.mp hi with rfl | hi
              · exact hfx
              · exact scan_none_mem f xs htail i hi
      | some m =>
          cases hfx : f x with
          | true =>
              by_cases hle : x ≤ m
              · simp [htail, hfx, if_pos hle] at h
              · simp [htail, hfx, if_neg hle] at h
          | false => simp [htail, hfx] at h

theorem scan_some_mem (f : Nat → Bool) :
    ∀ xs m, scan f xs = some m →
      m ∈ xs ∧ f m = true ∧ ∀ i ∈ xs, f i = true → m ≤ i
  | [], m, h => by simp [scan] at h
  | x :: xs, m, h => by
      unfold scan at h
      cases htail : scan f xs with
      | none =>
          cases hfx : f x with
          | false => simp [htail, hfx] at h
          | true =>
              simp [htail, hfx] at h
              subst m
              refine ⟨List.mem_cons_self _ _, hfx, ?_⟩
              intro i hi hf
              rcases List.mem_cons.mp hi with rfl | hi
              · exact Nat.le_refl _
              · have hz := scan_none_mem f xs htail i hi
                simp [hf] at hz
      | some t =>
          have ih := scan_some_mem f xs t htail
          cases hfx : f x with
          | false =>
              simp [htail, hfx] at h
              subst m
              refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
              intro i hi hf
              rcases List.mem_cons.mp hi with rfl | hi
              · simp [hfx] at hf
              · exact ih.2.2 i hi hf
          | true =>
              by_cases hle : x ≤ t
              · simp [htail, hfx, if_pos hle] at h
                subst m
                refine ⟨List.mem_cons_self _ _, hfx, ?_⟩
                intro i hi hf
                rcases List.mem_cons.mp hi with rfl | hi
                · exact Nat.le_refl _
                · exact Nat.le_trans hle (ih.2.2 i hi hf)
              · simp [htail, hfx, if_neg hle] at h
                subst m
                refine ⟨List.mem_cons_of_mem _ ih.1, ih.2.1, ?_⟩
                intro i hi hf
                rcases List.mem_cons.mp hi with rfl | hi
                · exact Nat.le_of_not_le hle
                · exact ih.2.2 i hi hf

theorem scan_none_all (f : Nat → Bool) (xs : List Nat)
    (cover : ∀ i, f i = true → i ∈ xs) (h : scan f xs = none) : ∀ i, f i = false := by
  intro i
  cases hf : f i with
  | false => rfl
  | true =>
      have hz := scan_none_mem f xs h i (cover i hf)
      simp [hf] at hz

theorem scan_some_all (f : Nat → Bool) (xs : List Nat)
    (cover : ∀ i, f i = true → i ∈ xs) (m : Nat) (h : scan f xs = some m) :
    f m = true ∧ ∀ i, f i = true → m ≤ i := by
  obtain ⟨_, hf, hall⟩ := scan_some_mem f xs m h
  exact ⟨hf, fun i hi => hall i (cover i hi) hi⟩

theorem scan_agree (f : Nat → Bool) (xs ys : List Nat)
    (hx : ∀ i, f i = true → i ∈ xs) (hy : ∀ i, f i = true → i ∈ ys) :
    scan f xs = scan f ys := by
  cases hxs : scan f xs with
  | none =>
      have hall := scan_none_all f xs hx hxs
      cases hys : scan f ys with
      | none => rfl
      | some m =>
          have hm := scan_some_all f ys hy m hys
          simp [hall m] at hm
  | some m =>
      have hm := scan_some_all f xs hx m hxs
      cases hys : scan f ys with
      | none =>
          have hall := scan_none_all f ys hy hys
          simp [hall m] at hm
      | some k =>
          have hk := scan_some_all f ys hy k hys
          have hkm : k ≤ m := hk.2 m hm.1
          have hmk : m ≤ k := hm.2 k hk.1
          have : m = k := Nat.le_antisymm hmk hkm
          simp [hys, hxs, this]

/-- An edge index fires for `v` when that slot is an edge headed at `v`
whose premises are true in this round's state. Indices past the list do not. -/
def fires (E : Graph n) (s : BVec n) (v : Fin n) (i : Nat) : Bool :=
  match E.get? i with
  | some e => decide (e.head = v) && enabled s e
  | none => false

theorem fires_short (E : Graph n) (s : BVec n) (v : Fin n) {i : Nat}
    (h : E.length ≤ i) : fires E s v i = false := by
  unfold fires
  rw [List.get?_eq_none.mpr h]

theorem fires_covered (E : Graph n) (s : BVec n) (v : Fin n) :
    ∀ i, fires E s v i = true → i ∈ List.range E.length := by
  intro i hi
  cases hlt : decide (i < E.length) with
  | true => exact List.mem_range.mpr (of_decide_eq_true hlt)
  | false =>
      have hz := fires_short E s v (Nat.le_of_not_lt (of_decide_eq_false hlt))
      simp [hi] at hz

/-- Within one round the witness is the smallest firing edge id. -/
theorem witness_is_min (E : Graph n) (s : BVec n) (v : Fin n) (i : Nat)
    (h : scan (fires E s v) (List.range E.length) = some i) :
    fires E s v i = true ∧ ∀ j, fires E s v j = true → i ≤ j :=
  scan_some_all (fires E s v) (List.range E.length) (fires_covered E s v) i h

/-- One round's derive output: the witness id of every node.
Any two evaluation orders that both include every firing id agree. -/
def roundBytes (E : Graph n) (s : BVec n) (order : List Nat) : Fin n → Option Nat :=
  fun v => scan (fires E s v) order

theorem derive_bytes_independent (E : Graph n) (s : BVec n) (o1 o2 : List Nat)
    (c1 : ∀ v i, fires E s v i = true → i ∈ o1)
    (c2 : ∀ v i, fires E s v i = true → i ∈ o2) :
    roundBytes E s o1 = roundBytes E s o2 := by
  funext v
  exact scan_agree (fires E s v) o1 o2 (c1 v) (c2 v)

/-- Candidates are a kind. Admitted facts are the other kind. -/
inductive FactKind where
  | candidate
  | admitted
  deriving DecidableEq, Repr

inductive Act (n : Nat) where
  | search (c : Fin n)
  | closure
  | cache
  | commit (cert : List (Edge n)) (v : Fin n)

/-- Search may record a candidate. Closure and cache compute or store.
Only `commit` can change `admitted`, and only when the check passes and
every premise is the admitted kind. -/
structure Mach (n : Nat) where
  kind : Fin n → FactKind
  admitted : BVec n

def Mach.start (n : Nat) : Mach n where
  kind := fun _ => .admitted
  admitted := empty

def premisesOk (m : Mach n) (cert : List (Edge n)) : Bool :=
  cert.all fun e => e.prem.all fun p => decide (m.kind p = .admitted)

def commitOk (m : Mach n) (E : Graph n) (b : BVec n)
    (cert : List (Edge n)) (v : Fin n) : Bool :=
  premisesOk m cert && check E b cert v

def apply (E : Graph n) (b : BVec n) (m : Mach n) : Act n → Mach n
  | .search c => { m with kind := fun v => if v = c then .candidate else m.kind v }
  | .closure => m
  | .cache => m
  | .commit cert v =>
      if commitOk m E b cert v then { m with admitted := mark m.admitted v } else m

def exec (E : Graph n) (b : BVec n) (m : Mach n) : List (Act n) → Mach n
  | [] => m
  | a :: as => exec E b (apply E b m a) as

theorem search_keeps_admitted (E : Graph n) (b : BVec n) (m : Mach n) (c : Fin n) :
    (apply E b m (.search c)).admitted = m.admitted := rfl

theorem closure_keeps_admitted (E : Graph n) (b : BVec n) (m : Mach n) :
    (apply E b m .closure).admitted = m.admitted := rfl

theorem cache_keeps_admitted (E : Graph n) (b : BVec n) (m : Mach n) :
    (apply E b m .cache).admitted = m.admitted := rfl

/-- A fact is in the admitted set only because some commit carried a
passing check. Search, closure and cache do not write it. -/
def FromCheck (E : Graph n) (b s : BVec n) : Prop :=
  ∀ v, s v = true → ∃ cert, check E b cert v = true

theorem commitOk_check (m : Mach n) (E : Graph n) (b : BVec n)
    (cert : List (Edge n)) (v : Fin n) (h : commitOk m E b cert v = true) :
    check E b cert v = true := by
  unfold commitOk at h
  rw [Bool.and_eq_true] at h
  exact h.2

theorem fromCheck_mark (E : Graph n) (b s : BVec n) (v : Fin n)
    (cert : List (Edge n)) (hs : FromCheck E b s) (hc : check E b cert v = true) :
    FromCheck E b (mark s v) := by
  intro w hw
  have split : s w = true ∨ w = v := by simpa [mark, Bool.or_eq_true] using hw
  rcases split with hw | rfl
  · exact hs w hw
  · exact ⟨cert, hc⟩

theorem apply_fromCheck (E : Graph n) (b : BVec n) (m : Mach n) (a : Act n)
    (h : FromCheck E b m.admitted) : FromCheck E b (apply E b m a).admitted := by
  cases a with
  | search c =>
      rw [search_keeps_admitted]
      exact h
  | closure =>
      rw [closure_keeps_admitted]
      exact h
  | cache =>
      rw [cache_keeps_admitted]
      exact h
  | commit cert v =>
      simp only [apply]
      split
      next hok =>
        exact fromCheck_mark E b m.admitted v cert h (commitOk_check m E b cert v hok)
      next => exact h

theorem exec_fromCheck (E : Graph n) (b : BVec n) (m : Mach n)
    (h : FromCheck E b m.admitted) (acts : List (Act n)) :
    FromCheck E b (exec E b m acts).admitted := by
  induction acts generalizing m with
  | nil => exact h
  | cons a as ih => exact ih (apply E b m a) (apply_fromCheck E b m a h)

theorem start_fromCheck (E : Graph n) (b : BVec n) :
    FromCheck E b (Mach.start n).admitted := by
  intro v hv
  simp [Mach.start, empty] at hv

/-- Every admitted entry has a passing certificate and original admission. -/
theorem admission_only_via_check (G : Round2.Authority.CheckedGraph n Rep)
    (b admissible : BVec n)
    (representativeAdmitted : ∀ v r, G.sigma v = some r → admissible v = true)
    (seeds : ∀ v, b v = true → admissible v = true)
    (acts : List (Act n)) (v : Fin n)
    (h : (exec G.edges b (Mach.start n) acts).admitted v = true) :
    admissible v = true := by
  obtain ⟨cert, hc⟩ :=
    exec_fromCheck G.edges b (Mach.start n) (start_fromCheck G.edges b) acts v h
  exact Round2.Authority.certificate_original_admission G b admissible
    representativeAdmitted seeds cert v hc

/-- Node 0 is searched into the candidate kind. The edge `1 ← [0]` would
pass `check` against a base that contains 0, and the commit still refuses. -/
def mutantEdge : Edge 2 := ⟨1, [0]⟩
def mutantBase : BVec 2 := fun v => decide (v = 0)
def mutantGraph : Graph 2 := [mutantEdge]

def mutantMach : Mach 2 :=
  apply mutantGraph mutantBase (Mach.start 2) (.search 0)

theorem mutant_candidate_premise_refused :
    check mutantGraph mutantBase [mutantEdge] 1 = true ∧
    commitOk mutantMach mutantGraph mutantBase [mutantEdge] 1 = false ∧
    (apply mutantGraph mutantBase mutantMach (.commit [mutantEdge] 1)).admitted 1 = false := by
  decide

#print axioms fire_le_closure
#print axioms run_le_closure
#print axioms schedule_independence
#print axioms closure_keeps_admitted
#print axioms admission_only_via_check
#print axioms mutant_candidate_premise_refused

end Round2.Hypergraph
