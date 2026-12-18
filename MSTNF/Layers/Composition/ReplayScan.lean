namespace MSTNF.Composition.KeyedMerge

def replayFilter (id : E → Q) (included : Q → Bool) (rows : List E) : List E :=
  rows.filter (fun row => !included (id row))

/-- The replay scan reads causal membership once per journal row and preserves
arrival order within the two outputs. -/
def scanReplay [Monad m] (readIncluded : Q → m Bool) :
    List (Q × P) → Array (Q × P) × Array Q → m (Array (Q × P) × Array Q)
  | [], acc => pure acc
  | row :: rows, (active, skipped) => do
    let already ← readIncluded row.1
    let next := if already then (active, skipped.push row.1) else (active.push row, skipped)
    scanReplay readIncluded rows next

/-- Cache states may change during replay. If each successful membership read
agrees with the pinned view, a successful scan refines its pure partition. -/
theorem scanReplay_refines_partition (readIncluded : Q → EStateM Error State Bool)
    (included : Q → Bool) {rows : List (Q × P)}
    (readSound : ∀ row ∈ rows, ∀ start finish value,
      readIncluded row.1 start = .ok value finish → value = included row.1)
    {acc result : Array (Q × P) × Array Q} {start finish : State}
    (success : scanReplay readIncluded rows acc start = .ok result finish) :
    result.1.toList = acc.1.toList ++ replayFilter Prod.fst included rows ∧
    result.2.toList = acc.2.toList ++ ((rows.filter fun row => included row.1).map Prod.fst) := by
  induction rows generalizing acc start with
  | nil =>
    change EStateM.Result.ok acc start = EStateM.Result.ok result finish at success
    cases success
    simp [replayFilter]
  | cons row rows ih =>
    obtain ⟨active, skipped⟩ := acc
    simp only [scanReplay, Bind.bind, EStateM.bind] at success
    cases read : readIncluded row.1 start with
    | error error state => simp [read] at success
    | ok value state =>
      have valueEq := readSound row (List.mem_cons_self ..) start state value read
      have tailSound : ∀ other ∈ rows, ∀ start finish value,
          readIncluded other.1 start = .ok value finish → value = included other.1 :=
        fun other mem => readSound other (List.mem_cons_of_mem row mem)
      rw [read, valueEq] at success
      cases decision : included row.1 with
      | false =>
        simp only [decision, Bool.false_eq_true, if_false] at success
        obtain ⟨a, s⟩ := ih tailSound success
        simp [replayFilter, decision, a, s, List.append_assoc]
      | true =>
        simp only [decision, if_true] at success
        obtain ⟨a, s⟩ := ih tailSound success
        simp [replayFilter, decision, a, s, List.append_assoc]

end MSTNF.Composition.KeyedMerge
