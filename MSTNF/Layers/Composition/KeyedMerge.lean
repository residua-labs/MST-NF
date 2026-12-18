import Init.Data.List.Perm
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import MSTNF.Layers.Composition.ReplayScan

/-! Per-key agreement for maximal edits. The journal selects maximal edits and
supplies the order for newly inserted keys. A disagreement preserves the
pinned value and its conflict status travels independently of other keys. -/
namespace MSTNF.Composition.KeyedMerge

inductive Agreement (Value : Type u) where
  | untouched
  | agrees (after : Value)
  | conflict
  deriving DecidableEq, Repr

namespace Agreement

def join [DecidableEq V] : Agreement V → Agreement V → Agreement V
  | .untouched, other => other
  | other, .untouched => other
  | .agrees a, .agrees b => if a = b then .agrees a else .conflict
  | _, _ => .conflict

@[simp] theorem untouched_join [DecidableEq V] (a : Agreement V) :
    join .untouched a = a := by cases a <;> rfl

@[simp] theorem join_untouched [DecidableEq V] (a : Agreement V) :
    join a .untouched = a := by cases a <;> rfl

theorem join_comm [DecidableEq V] (x y : Agreement V) : join x y = join y x := by
  cases x <;> cases y <;> try rfl
  case agrees.agrees a b =>
    by_cases eq : a = b
    · subst b; rfl
    · simp [join, eq, Ne.symm eq]

theorem join_assoc [DecidableEq V] (a b c : Agreement V) :
    join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> simp [join]
  case agrees.agrees.agrees a b c =>
    by_cases ab : a = b
    · subst b; by_cases ac : a = c <;> simp [join, ac]
    · by_cases bc : b = c <;> simp_all [join]
  case agrees.agrees.untouched a b =>
    by_cases equal : a = b <;> simp [equal, join]
  case agrees.agrees.conflict a b =>
    by_cases equal : a = b <;> simp [equal, join]
  case conflict.agrees.agrees a b =>
    by_cases equal : a = b <;> simp [equal, join]

@[simp] theorem join_idem [DecidableEq V] (x : Agreement V) : join x x = x := by
  cases x <;> simp [join]

end Agreement

def joinBatch [DecidableEq V] (writes : List (Agreement V)) : Agreement V :=
  writes.foldr Agreement.join .untouched

theorem joinBatch_append [DecidableEq V] (xs ys : List (Agreement V)) :
    joinBatch (xs ++ ys) = Agreement.join (joinBatch xs) (joinBatch ys) := by
  induction xs with
  | nil => simp [joinBatch]
  | cons x xs ih =>
    change Agreement.join x (joinBatch (xs ++ ys)) =
      Agreement.join (Agreement.join x (joinBatch xs)) (joinBatch ys)
    rw [ih, Agreement.join_assoc]

theorem foldAgreement_eq_of_perm [DecidableEq V] {xs ys : List (Agreement V)}
    (perm : xs.Perm ys) : joinBatch xs = joinBatch ys := by
  unfold joinBatch
  exact perm.foldr_eq' (f := Agreement.join) (by
    intro x _ y _ rest
    rw [← Agreement.join_assoc, ← Agreement.join_assoc, Agreement.join_comm x y]) .untouched

theorem joinBatch_replay [DecidableEq V] (xs : List (Agreement V)) :
    joinBatch (xs ++ xs) = joinBatch xs := by
  rw [joinBatch_append, Agreement.join_idem]

/-- `none` is a proposed deletion, distinct from an untouched key. -/
structure Write (Key : Type u) (Value : Type v) where
  key : Key
  after : Option Value

def agreementAt [DecidableEq K] [DecidableEq V] (key : K) (edits : List (Write K V)) :
    Agreement (Option V) :=
  joinBatch ((edits.filter (fun edit => decide (edit.key = key))).map
    (fun edit => .agrees edit.after))

structure Cell (V : Type u) where
  value : Option V
  conflict : Bool
  deriving Repr, DecidableEq

def reduceKey [DecidableEq K] [DecidableEq V] (key : K) (base : Cell V)
    (edits : List (Write K V)) : Cell V :=
  match agreementAt key edits with
  | .untouched => base
  | .agrees after => ⟨after, false⟩
  | .conflict => ⟨base.value, true⟩

theorem reduceKeyPure_eq_of_perm [DecidableEq K] [DecidableEq V]
    (key : K) (base : Cell V) {xs ys : List (Write K V)} (perm : xs.Perm ys) :
    reduceKey key base xs = reduceKey key base ys := by
  unfold reduceKey agreementAt
  rw [foldAgreement_eq_of_perm ((perm.filter _).map _)]

section Replay

theorem replayFilter_active_perm (id : E → Q) (included : Q → Bool)
    {xs ys : List E} (perm : xs.Perm ys) :
    (replayFilter id included xs).Perm (replayFilter id included ys) :=
  perm.filter _

theorem replayFilter_active_independent_of_input (id : E → Q) (included : Q → Bool)
    (rows : List E) (independent : E → E → Prop)
    (h : ∀ a ∈ rows, ∀ b ∈ rows, id a ≠ id b → independent a b) :
    ∀ a ∈ replayFilter id included rows, ∀ b ∈ replayFilter id included rows,
      id a ≠ id b → independent a b := by
  intro a ha b hb different
  exact h a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 different

/-- Equal journal IDs identify the same payload. Projection omits execution
metadata that the merge does not observe. -/
def QConsistent (id : E → Q) (payload : E → P) (rows : List E) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, id a = id b → payload a = payload b

def payloadAt [DecidableEq Q] (id : E → Q) (payload : E → P) (q : Q)
    (rows : List E) : Option P :=
  (rows.find? fun row => decide (id row = q)).map payload

theorem payloadAt_eq_of_inputPerm_qConsistent [DecidableEq Q] (id : E → Q)
    (payload : E → P) (q : Q) {xs ys : List E} (perm : xs.Perm ys)
    (consistent : QConsistent id payload xs) :
    payloadAt id payload q xs = payloadAt id payload q ys := by
  unfold payloadAt
  cases x : xs.find? (fun row => decide (id row = q)) with
  | none =>
    have absent := List.find?_eq_none.mp x
    have eq : ys.find? (fun row => decide (id row = q)) = none :=
      List.find?_eq_none.mpr (fun row member => absent row (perm.mem_iff.mpr member))
    simp [eq]
  | some a =>
    have ha := List.find?_some x
    have ma := List.mem_of_find?_eq_some x
    cases y : ys.find? (fun row => decide (id row = q)) with
    | none =>
      have := List.find?_eq_none.mp y a (perm.mem_iff.mp ma)
      simp [ha] at this
    | some b =>
      have hb := List.find?_some y
      have mb := List.mem_of_find?_eq_some y
      have same := (of_decide_eq_true ha).trans (of_decide_eq_true hb).symm
      simp [consistent a ma b (perm.mem_iff.mpr mb) same]

theorem replayFilter_active_payload_eq [DecidableEq Q] (id : E → Q) (payload : E → P)
    (included : Q → Bool) {xs ys : List E} (perm : xs.Perm ys)
    (consistent : QConsistent id payload xs) (q : Q) :
    payloadAt id payload q (replayFilter id included xs) =
      payloadAt id payload q (replayFilter id included ys) := by
  apply payloadAt_eq_of_inputPerm_qConsistent id payload q (replayFilter_active_perm id included perm)
  intro a ha b hb same
  exact consistent a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 same

end Replay

/-- IDs are names in the supplied canonical total order. Empty synthetic
contributors are represented by `none` and do not reach the journal. -/
def canonicalIds [LinearOrder Q] (rows : List Q) : List Q :=
  (rows.mergeSort (fun x y => decide (x ≤ y))).dedup

@[simp] theorem mem_canonicalIds [LinearOrder Q] {rows : List Q} {q : Q} :
    q ∈ canonicalIds rows ↔ q ∈ rows := by
  let sorted := rows.mergeSort (fun x y => decide (x ≤ y))
  have distinct : ∀ {x y z : Q}, x ≠ z → x ≠ y ∨ y ≠ z := by
    intro x y z xz
    by_cases xy : x = y
    · exact Or.inr (fun yz => xz (xy.trans yz))
    · exact Or.inl xy
  have absence := List.forall_mem_pwFilter (R := (· ≠ ·)) distinct q sorted
  have dedupMembership : q ∈ sorted.dedup ↔ q ∈ sorted := by
    change (∀ b ∈ sorted.dedup, q ≠ b) ↔ (∀ b ∈ sorted, q ≠ b) at absence
    rw [List.forall_mem_ne, List.forall_mem_ne] at absence
    refine ⟨fun present => List.dedup_subset sorted present, fun present => ?_⟩
    by_cases inDedup : q ∈ sorted.dedup
    · exact inDedup
    · exact ((absence.mp inDedup) present).elim
  exact dedupMembership.trans (List.mergeSort_perm rows _).mem_iff

private theorem sortedIds_eq_of_perm [LinearOrder Q] {xs ys : List Q} (perm : xs.Perm ys) :
    xs.mergeSort (fun x y => decide (x ≤ y)) = ys.mergeSort (fun x y => decide (x ≤ y)) := by
  let le : Q → Q → Bool := fun x y => decide (x ≤ y)
  have sorted (rows : List Q) : List.Sorted (· ≤ ·) (rows.mergeSort le) :=
    List.sorted_mergeSort' rows
  have sortedPerm := (List.mergeSort_perm xs le).trans
    (perm.trans (List.mergeSort_perm ys le).symm)
  exact List.eq_of_perm_of_sorted sortedPerm (sorted xs) (sorted ys)

theorem canonicalIds_eq_of_perm [LinearOrder Q] {xs ys : List Q} (perm : xs.Perm ys) :
    canonicalIds xs = canonicalIds ys :=
  congrArg List.dedup (sortedIds_eq_of_perm perm)

theorem canonicalIds_eq_of_mem_iff [LinearOrder Q] {xs ys : List Q}
    (same : ∀ key, key ∈ xs ↔ key ∈ ys) : canonicalIds xs = canonicalIds ys := by
  have permutation := (List.perm_ext_iff_of_nodup
    (List.nodup_dedup _) (List.nodup_dedup _)).mpr
    (fun key => (mem_canonicalIds (rows := xs)).trans ((same key).trans mem_canonicalIds.symm))
  have sorted (rows : List Q) : List.Sorted (· ≤ ·) (canonicalIds rows) :=
    (List.sorted_mergeSort' rows).sublist (List.dedup_sublist _)
  exact List.eq_of_perm_of_sorted permutation (sorted xs) (sorted ys)

/-- Order the full active journal by its unique keys before any effectful
invalidation reads. The reads receive the same rows in the same order. -/
theorem sortKeyedRows_eq_of_perm [LinearOrder Q] {xs ys : List (Q × P)}
    (perm : xs.Perm ys) (unique : (xs.map Prod.fst).Nodup) :
    xs.mergeSort (fun a b => decide (a.1 ≤ b.1)) =
      ys.mergeSort (fun a b => decide (a.1 ≤ b.1)) := by
  let le : Q × P → Q × P → Bool := fun a b => decide (a.1 ≤ b.1)
  have sorted (rows : List (Q × P)) : (rows.mergeSort le).Pairwise (fun a b => le a b) := by
    apply List.sorted_mergeSort
    · intro a b c ab bc
      exact decide_eq_true (le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
    · intro a b
      rcases le_total a.1 b.1 with ab | ba <;> simp [le, *]
  have sortedPerm := (List.mergeSort_perm xs le).trans
    (perm.trans (List.mergeSort_perm ys le).symm)
  apply List.Perm.eq_of_sorted _ (sorted xs) (sorted ys) sortedPerm
  intro a b aMem bMem ab ba
  exact List.inj_on_of_nodup_map unique (List.mem_mergeSort.mp aMem)
    (perm.symm.subset (List.mem_mergeSort.mp bMem))
    (le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba))

/-- Successful replay scans of permuted journal rows partition them into
the same active payloads and skipped IDs, modulo permutation. -/
theorem scanReplay_partitions_perm_of_rowPerm [LinearOrder Q]
    (readIncluded : Q → EStateM Error State Bool) (included : Q → Bool)
    (readSound : ∀ key start finish value,
      readIncluded key start = .ok value finish → value = included key)
    {xs ys : List (Q × P)} (perm : xs.Perm ys)
    {left right : Array (Q × P) × Array Q} {start₁ start₂ finish₁ finish₂ : State}
    (first : scanReplay readIncluded xs (#[], #[]) start₁ = .ok left finish₁)
    (second : scanReplay readIncluded ys (#[], #[]) start₂ = .ok right finish₂) :
    left.1.toList.Perm right.1.toList ∧ left.2.toList.Perm right.2.toList := by
  obtain ⟨active₁, skipped₁⟩ :=
    scanReplay_refines_partition readIncluded included (fun row _ => readSound row.1) first
  obtain ⟨active₂, skipped₂⟩ :=
    scanReplay_refines_partition readIncluded included (fun row _ => readSound row.1) second
  simp only [Array.toList_empty, List.nil_append] at active₁ active₂ skipped₁ skipped₂
  constructor
  · rw [active₁, active₂]
    exact replayFilter_active_perm Prod.fst included perm
  · rw [skipped₁, skipped₂]
    exact (perm.filter (fun row => included row.1)).map Prod.fst

/-- For two successful scans of the same journal rows, the active
payloads are a permutation and the two canonical ID receipts are equal. -/
theorem scanReplay_eq_receipts_of_rowPerm [LinearOrder Q]
    (readIncluded : Q → EStateM Error State Bool) (included : Q → Bool)
    (readSound : ∀ key start finish value,
      readIncluded key start = .ok value finish → value = included key)
    {xs ys : List (Q × P)} (perm : xs.Perm ys)
    {left right : Array (Q × P) × Array Q} {start₁ start₂ finish₁ finish₂ : State}
    (first : scanReplay readIncluded xs (#[], #[]) start₁ = .ok left finish₁)
    (second : scanReplay readIncluded ys (#[], #[]) start₂ = .ok right finish₂) :
    left.1.toList.Perm right.1.toList ∧
    (left.1.toList.map Prod.fst).mergeSort (fun x y => decide (x ≤ y)) =
      (right.1.toList.map Prod.fst).mergeSort (fun x y => decide (x ≤ y)) ∧
    left.2.toList.mergeSort (fun x y => decide (x ≤ y)) =
      right.2.toList.mergeSort (fun x y => decide (x ≤ y)) := by
  obtain ⟨active, skipped⟩ :=
    scanReplay_partitions_perm_of_rowPerm readIncluded included readSound perm first second
  exact ⟨active, sortedIds_eq_of_perm (active.map Prod.fst), sortedIds_eq_of_perm skipped⟩

/-- Deduplicate a replay census by journal ID and put its projected payloads
in the canonical ID order. Keep the ID alongside the payload so that callers
can partition applied and skipped rows without comparing payloads. -/
def canonicalReplay [LinearOrder Q] (id : E → Q) (payload : E → P) (rows : List E) :
    List (Q × P) :=
  (canonicalIds (rows.map id)).filterMap fun q => (payloadAt id payload q rows).map (q, ·)

theorem canonicalReplay_eq_of_perm [LinearOrder Q] (id : E → Q) (payload : E → P)
    {xs ys : List E} (perm : xs.Perm ys) (consistent : QConsistent id payload xs) :
    canonicalReplay id payload xs = canonicalReplay id payload ys := by
  unfold canonicalReplay
  rw [canonicalIds_eq_of_perm (perm.map id)]
  congr 1
  funext q
  rw [payloadAt_eq_of_inputPerm_qConsistent id payload q perm consistent]

theorem canonicalReplay_replay [LinearOrder Q] (id : E → Q) (payload : E → P) (rows : List E) :
    canonicalReplay id payload (rows ++ rows) = canonicalReplay id payload rows := by
  have sameIds : canonicalIds ((rows ++ rows).map id) = canonicalIds (rows.map id) :=
    canonicalIds_eq_of_mem_iff (fun key => by simp [List.map_append])
  unfold canonicalReplay
  rw [sameIds]
  congr 1
  funext key
  unfold payloadAt
  rw [List.find?_append]
  cases rows.find? (fun row => decide (id row = key)) <;> rfl

theorem canonicalReplay_mem_iff [LinearOrder Q] (id : E → Q) (payload : E → P) {rows : List E}
    (consistent : QConsistent id payload rows) (q : Q) (value : P) :
    (q, value) ∈ canonicalReplay id payload rows ↔
      ∃ row ∈ rows, id row = q ∧ payload row = value := by
  constructor
  · intro member
    obtain ⟨key, _, projected⟩ := List.mem_filterMap.mp member
    cases found : rows.find? (fun row => decide (id row = key)) with
    | none =>
      simp [payloadAt, found] at projected
    | some row =>
      have rowEq : (key, payload row) = (q, value) :=
        Option.some.inj (by simpa only [payloadAt, found, Option.map_some] using projected)
      have selected := List.find?_some found
      exact ⟨row, List.mem_of_find?_eq_some found,
        (of_decide_eq_true selected).trans (congrArg Prod.fst rowEq),
        congrArg Prod.snd rowEq⟩
  · rintro ⟨row, member, keyEq, valueEq⟩
    apply List.mem_filterMap.mpr
    refine ⟨q, mem_canonicalIds.mpr (List.mem_map.mpr ⟨row, member, keyEq⟩), ?_⟩
    cases found : rows.find? (fun other => decide (id other = q)) with
    | none =>
      have excluded := List.find?_eq_none.mp found row member
      simp [keyEq] at excluded
    | some other =>
      have selected := List.find?_some found
      have otherKey : id other = q := of_decide_eq_true selected
      have same := consistent other (List.mem_of_find?_eq_some found) row member
        (otherKey.trans keyEq.symm)
      simp [payloadAt, found, same, valueEq]

/-- A producer may keep the first occurrence of each ID in arrival order.
Unique keys, sound payloads and key coverage suffice to relate its output to
the canonical journal without changing the producer's read order. -/
theorem canonicalReplay_perm_of_keyedRows [LinearOrder Q] (id : E → Q) (payload : E → P)
    {input : List E} {emitted : List (Q × P)} (consistent : QConsistent id payload input)
    (unique : (emitted.map Prod.fst).Nodup)
    (sound : ∀ row ∈ emitted, ∃ entry ∈ input, (id entry, payload entry) = row)
    (covers : ∀ entry ∈ input, ∃ row ∈ emitted, row.1 = id entry) :
    emitted.Perm (canonicalReplay id payload input) := by
  have canonicalUnique : (canonicalReplay id payload input).Nodup := by
    unfold canonicalReplay
    apply List.Nodup.filterMap
    · intro key₁ key₂ row first second
      have keyOf {key : Q} (found : row ∈ (payloadAt id payload key input).map (key, ·)) :
          row.1 = key := by
        cases h : payloadAt id payload key input with
        | none => simp [h] at found
        | some value =>
          have eq : (key, value) = row := by simpa [h] using found
          exact (congrArg Prod.fst eq).symm
      exact (keyOf first).symm.trans (keyOf second)
    · exact List.nodup_dedup _
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst unique) canonicalUnique).mpr
  rintro ⟨q, value⟩
  rw [canonicalReplay_mem_iff id payload consistent]
  constructor
  · intro mem
    obtain ⟨entry, belongs, pairEq⟩ := sound (q, value) mem
    exact ⟨entry, belongs, congrArg Prod.fst pairEq, congrArg Prod.snd pairEq⟩
  · rintro ⟨entry, belongs, keyEq, payloadEq⟩
    obtain ⟨row, mem, rowKey⟩ := covers entry belongs
    obtain ⟨other, otherBelongs, rowEq⟩ := sound row mem
    have sameKey : id other = id entry := (congrArg Prod.fst rowEq).trans rowKey
    have samePayload := consistent other otherBelongs entry belongs sameKey
    rw [← rowEq] at mem
    simpa only [sameKey, keyEq, samePayload, payloadEq] using mem

/-- First-occurrence deduplication can leave the rows in arrival order. Two
deliveries of the same journal still produce a permutation of keyed payloads. -/
theorem keyedRows_perm_of_inputPerm [LinearOrder Q] (id : E → Q) (payload : E → P)
    {xs ys : List E} (permutation : xs.Perm ys) (consistent : QConsistent id payload xs)
    {left right : List (Q × P)}
    (leftUnique : (left.map Prod.fst).Nodup) (rightUnique : (right.map Prod.fst).Nodup)
    (leftSound : ∀ row ∈ left, ∃ entry ∈ xs, (id entry, payload entry) = row)
    (rightSound : ∀ row ∈ right, ∃ entry ∈ ys, (id entry, payload entry) = row)
    (leftCovers : ∀ entry ∈ xs, ∃ row ∈ left, row.1 = id entry)
    (rightCovers : ∀ entry ∈ ys, ∃ row ∈ right, row.1 = id entry) : left.Perm right := by
  have rightConsistent : QConsistent id payload ys :=
    fun a aMem b bMem => consistent a (permutation.symm.subset aMem) b (permutation.symm.subset bMem)
  have leftCanonical := canonicalReplay_perm_of_keyedRows id payload consistent
    leftUnique leftSound leftCovers
  have rightCanonical := canonicalReplay_perm_of_keyedRows id payload rightConsistent
    rightUnique rightSound rightCovers
  rw [canonicalReplay_eq_of_perm id payload permutation consistent] at leftCanonical
  exact leftCanonical.trans rightCanonical.symm

/-- A successful replay of either delivery preserves the same active
payloads and skipped IDs. No equality of the evolving read caches is needed. -/
theorem scanReplay_partitions_of_inputPerm [LinearOrder Q]
    (id : E → Q) (payload : E → P) {input₁ input₂ : List E}
    (permutation : input₁.Perm input₂) (consistent : QConsistent id payload input₁)
    {rows₁ rows₂ : List (Q × P)}
    (unique₁ : (rows₁.map Prod.fst).Nodup) (unique₂ : (rows₂.map Prod.fst).Nodup)
    (sound₁ : ∀ row ∈ rows₁, ∃ entry ∈ input₁, (id entry, payload entry) = row)
    (sound₂ : ∀ row ∈ rows₂, ∃ entry ∈ input₂, (id entry, payload entry) = row)
    (covers₁ : ∀ entry ∈ input₁, ∃ row ∈ rows₁, row.1 = id entry)
    (covers₂ : ∀ entry ∈ input₂, ∃ row ∈ rows₂, row.1 = id entry)
    (readIncluded : Q → EStateM Error State Bool) (included : Q → Bool)
    (readSound : ∀ key start finish value,
      readIncluded key start = .ok value finish → value = included key)
    {left right : Array (Q × P) × Array Q} {start₁ start₂ finish₁ finish₂ : State}
    (first : scanReplay readIncluded rows₁ (#[], #[]) start₁ = .ok left finish₁)
    (second : scanReplay readIncluded rows₂ (#[], #[]) start₂ = .ok right finish₂) :
    left.1.toList.Perm right.1.toList ∧ left.2.toList.Perm right.2.toList ∧
      (left.1.toList.map Prod.fst).Nodup := by
  have rowPerm := keyedRows_perm_of_inputPerm id payload permutation consistent
    unique₁ unique₂ sound₁ sound₂ covers₁ covers₂
  obtain ⟨activePerm, skippedPerm⟩ :=
    scanReplay_partitions_perm_of_rowPerm readIncluded included readSound rowPerm first second
  have activeEq :=
    (scanReplay_refines_partition readIncluded included (fun row _ => readSound row.1) first).1
  simp only [Array.toList_empty, List.nil_append, replayFilter] at activeEq
  refine ⟨activePerm, skippedPerm, ?_⟩
  rw [activeEq]
  exact ((List.filter_sublist rows₁).map Prod.fst).nodup unique₁

/-- Selecting a single journal source retains the order of its authored writes.
A permutation can only move the entire block belonging to that source. -/
theorem sourceWrites_eq_of_perm (id : E → Q) (writes : E → List W) (key : Q)
    (accepts : E → Bool) {xs ys : List E} (permutation : xs.Perm ys)
    (unique : (xs.map id).Nodup)
    (matchingKey : ∀ row ∈ xs, accepts row = true → id row = key) :
    (xs.filter accepts).flatMap writes = (ys.filter accepts).flatMap writes := by
  apply congrArg (fun rows : List E => rows.flatMap writes)
  have sorted (rows : List E) : List.Sorted (fun _ _ => True) rows := by
    induction rows with
    | nil => exact .nil
    | cons row rest ih => exact List.pairwise_cons.mpr ⟨fun _ _ => trivial, ih⟩
  apply List.Perm.eq_of_sorted _ (sorted _) (sorted _) (permutation.filter _)
  intro a b aMem bMem _ _
  obtain ⟨ha, keyA⟩ := List.mem_filter.mp aMem
  obtain ⟨hb, keyB⟩ := List.mem_filter.mp bMem
  have hb' : b ∈ xs := permutation.symm.subset hb
  exact List.inj_on_of_nodup_map unique ha hb'
    ((matchingKey a ha keyA).trans (matchingKey b hb' keyB).symm)

/-- Group the writes at one coordinate by their authored source. Empty blocks
do not contribute a source and each nonempty block keeps its local order. -/
def orderWriteSourceGroups [LinearOrder S] (source : E → S) (writes : E → List W)
    (rows : List E) : List (S × List W) :=
  (canonicalIds ((rows.filter fun row => !(writes row).isEmpty).map source)).map fun key =>
    (key, (rows.filter fun row => decide (source row = key)).flatMap writes)

theorem orderWriteSourceGroups_eq_of_perm [LinearOrder S] (source : E → S)
    (journalId : S → Q) (writes : E → List W) {xs ys : List E}
    (permutation : xs.Perm ys) (unique : (xs.map (journalId ∘ source)).Nodup) :
    orderWriteSourceGroups source writes xs = orderWriteSourceGroups source writes ys := by
  unfold orderWriteSourceGroups
  rw [canonicalIds_eq_of_perm ((permutation.filter _).map source)]
  apply List.map_congr_left
  intro key _
  congr 1
  exact sourceWrites_eq_of_perm (journalId ∘ source) writes (journalId key)
    (fun row => decide (source row = key)) permutation unique
    (fun _ _ matching => congrArg journalId (of_decide_eq_true matching))

/-- A producer may prepend path writes, then prepend them again in each source
bucket. The two reversals leave the authored order intact within each bucket. -/
theorem orderWriteSourceGroups_eq_of_reverseBuckets [LinearOrder S]
    (source : E → S) (writeSource : W → S) (writes : E → List W) (rows : List E)
    (authored : ∀ row ∈ rows, ∀ write ∈ writes row, writeSource write = source row) :
    orderWriteSourceGroups source writes rows =
      (canonicalIds ((rows.flatMap writes).map writeSource)).map fun key =>
        (key, (((rows.flatMap writes).reverse).filter fun write =>
          decide (writeSource write = key)).reverse) := by
  have keys : canonicalIds ((rows.filter fun row => !(writes row).isEmpty).map source) =
      canonicalIds ((rows.flatMap writes).map writeSource) := by
    apply canonicalIds_eq_of_mem_iff
    intro key
    simp only [List.mem_map, List.mem_filter, List.mem_flatMap, Bool.not_eq_true', List.isEmpty_iff]
    constructor
    · rintro ⟨row, ⟨mem, nonempty⟩, rfl⟩
      cases shape : writes row with
      | nil => simp [shape] at nonempty
      | cons write rest =>
        have written : write ∈ writes row := by simp [shape]
        exact ⟨write, ⟨row, mem, written⟩, authored row mem write written⟩
    · rintro ⟨write, ⟨row, mem, written⟩, rfl⟩
      refine ⟨row, ⟨mem, ?_⟩, (authored row mem write written).symm⟩
      cases shape : writes row with
      | nil => simp [shape] at written
      | cons => rfl
  unfold orderWriteSourceGroups
  rw [keys]
  clear keys
  apply List.map_congr_left
  intro key mem
  clear mem
  simp only [List.filter_reverse, List.reverse_reverse, List.filter_flatMap]
  congr 1
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have written (write : W) (mem : write ∈ writes row) :=
      authored row (List.mem_cons_self _ _) write mem
    have tail := ih (fun entry mem => authored entry (List.mem_cons_of_mem _ mem))
    by_cases same : source row = key
    · have kept : (writes row).filter (fun write => decide (writeSource write = key)) =
          writes row := List.filter_eq_self.mpr (fun write mem => by simp [written write mem, same])
      simp [same, kept, tail]
    · have misses (write : W) (mem : write ∈ writes row) :
          decide (writeSource write = key) = false :=
        decide_eq_false (fun equal => same ((written write mem).symm.trans equal))
      have removed : (writes row).filter (fun write => decide (writeSource write = key)) = [] := by
        rw [List.filter_congr misses, List.filter_false]
      simp [same, removed, tail]

/-- The path stage reads its base order, then each authored block in source
order. It also consumes the member updates at that path. -/
structure OrderPathInput (Path Source Write Update Base : Type _) where
  path : Path
  base : Base
  groups : List (Source × List Write)
  updates : List Update

def orderPathInputs [LinearOrder Path] [LinearOrder Source]
    (touchPaths : E → List Path) (source : E → Source) (writesAt : Path → E → List W)
    (baseAt : Path → Base) (updatePath : U → Path) (updates : List U) (active : List E) :
    List (OrderPathInput Path Source W U Base) :=
  (canonicalIds (active.flatMap touchPaths)).map fun path =>
    ⟨path, baseAt path, orderWriteSourceGroups source (writesAt path) active,
      updates.filter fun update => decide (updatePath update = path)⟩

theorem orderPathInputs_eq_of_perm [LinearOrder Path] [LinearOrder Source]
    (touchPaths : E → List Path) (source : E → Source) (journalId : Source → Q)
    (writesAt : Path → E → List W) (baseAt : Path → Base)
    (updatePath : U → Path) (updates : List U) {xs ys : List E}
    (perm : xs.Perm ys) (unique : (xs.map (journalId ∘ source)).Nodup) :
    orderPathInputs touchPaths source writesAt baseAt updatePath updates xs =
      orderPathInputs touchPaths source writesAt baseAt updatePath updates ys := by
  unfold orderPathInputs
  rw [canonicalIds_eq_of_perm (perm.flatMap_right touchPaths)]
  apply List.map_congr_left
  intro path _
  rw [orderWriteSourceGroups_eq_of_perm source journalId (writesAt path) perm unique]

private def dominatesAtM [Monad m] (readDominates : W → W → m Bool)
    (target source : Nat × W) : m Bool :=
  if target.1 = source.1 then pure false else readDominates source.2 target.2

private def keepMaximalM [Monad m] (readDominates : W → W → m Bool)
    (nodes : List (Nat × W)) (target : Nat × W) : m (Option W) := do
  let dominated ← nodes.anyM (dominatesAtM readDominates target)
  pure (if dominated then none else some target.2)

/-- Compare distinct occurrences in their input order. Keep the original writes
if the relation excludes every occurrence. -/
def scanMaximalWritesM [Monad m] (readDominates : W → W → m Bool)
    (nodes : List W) : m (List W) := do
  let indexed := nodes.enum
  let maximal ← indexed.filterMapM (keepMaximalM readDominates indexed)
  pure (if maximal.isEmpty then nodes else maximal)

private def keepMaximal (dominates : W → W → Bool)
    (nodes : List (Nat × W)) (target : Nat × W) : Option W :=
  if nodes.any (fun source => decide (target.1 ≠ source.1) && dominates source.2 target.2)
  then none else some target.2

private theorem anyDominates_refines
    (readDominates : W → W → EStateM Error State Bool) (dominates : W → W → Bool)
    (target : Nat × W) {nodes : List (Nat × W)}
    (sound : ∀ source ∈ nodes, target.1 ≠ source.1 → ∀ start finish value,
      readDominates source.2 target.2 start = .ok value finish → value = dominates source.2 target.2)
    {start finish : State} {value : Bool}
    (success : nodes.anyM (dominatesAtM readDominates target) start = .ok value finish) :
    value = nodes.any (fun source => decide (target.1 ≠ source.1) && dominates source.2 target.2) := by
  induction nodes generalizing start with
  | nil =>
    change EStateM.Result.ok false start = .ok value finish at success
    cases success
    rfl
  | cons source rest ih =>
    have tailSound : ∀ other ∈ rest, target.1 ≠ other.1 → ∀ start finish value,
        readDominates other.2 target.2 start = .ok value finish → value = dominates other.2 target.2 :=
      fun other mem => sound other (List.mem_cons_of_mem source mem)
    simp only [List.anyM, List.any_cons, Bind.bind, EStateM.bind, dominatesAtM] at success ⊢
    by_cases same : target.1 = source.1
    · simp [same, Pure.pure, EStateM.pure] at success
      simpa [same] using ih tailSound success
    · simp only [if_neg same] at success
      cases read : readDominates source.2 target.2 start with
      | error error state => simp [read] at success
      | ok answer state =>
        have correct := sound source (List.mem_cons_self ..) same start state answer read
        cases answer
        · simp [read] at success
          simpa [same, ← correct] using ih tailSound success
        · simp [read, Pure.pure, EStateM.pure] at success
          simp [same, ← correct, success.1]

private theorem keepMaximalM_refines (readDominates : W → W → EStateM Error State Bool)
    (dominates : W → W → Bool) (nodes : List (Nat × W)) (target : Nat × W)
    (sound : ∀ source ∈ nodes, target.1 ≠ source.1 → ∀ start finish value,
      readDominates source.2 target.2 start = .ok value finish → value = dominates source.2 target.2)
    {start finish : State} {result : Option W}
    (success : keepMaximalM readDominates nodes target start = .ok result finish) :
    result = keepMaximal dominates nodes target := by
  simp only [keepMaximalM, Bind.bind, EStateM.bind] at success
  cases read : nodes.anyM (dominatesAtM readDominates target) start with
  | error error state => simp [read] at success
  | ok value state =>
    have correct := anyDominates_refines readDominates dominates target sound read
    simp [read, Pure.pure, EStateM.pure] at success
    rw [← success.1, correct]
    rfl

private theorem filterMaximalM_refines (readDominates : W → W → EStateM Error State Bool)
    (dominates : W → W → Bool) (nodes : List (Nat × W))
    {targets : List (Nat × W)} (sound : ∀ target ∈ targets,
      ∀ source ∈ nodes, target.1 ≠ source.1 → ∀ start finish value,
        readDominates source.2 target.2 start = .ok value finish →
          value = dominates source.2 target.2)
    {start finish : State} {acc result : List W}
    (success : List.filterMapM.loop (keepMaximalM readDominates nodes) targets acc start =
      .ok result finish) :
    result = acc.reverse ++ targets.filterMap (keepMaximal dominates nodes) := by
  induction targets generalizing start acc with
  | nil =>
    change EStateM.Result.ok acc.reverse start = .ok result finish at success
    cases success
    simp
  | cons target rest ih =>
    simp only [List.filterMapM.loop, Bind.bind, EStateM.bind] at success
    cases read : keepMaximalM readDominates nodes target start with
    | error error state => simp [read] at success
    | ok kept state =>
      have correct := keepMaximalM_refines readDominates dominates nodes target
        (sound target (List.mem_cons_self ..)) read
      have tailSound : ∀ other ∈ rest, ∀ source ∈ nodes, other.1 ≠ source.1 →
          ∀ start finish value, readDominates source.2 other.2 start = .ok value finish →
            value = dominates source.2 other.2 :=
        fun other mem => sound other (List.mem_cons_of_mem target mem)
      cases kept with
      | none =>
        simp only [read] at success
        simpa only [List.filterMap_cons, ← correct] using ih tailSound success
      | some row =>
        simp only [read] at success
        simpa only [List.filterMap_cons, ← correct, List.reverse_cons,
          List.append_assoc, List.singleton_append] using ih tailSound success

/-- Successful causal reads may update the cache. The retained writes are the
pure indexed dominance filter, including the empty-filter fallback. -/
theorem scanMaximalWritesM_refines (readDominates : W → W → EStateM Error State Bool)
    (dominates : W → W → Bool) {nodes : List W}
    (sound : ∀ target ∈ nodes.enum, ∀ source ∈ nodes.enum, target.1 ≠ source.1 →
      ∀ start finish value, readDominates source.2 target.2 start = .ok value finish →
        value = dominates source.2 target.2)
    {start finish : State} {result : List W}
    (success : scanMaximalWritesM readDominates nodes start = .ok result finish) :
    result =
      let maximal := nodes.enum.filterMap (fun target =>
        if nodes.enum.any (fun source =>
          decide (target.1 ≠ source.1) && dominates source.2 target.2)
        then none else some target.2)
      if maximal.isEmpty then nodes else maximal := by
  simp only [scanMaximalWritesM, Bind.bind, EStateM.bind] at success
  cases read : nodes.enum.filterMapM (keepMaximalM readDominates nodes.enum) start with
  | error error state => simp [read] at success
  | ok maximal state =>
    have correct : maximal = nodes.enum.filterMap (keepMaximal dominates nodes.enum) := by
      simpa only [List.reverse_nil, List.nil_append] using
        filterMaximalM_refines readDominates dominates nodes.enum sound read
    simp [read, Pure.pure, EStateM.pure] at success
    rw [← success.1, correct]
    rfl

/-- At an admitted coordinate, every active write survives and every pinned
occupant is dominated. The causal scan then returns exactly the active writes. -/
theorem scanMaximalWritesM_eq_writes_of_causal
    (readDominates : W → W → EStateM Error State Bool) (dominates : W → W → Bool)
    (pinned : W → Bool) {writes occupants : List W}
    (writesNonempty : writes ≠ [])
    (writesUnpinned : ∀ write ∈ writes, pinned write = false)
    (occupantsPinned : ∀ occupant ∈ occupants, pinned occupant = true)
    (sound : ∀ target ∈ (writes ++ occupants).enum, ∀ source ∈ (writes ++ occupants).enum,
      target.1 ≠ source.1 → ∀ start finish value,
        readDominates source.2 target.2 start = .ok value finish →
          value = dominates source.2 target.2)
    (undominated : ∀ target ∈ (writes ++ occupants).enum,
      ∀ source ∈ (writes ++ occupants).enum, target.1 ≠ source.1 →
        pinned target.2 = false → dominates source.2 target.2 = false)
    (dominated : ∀ target ∈ (writes ++ occupants).enum, pinned target.2 = true →
      ∃ source ∈ (writes ++ occupants).enum,
        target.1 ≠ source.1 ∧ dominates source.2 target.2 = true)
    {start finish : State} {result : List W}
    (success : scanMaximalWritesM readDominates (writes ++ occupants) start = .ok result finish) :
    result = writes := by
  let nodes := (writes ++ occupants).enum
  have classify (target : Nat × W) (member : target ∈ nodes) :
      nodes.any (fun source => decide (target.1 ≠ source.1) && dominates source.2 target.2) =
        pinned target.2 := by
    cases mark : pinned target.2 with
    | false =>
      apply Bool.eq_false_iff.mpr
      intro excluded
      obtain ⟨source, sourceMem, different, relation⟩ := by
        simpa only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] using excluded
      simp [undominated target member source sourceMem different mark] at relation
    | true =>
      obtain ⟨source, sourceMem, different, relation⟩ := dominated target member mark
      exact List.any_eq_true.mpr ⟨source, sourceMem, by simp [different, relation]⟩
  have retained : nodes.filterMap (keepMaximal dominates nodes) = writes := by
    calc
      nodes.filterMap (keepMaximal dominates nodes) =
          nodes.filterMap (fun row => if pinned row.2 then none else some row.2) :=
        List.filterMap_congr fun row member => by rw [keepMaximal, classify row member]
      _ = (writes ++ occupants).filter (fun row => !pinned row) := by
        have select (row : W) : (if pinned row then none else some row) =
            Option.guard (fun row => !pinned row) row := by
          cases mark : pinned row <;> simp [Option.guard, mark]
        simp only [select]
        change nodes.filterMap ((fun row => Option.guard (fun row => !pinned row) row) ∘ Prod.snd) = _
        rw [← List.filterMap_map, List.filterMap_eq_filter]
        simp [nodes, List.enum_eq_enumFrom, List.enumFrom_map_snd]
      _ = writes := by
        have excludes : ∀ row ∈ occupants, (!pinned row) = false := by
          intro row mem
          simp [occupantsPinned row mem]
        rw [List.filter_append, List.filter_eq_self.mpr (fun row mem => by
          simp [writesUnpinned row mem]), List.filter_congr excludes, List.filter_false,
          List.append_nil]
  have refined := scanMaximalWritesM_refines readDominates dominates sound success
  change result = (if (nodes.filterMap (keepMaximal dominates nodes)).isEmpty
    then writes ++ occupants else nodes.filterMap (keepMaximal dominates nodes)) at refined
  simpa [retained, List.isEmpty_iff, writesNonempty] using refined

structure WriteEvidence (Q : Type u) (Value : Type v) where
  change : Option Q
  after : Option Value

structure EvidencedCell (Q : Type u) (Value : Type v) where
  value : Option Value
  writer : Option Q
  contributors : List Q
  conflict : Option (List (Q × Option Value))

private def WriteEvidence.competitor (row : WriteEvidence Q V) : Option (Q × Option V) :=
  row.change.map (·, row.after)

/-- Fold one key's causally maximal evidence. The earliest canonical ID is the
writer for an agreement. A conflict keeps the pinned record and lists its
competitors. Their sort key can include the proposed value as well as the ID. -/
def reduceEvidence [LinearOrder Q] [LinearOrder Rank] [DecidableEq V]
    (rank : Q × Option V → Rank) (pinned : EvidencedCell Q V)
    (maximal : List (WriteEvidence Q V)) : EvidencedCell Q V :=
  let ids := canonicalIds (maximal.filterMap WriteEvidence.change)
  match joinBatch (maximal.map (fun row => .agrees row.after)) with
  | .untouched => pinned
  | .agrees after =>
    let writer := if maximal.any (fun row => row.change.isNone) then none else ids.head?
    ⟨after, writer, ids, none⟩
  | .conflict =>
    let rows := canonicalReplay rank id (maximal.filterMap WriteEvidence.competitor)
    { pinned with conflict := some (rows.map Prod.snd) }

theorem reduceEvidence_eq_of_perm [LinearOrder Q] [LinearOrder Rank] [DecidableEq V]
    (rank : Q × Option V → Rank) (pinned : EvidencedCell Q V)
    {xs ys : List (WriteEvidence Q V)} (perm : xs.Perm ys)
    (consistent : ∀ a ∈ xs, ∀ b ∈ xs, ∀ key₁ key₂,
      a.change = some key₁ → b.change = some key₂ →
      rank (key₁, a.after) = rank (key₂, b.after) → (key₁, a.after) = (key₂, b.after)) :
    reduceEvidence rank pinned xs = reduceEvidence rank pinned ys := by
  have agreement := foldAgreement_eq_of_perm (perm.map (fun row => Agreement.agrees row.after))
  have ids := canonicalIds_eq_of_perm (perm.filterMap WriteEvidence.change)
  have synthetic : (xs.any fun row => row.change.isNone) =
      (ys.any fun row => row.change.isNone) := by
    simp only [List.any_eq, perm.mem_iff]
  unfold reduceEvidence
  rw [agreement, ids, synthetic]
  split
  · rfl
  · rfl
  · have rowsEq : canonicalReplay rank id (xs.filterMap WriteEvidence.competitor) =
        canonicalReplay rank id (ys.filterMap WriteEvidence.competitor) := by
      apply canonicalReplay_eq_of_perm rank id (perm.filterMap WriteEvidence.competitor)
      rintro ⟨key₁, after₁⟩ first ⟨key₂, after₂⟩ second same
      obtain ⟨a, aMem, aRow⟩ := List.mem_filterMap.mp first
      obtain ⟨b, bMem, bRow⟩ := List.mem_filterMap.mp second
      cases aKey : a.change <;> simp [WriteEvidence.competitor, aKey] at aRow
      cases bKey : b.change <;> simp [WriteEvidence.competitor, bKey] at bRow
      obtain ⟨rfl, rfl⟩ := aRow
      obtain ⟨rfl, rfl⟩ := bRow
      exact consistent a aMem b bMem _ _ aKey bKey same
    rw [rowsEq]

theorem reduceEvidence_replay [LinearOrder Q] [LinearOrder Rank] [DecidableEq V]
    (rank : Q × Option V → Rank) (pinned : EvidencedCell Q V) (rows : List (WriteEvidence Q V)) :
    reduceEvidence rank pinned (rows ++ rows) = reduceEvidence rank pinned rows := by
  have ids : canonicalIds (rows.filterMap WriteEvidence.change ++ rows.filterMap WriteEvidence.change) =
      canonicalIds (rows.filterMap WriteEvidence.change) :=
    canonicalIds_eq_of_mem_iff (fun key => by simp)
  unfold reduceEvidence
  simp only [List.filterMap_append, ids, List.map_append, joinBatch_replay, List.any_append,
    Bool.or_self, canonicalReplay_replay]


/-- Restrict the active writes to a single member coordinate. -/
def memberWritesAt [DecidableEq K] (rows : List (K × W)) (key : K) : List W :=
  (rows.filter fun row => decide (row.1 = key)).map Prod.snd

/-- Collect the reductions at the active coordinates in canonical key order. -/
def memberReductionRows [LinearOrder K] (writes : E → List (K × W))
    (reduce : K → List W → R) (active : List E) : List (K × R) :=
  let rows := active.flatMap writes
  (canonicalIds (rows.map Prod.fst)).map fun key => (key, reduce key (memberWritesAt rows key))

theorem memberReductionRows_eq_of_perm [LinearOrder K] (writes : E → List (K × W))
    (reduce : K → List W → R) {xs ys : List E} (permutation : xs.Perm ys)
    (reducePerm : ∀ key ∈ canonicalIds ((xs.flatMap writes).map Prod.fst),
      ∀ {left right : List W}, left.Perm right → reduce key left = reduce key right) :
    memberReductionRows writes reduce xs = memberReductionRows writes reduce ys := by
  have rowPerm := permutation.flatMap_right writes
  simp only [memberReductionRows]
  rw [← canonicalIds_eq_of_perm (rowPerm.map Prod.fst)]
  apply List.map_congr_left
  intro key mem
  have atKey := (rowPerm.filter (fun row => decide (row.1 = key))).map Prod.snd
  exact congrArg (key, ·) (reducePerm key mem atKey)

/-- Reduce the requested coordinates in order, threading the cache through
each reduction. The output fold preserves each reduction's evidence. -/
theorem foldMemberReductionsM_refines
    {K Error State Reduced Aggregate : Type u}
    (reduce : K → EStateM Error State Reduced) (expected : K → Reduced)
    (applyRow : Aggregate → K → Reduced → Aggregate) {keys : List K}
    (correct : ∀ key ∈ keys, ∀ start finish cell,
      reduce key start = .ok cell finish → cell = expected key)
    {initial result : Aggregate} {start finish : State}
    (success : List.foldlM (m := EStateM Error State) (fun acc key => do
      let cell ← reduce key
      pure (applyRow acc key cell)) initial keys start = .ok result finish) :
    result = keys.foldl (fun acc key => applyRow acc key (expected key)) initial := by
  induction keys generalizing initial start with
  | nil =>
    simpa [List.foldlM, Pure.pure, EStateM.pure] using (EStateM.Result.ok.inj success).1.symm
  | cons key rest ih =>
    simp only [List.foldlM_cons, Bind.bind, EStateM.bind] at success
    cases read : reduce key start with
    | error error state => simp [read] at success
    | ok cell state =>
      have eqCell := correct key (by simp) start state cell read
      simp only [read, Pure.pure, EStateM.pure] at success
      subst cell
      exact ih (fun k mem => correct k (List.mem_cons_of_mem _ mem)) success

deriving instance DecidableEq for EvidencedCell

structure MemberReductionState (K Q V : Type _) where
  memberUpdates : Array (K × EvidencedCell Q V × EvidencedCell Q V) := #[]
  conflicts : Array (K × List (Q × Option V)) := #[]
  resolvedConflicts : Array K := #[]

/-- Record the changed cells, every next conflict and each resolution. A pinned
conflict still appears in the result when the reduction leaves the cell alone. -/
def MemberReductionState.record [DecidableEq Q] [DecidableEq V]
    (state : MemberReductionState K Q V) (key : K) (pinned next : EvidencedCell Q V) :
    MemberReductionState K Q V :=
  { memberUpdates := if next = pinned then state.memberUpdates else
      state.memberUpdates.push (key, pinned, next)
    conflicts := match next.conflict with
      | some conflict => state.conflicts.push (key, conflict)
      | none => state.conflicts
    resolvedConflicts := match pinned.conflict, next.conflict with
      | some _, none => state.resolvedConflicts.push key
      | _, _ => state.resolvedConflicts }

/-- The producer can test for a changed cell before constructing its update.
Its unchanged branch still records any existing conflict. -/
theorem MemberReductionState.record_eq_of_changed [DecidableEq Q] [DecidableEq V]
    (state : MemberReductionState K Q V) (key : K) (pinned next : EvidencedCell Q V) :
    state.record key pinned next =
      if next ≠ pinned then
        { memberUpdates := state.memberUpdates.push (key, pinned, next)
          conflicts := match next.conflict with
            | some conflict => state.conflicts.push (key, conflict)
            | none => state.conflicts
          resolvedConflicts := match pinned.conflict, next.conflict with
            | some _, none => state.resolvedConflicts.push key
            | _, _ => state.resolvedConflicts }
      else
        match pinned.conflict with
        | some conflict => {state with conflicts := state.conflicts.push (key, conflict)}
        | none => state := by
  by_cases changed : next = pinned
  · subst next
    cases state
    cases conflict : pinned.conflict <;> simp [MemberReductionState.record, conflict]
  · simp [MemberReductionState.record, changed]

/-- Reduce the writes that the causal scan has certified as maximal and record
the three observable member fields in canonical coordinate order. -/
def memberReductionState [LinearOrder K] [LinearOrder Q] [LinearOrder Rank] [DecidableEq V]
    (writes : E → List (K × WriteEvidence Q V)) (rank : Q × Option V → Rank)
    (pinned : K → EvidencedCell Q V) (active : List E) : MemberReductionState K Q V :=
  (memberReductionRows writes (fun key rows => reduceEvidence rank (pinned key) rows) active).foldl
    (fun state (key, next) => state.record key (pinned key) next) {}

theorem memberReductionState_eq_of_perm [LinearOrder K] [LinearOrder Q] [LinearOrder Rank]
    [DecidableEq V] (writes : E → List (K × WriteEvidence Q V)) (rank : Q × Option V → Rank)
    (injectiveRank : Function.Injective rank) (pinned : K → EvidencedCell Q V)
    {xs ys : List E} (perm : xs.Perm ys) :
    memberReductionState writes rank pinned xs = memberReductionState writes rank pinned ys := by
  unfold memberReductionState
  congr 1
  apply memberReductionRows_eq_of_perm writes _ perm
  intro key _ left right rowPerm
  exact reduceEvidence_eq_of_perm rank (pinned key) rowPerm
    (fun _ _ _ _ _ _ _ _ same => injectiveRank same)


structure OrderPosition (Key : Type u) where
  key : Key
  anchor : Option Nat
  timestamp : Nat
  base : Option Nat

/-- Ordered insertions carry immutable positions and their predecessor IDs.
Tombstones suppress positions without discarding the anchors of descendants. -/
structure OrderFacts (Key : Type u) where
  positions : Nat → Option (OrderPosition Key)
  tombstones : Nat → Bool

def OrderFacts.join (left right : OrderFacts K) : OrderFacts K :=
  ⟨fun id => (left.positions id).or (right.positions id),
    fun id => left.tombstones id || right.tombstones id⟩

def OrderFacts.Consistent (left right : OrderFacts K) : Prop :=
  ∀ id a b, left.positions id = some a → right.positions id = some b → a = b

theorem OrderFacts.joinComm {left right : OrderFacts K}
    (consistent : left.Consistent right) : left.join right = right.join left := by
  cases left with
  | mk lp lt =>
    cases right with
    | mk rp rt =>
      have pos : (fun id => (lp id).or (rp id)) = (fun id => (rp id).or (lp id)) := by
        funext id
        cases l : lp id <;> cases r : rp id <;> try rfl
        rw [consistent id _ _ l r]
      have tomb : (fun id => lt id || rt id) = (fun id => rt id || lt id) :=
        funext (fun id => Bool.or_comm _ _)
      simp only [OrderFacts.join, pos, tomb]

theorem OrderFacts.joinAssoc (base left right : OrderFacts K) :
    base.join (left.join right) = (base.join left).join right := by
  cases base with
  | mk bp bt =>
    cases left with
    | mk lp lt =>
      cases right with
      | mk rp rt =>
        have pos : (fun id => (bp id).or ((lp id).or (rp id))) =
            (fun id => ((bp id).or (lp id)).or (rp id)) := by
          exact funext (fun _ => Option.or_assoc.symm)
        have tomb : (fun id => bt id || (lt id || rt id)) =
            (fun id => (bt id || lt id) || rt id) :=
          funext (fun id => (Bool.or_assoc _ _ _).symm)
        simp only [OrderFacts.join, pos, tomb]

theorem OrderFacts.joinReplay (base batch : OrderFacts K) :
    (base.join batch).join batch = base.join batch := by
  rw [← OrderFacts.joinAssoc]
  have same : batch.join batch = batch := by
    cases batch with
    | mk p t =>
      have pos : (fun id => (p id).or (p id)) = p := by
        exact funext (fun _ => Option.or_self)
      simp only [OrderFacts.join, pos, Bool.or_self]
  rw [same]

def OrderFacts.empty : OrderFacts K :=
  ⟨fun _ => none, fun _ => false⟩

@[simp] theorem OrderFacts.join_empty (base : OrderFacts K) : base.join .empty = base := by
  cases base with
  | mk pos tomb =>
    unfold OrderFacts.join OrderFacts.empty
    simp only [Option.or_none, Bool.or_false]

def OrderFacts.collect (chunks : List (OrderFacts K)) : OrderFacts K :=
  chunks.foldr OrderFacts.join .empty

theorem OrderFacts.joinBatch (base : OrderFacts K) (chunks : List (OrderFacts K)) :
    base.join (OrderFacts.collect chunks) = chunks.foldl OrderFacts.join base := by
  induction chunks generalizing base with
  | nil => simp [OrderFacts.collect]
  | cons first rest ih =>
    change base.join (first.join (OrderFacts.collect rest)) =
      rest.foldl OrderFacts.join (base.join first)
    rw [OrderFacts.joinAssoc, ih]

theorem OrderFacts.collect_perm {left right : List (OrderFacts K)}
    (perm : left.Perm right)
    (consistent : ∀ a ∈ left, ∀ b ∈ left, a.Consistent b) :
    OrderFacts.collect left = OrderFacts.collect right := by
  unfold OrderFacts.collect
  exact perm.foldr_eq' (f := OrderFacts.join) (by
    intro a aMem b bMem rest
    rw [OrderFacts.joinAssoc, OrderFacts.joinAssoc, OrderFacts.joinComm
      (consistent a aMem b bMem)]) .empty

private def orderChildren (facts : OrderFacts K) (ids : List Nat)
    (fallback : Nat → Option (Option Nat)) (anchor : Option Nat) : List Nat :=
  let timestamp := fun id => ((facts.positions id).map OrderPosition.timestamp).getD 0
  (ids.filter fun id => match facts.positions id with
    | none => false
    | some position => (fallback id).getD position.anchor == anchor).mergeSort
      (fun a b => decide (timestamp b ≤ timestamp a))

private def walkOrder (children : Option Nat → List Nat) : Nat → List Nat → List Nat
  | 0, _ | _, [] => []
  | fuel + 1, next :: rest =>
    next :: walkOrder children fuel (children (some next) ++ rest)

/-- Traverse newer siblings first and use the supplied canonical ID order
for ties. Keep the anchors of hidden occurrences while walking their children.
The finite census also supplies a deterministic fallback for older cycles. -/
def OrderFacts.render (facts : OrderFacts K) (census : List Nat)
    (fallback : Nat → Option (Option Nat)) (selected : Nat → Bool) : List Nat :=
  let ids := (canonicalIds census).filter (fun id => (facts.positions id).isSome)
  let children := orderChildren facts ids fallback
  let reached := walkOrder children ids.length (children none)
  (reached ++ ids.filter (fun id => !reached.contains id)).filter
    (fun id => !facts.tombstones id && selected id)

theorem OrderFacts.renderCommutes {left right : OrderFacts K}
    (consistent : left.Consistent right) (census : List Nat)
    (fallback : Nat → Option (Option Nat)) (selected : Nat → Bool) :
    (left.join right).render census fallback selected = (right.join left).render census fallback selected := by
  rw [OrderFacts.joinComm consistent]

theorem OrderFacts.render_eq_of_census_perm (facts : OrderFacts K) {xs ys : List Nat}
    (perm : xs.Perm ys) (fallback : Nat → Option (Option Nat)) (selected : Nat → Bool) :
    facts.render xs fallback selected = facts.render ys fallback selected := by
  simp only [OrderFacts.render, canonicalIds_eq_of_perm perm]

/-- Member updates can be applied in any permutation when distinct updates
commute at every state. No commutativity of arbitrary writes is assumed. -/
theorem applyMemberWriteFold_commutingSegment_of_permutation (apply : S → W → S)
    {xs ys : List W} (perm : xs.Perm ys)
    (commutes : ∀ x ∈ xs, ∀ y ∈ xs, ∀ s, apply (apply s x) y = apply (apply s y) x) :
    ∀ base, xs.foldl apply base = ys.foldl apply base := by
  intro base
  exact perm.foldl_eq' commutes base

theorem applyMemberWriteFold_commutingSegments (apply : S → W → S) (base : S)
    {xs ys : List (List W)} (perm : xs.Perm ys)
    (commutes : ∀ x ∈ xs, ∀ y ∈ xs, ∀ s,
      y.foldl apply (x.foldl apply s) = x.foldl apply (y.foldl apply s)) :
    xs.foldl (fun s writes => writes.foldl apply s) base =
      ys.foldl (fun s writes => writes.foldl apply s) base :=
  applyMemberWriteFold_commutingSegment_of_permutation
    (fun s writes => writes.foldl apply s) perm commutes base

theorem activeMemberWriteFold_permutation_invariant (id : E → Q)
    (included : Q → Bool) (apply : S → E → S) (input reordered : List E)
    (perm : (replayFilter id included input).Perm reordered)
    (commutes : ∀ x ∈ input, ∀ y ∈ input, ∀ s, apply (apply s x) y = apply (apply s y) x)
    (base : S) :
    (replayFilter id included input).foldl apply base = reordered.foldl apply base :=
  applyMemberWriteFold_commutingSegment_of_permutation apply perm
    (fun x hx y hy => commutes x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1) base

#print axioms joinBatch_append
#print axioms foldAgreement_eq_of_perm
#print axioms joinBatch_replay
#print axioms reduceKeyPure_eq_of_perm
#print axioms replayFilter_active_perm
#print axioms payloadAt_eq_of_inputPerm_qConsistent
#print axioms replayFilter_active_payload_eq
#print axioms replayFilter_active_independent_of_input
#print axioms scanReplay_refines_partition
#print axioms applyMemberWriteFold_commutingSegment_of_permutation
#print axioms applyMemberWriteFold_commutingSegments
#print axioms canonicalIds_eq_of_perm
#print axioms sortKeyedRows_eq_of_perm
#print axioms scanReplay_eq_receipts_of_rowPerm
#print axioms canonicalReplay_eq_of_perm
#print axioms canonicalReplay_mem_iff
#print axioms canonicalReplay_perm_of_keyedRows
#print axioms scanReplay_partitions_of_inputPerm
#print axioms scanMaximalWritesM_refines
#print axioms scanMaximalWritesM_eq_writes_of_causal
#print axioms reduceEvidence_eq_of_perm
#print axioms foldMemberReductionsM_refines
#print axioms activeMemberWriteFold_permutation_invariant
#print axioms OrderFacts.joinComm
#print axioms OrderFacts.joinAssoc
#print axioms OrderFacts.join_empty
#print axioms OrderFacts.joinBatch
#print axioms OrderFacts.collect_perm
#print axioms OrderFacts.renderCommutes
#print axioms OrderFacts.render_eq_of_census_perm
#print axioms OrderFacts.joinReplay

section Clock

/-- A nonempty merge retains the pinned depth and admits every active change
at one step above its own authored base. -/
def admittedClock (clock : Q → Nat) (baseOf : E → Q) (pinned : Q) (active : List E) : Nat :=
  match active with
  | [] => 0
  | _ :: _ => active.foldl (fun depth entry => max depth (clock (baseOf entry) + 1)) (clock pinned)

def admittedClockM [Monad m] (readClock : Q → m Nat) (baseOf : E → Q) (pinned : Q)
    (active : List E) : m Nat :=
  match active with
  | [] => pure 0
  | _ :: _ => do
    let initial ← readClock pinned
    active.foldlM (fun depth entry => do
      let authored ← readClock (baseOf entry)
      pure (max depth (authored + 1))) initial

/-- Successful cached clock reads may update their state. The resulting view
depth depends only on the immutable clocks and the admitted changes. -/
theorem admittedClockM_refines_clock (readClock : Q → EStateM Error State Nat)
    (clock : Q → Nat) (baseOf : E → Q) (pinned : Q) (active : List E)
    (readSound : ∀ key start finish value,
      readClock key start = .ok value finish → value = clock key)
    {start finish : State} {value : Nat}
    (run : admittedClockM readClock baseOf pinned active start = .ok value finish) :
    value = admittedClock clock baseOf pinned active := by
  let step : Nat → E → EStateM Error State Nat := fun depth entry => do
    let authored ← readClock (baseOf entry)
    pure (max depth (authored + 1))
  have foldSound : ∀ (rows : List E) (depth : Nat) (state : State),
      rows.foldlM step depth state = .ok value finish →
      value = rows.foldl (fun depth entry => max depth (clock (baseOf entry) + 1)) depth := by
    intro rows
    induction rows with
    | nil =>
      intro depth state done
      simp [List.foldlM, Pure.pure, EStateM.pure] at done
      exact done.1.symm
    | cons entry rows ih =>
      intro depth state done
      simp only [List.foldlM_cons, step, Bind.bind, EStateM.bind] at done
      cases read : readClock (baseOf entry) state with
      | error e next => simp [read] at done
      | ok authored next =>
        have exactClock := readSound (baseOf entry) state next authored read
        simp only [read, exactClock, Pure.pure, EStateM.pure] at done
        exact ih _ next done
  cases active with
  | nil =>
    simp [admittedClockM, Pure.pure, EStateM.pure] at run
    exact run.1.symm
  | cons entry rows =>
    simp only [admittedClockM, Bind.bind, EStateM.bind] at run
    cases read : readClock pinned start with
    | error e next => simp [read] at run
    | ok initial next =>
      have exactClock := readSound pinned start next initial read
      simpa only [admittedClock] using foldSound (entry :: rows) (clock pinned) next
        (by simpa only [read, exactClock, step, Bind.bind, EStateM.bind] using run)

theorem admittedClock_eq_of_perm (clock : Q → Nat) (baseOf : E → Q) (pinned : Q)
    {xs ys : List E} (perm : xs.Perm ys) :
    admittedClock clock baseOf pinned xs = admittedClock clock baseOf pinned ys := by
  cases xs with
  | nil => rw [perm.nil_eq]
  | cons x xs =>
    cases ys with
    | nil => cases perm.symm.nil_eq
    | cons y ys =>
      unfold admittedClock
      exact perm.foldl_eq' (fun a _ b _ depth => by
        rw [max_assoc, max_assoc, max_comm (clock (baseOf a) + 1)]) (clock pinned)

#print axioms admittedClockM_refines_clock
#print axioms admittedClock_eq_of_perm

end Clock

/-- The observable agreement of two merge outputs at the replay boundary. -/
def SemanticFieldsEq
    [LinearOrder Q] [LinearOrder K] [LinearOrder Rank] [LinearOrder Path] [LinearOrder Source]
    [DecidableEq V]
    (writes : Q × E → List (K × WriteEvidence Q V)) (rank : Q × Option V → Rank)
    (pinned : K → EvidencedCell Q V)
    (touchPaths : Q × E → List Path) (source : Q × E → Source)
    (writesAt : Path → Q × E → List W) (orderBase : Path → Base) (keyPath : K → Path)
    (evaluateOrder : Bool → List (OrderPathInput Path Source W
      (K × EvidencedCell Q V × EvidencedCell Q V) Base) → OrderUpdate × OrderState)
    (invalidate : List (Q × E) → Invalidations)
    (clock : Q → Nat) (baseOf : Q × E → Q) (pinnedQ : Q)
    (left right : List (Q × E)) (skippedLeft skippedRight : List Q) : Prop :=
    let member := memberReductionState writes rank pinned
    let order := fun active => evaluateOrder active.isEmpty
      (orderPathInputs touchPaths source writesAt orderBase (keyPath ∘ Prod.fst)
        (member active).memberUpdates.toList active)
    let canonical := fun rows : List (Q × E) => rows.mergeSort (fun a b => decide (a.1 ≤ b.1))
    (member left).memberUpdates = (member right).memberUpdates ∧
      (member left).conflicts = (member right).conflicts ∧
      (member left).resolvedConflicts = (member right).resolvedConflicts ∧
      (left.map Prod.fst).mergeSort (fun a b => decide (a ≤ b)) =
        (right.map Prod.fst).mergeSort (fun a b => decide (a ≤ b)) ∧
      skippedLeft.mergeSort (fun a b => decide (a ≤ b)) =
        skippedRight.mergeSort (fun a b => decide (a ≤ b)) ∧
      invalidate (canonical left) = invalidate (canonical right) ∧
      (order left).1 = (order right).1 ∧ (order left).2 = (order right).2 ∧
      admittedClock clock baseOf pinnedQ left = admittedClock clock baseOf pinnedQ right

/-- Once replay has selected the active rows, the nine semantic fields are
independent of delivery order. The order and invalidation computations consume
the same canonical inputs. The members use the writes retained at each key. -/
theorem semanticFields_eq_of_activePerm
    [LinearOrder Q] [LinearOrder K] [LinearOrder Rank] [LinearOrder Path] [LinearOrder Source]
    [DecidableEq V]
    (writes : Q × E → List (K × WriteEvidence Q V)) (rank : Q × Option V → Rank)
    (injectiveRank : Function.Injective rank) (pinned : K → EvidencedCell Q V)
    (touchPaths : Q × E → List Path) (source : Q × E → Source) (journalId : Source → Q)
    (writesAt : Path → Q × E → List W) (orderBase : Path → Base) (keyPath : K → Path)
    (evaluateOrder : Bool → List (OrderPathInput Path Source W
      (K × EvidencedCell Q V × EvidencedCell Q V) Base) → OrderUpdate × OrderState)
    (invalidate : List (Q × E) → Invalidations)
    (clock : Q → Nat) (baseOf : Q × E → Q) (pinnedQ : Q)
    {left right : List (Q × E)} {skippedLeft skippedRight : List Q}
    (activePerm : left.Perm right) (skippedPerm : skippedLeft.Perm skippedRight)
    (unique : (left.map Prod.fst).Nodup)
    (sourceJournal : ∀ row ∈ left, journalId (source row) = row.1) :
    SemanticFieldsEq writes rank pinned touchPaths source writesAt orderBase keyPath
      evaluateOrder invalidate clock baseOf pinnedQ left right skippedLeft skippedRight := by
  unfold SemanticFieldsEq
  intro member order canonical
  have sameMember : member left = member right :=
    memberReductionState_eq_of_perm writes rank injectiveRank pinned activePerm
  have sourceIds : left.map (journalId ∘ source) = left.map Prod.fst :=
    List.map_congr_left sourceJournal
  have sourceUnique : (left.map (journalId ∘ source)).Nodup := sourceIds ▸ unique
  have sameOrder : order left = order right := by
    dsimp only [order]
    rw [activePerm.isEmpty_eq, ← sameMember]
    rw [orderPathInputs_eq_of_perm touchPaths source journalId writesAt orderBase
      (keyPath ∘ Prod.fst) (member left).memberUpdates.toList activePerm sourceUnique]
  exact ⟨congrArg MemberReductionState.memberUpdates sameMember,
    congrArg MemberReductionState.conflicts sameMember,
    congrArg MemberReductionState.resolvedConflicts sameMember,
    sortedIds_eq_of_perm (activePerm.map Prod.fst), sortedIds_eq_of_perm skippedPerm,
    congrArg invalidate (sortKeyedRows_eq_of_perm activePerm unique),
    congrArg Prod.fst sameOrder, congrArg Prod.snd sameOrder,
    admittedClock_eq_of_perm clock baseOf pinnedQ activePerm⟩

/-- Successful replay of a Q-consistent journal in either delivery order
preserves all nine semantic observations. The authored source identity needs
to hold on the input journal, and follows on the active rows by replay. -/
theorem semanticFields_eq_of_inputPerm
    [LinearOrder Q] [LinearOrder K] [LinearOrder Rank] [LinearOrder Path] [LinearOrder Source]
    [DecidableEq V]
    (id : Input → Q) (payload : Input → E) {input₁ input₂ : List Input}
    (permutation : input₁.Perm input₂) (consistent : QConsistent id payload input₁)
    {rows₁ rows₂ : List (Q × E)}
    (unique₁ : (rows₁.map Prod.fst).Nodup) (unique₂ : (rows₂.map Prod.fst).Nodup)
    (sound₁ : ∀ row ∈ rows₁, ∃ entry ∈ input₁, (id entry, payload entry) = row)
    (sound₂ : ∀ row ∈ rows₂, ∃ entry ∈ input₂, (id entry, payload entry) = row)
    (covers₁ : ∀ entry ∈ input₁, ∃ row ∈ rows₁, row.1 = id entry)
    (covers₂ : ∀ entry ∈ input₂, ∃ row ∈ rows₂, row.1 = id entry)
    (readIncluded : Q → EStateM Error State Bool) (included : Q → Bool)
    (readSound : ∀ key start finish value,
      readIncluded key start = .ok value finish → value = included key)
    {left right : Array (Q × E) × Array Q} {start₁ start₂ finish₁ finish₂ : State}
    (first : scanReplay readIncluded rows₁ (#[], #[]) start₁ = .ok left finish₁)
    (second : scanReplay readIncluded rows₂ (#[], #[]) start₂ = .ok right finish₂)
    (writes : Q × E → List (K × WriteEvidence Q V)) (rank : Q × Option V → Rank)
    (injectiveRank : Function.Injective rank) (pinned : K → EvidencedCell Q V)
    (touchPaths : Q × E → List Path) (source : Q × E → Source) (journalId : Source → Q)
    (sourceJournal : ∀ entry ∈ input₁, journalId (source (id entry, payload entry)) = id entry)
    (writesAt : Path → Q × E → List W) (orderBase : Path → Base) (keyPath : K → Path)
    (evaluateOrder : Bool → List (OrderPathInput Path Source W
      (K × EvidencedCell Q V × EvidencedCell Q V) Base) → OrderUpdate × OrderState)
    (invalidate : List (Q × E) → Invalidations)
    (clock : Q → Nat) (baseOf : Q × E → Q) (pinnedQ : Q) :
    SemanticFieldsEq writes rank pinned touchPaths source writesAt orderBase keyPath
      evaluateOrder invalidate clock baseOf pinnedQ
      left.1.toList right.1.toList left.2.toList right.2.toList := by
  obtain ⟨activePerm, skippedPerm, activeUnique⟩ := scanReplay_partitions_of_inputPerm
    id payload permutation consistent unique₁ unique₂ sound₁ sound₂ covers₁ covers₂
    readIncluded included readSound first second
  have activeEq :=
    (scanReplay_refines_partition readIncluded included (fun row _ => readSound row.1) first).1
  simp only [Array.toList_empty, List.nil_append, replayFilter] at activeEq
  apply semanticFields_eq_of_activePerm writes rank injectiveRank pinned touchPaths source
    journalId writesAt orderBase keyPath evaluateOrder invalidate clock baseOf pinnedQ
    activePerm skippedPerm activeUnique
  intro row belongs
  rw [activeEq] at belongs
  obtain ⟨entry, inputMem, rfl⟩ := sound₁ row (List.mem_filter.mp belongs).1
  exact sourceJournal entry inputMem

#print axioms semanticFields_eq_of_activePerm
#print axioms semanticFields_eq_of_inputPerm

end MSTNF.Composition.KeyedMerge
