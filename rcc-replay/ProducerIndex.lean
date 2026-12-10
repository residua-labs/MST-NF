import Lean
import Lean.Data.Json

/-!
# ProducerIndex — term-indexed theorem-producer lookup (reusable)

Layer 1 of query-before-prove: given a Lean `Environment`, index every
theorem by its conclusion so that "find a producer for obligation `P`"
is a lookup instead of a scan. Consumers still confirm every returned
candidate with `Meta.isDefEq` — the index is a filter, never the
authority. Seal/axiom audits are likewise the caller's job.

Structure: a cheap eager pass buckets every theorem by the *syntactic*
head constant of its stripped conclusion — the same domain the legacy
extractor scanned, and cheap enough for a ~400k-constant environment
because it never instantiates binders. The expensive keys are built
*lazily per head family* on first query:

  (a) an exact-hash KV — `stmt_q = hash(normalized conclusion)` →
      `[producer]` — serving O(1) same-shape hits, and
  (b) a discrimination tree (`Lean.Meta.DiscrTree`, the same index simp
      and Lean's typeclass-instance cache populate) — serving instance
      matches, where the producer is strictly more general than the
      premise.

Only families an obligation actually queries pay anything beyond the
bucket pass, and inside a family only *obligation-directed survivors*
pay telescope/whnf costs: pending members stay as cheap syntactic
records (stripped conclusion + binder count + arity bucket) and are
materialized — telescope, `DiscrTree.mkPath`, canonical hash — exactly
when they pass the caller's legacy arity/`synMatch` gate for some
obligation. A 50k-member `Eq` family whose real survivors number in
the dozens therefore costs the syntactic scan, not 50k normalizations.

The materialized spines persist content-addressed on the environment
snapshot: the snapshot hash covers the bytes of every transitively
imported `.olean`, so a rerun on the same snapshot reassembles the
stored `DiscrTree.Key` arrays without any normalization and rebuilds
the still-pending tails syntactically.

Classical machinery reused (see docs/claims-graph/PRODUCER-INDEX.md):

  * discrimination trees — McCune; Christian — impl `Lean.Meta.DiscrTree`
    (the Lean core implementation simp/`exact?` use; query config is the
    typeclass-instance tree's `tcDtConfig`, i.e. `WhnfCoreConfig {}`)
  * term-indexing survey — Sekar, Ramakrishnan, Voronkov,
    "Term Indexing", Handbook of Automated Reasoning, 2001
  * tabling — Tamaki–Sato OLDT 1986; SLG (XSB); the memo table itself
    lives in the caller keyed on `canonConcl` output (mirroring the
    generator/consumer table of Lean's tabled typeclass resolution,
    Selsam–Ullrich–de Moura 2020)
  * hash-consing — Filliâtre–Conchon 2006 — impl: `canonExpr` canonical
    representatives + `ExprStructEq` structural hashing
-/

namespace ProducerIndex

open Lean Lean.Meta

/-- Discrimination-tree whnf configuration — the same `WhnfCoreConfig`
    Lean's typeclass-instance `DiscrTree` uses (`tcDtConfig := {}` in
    `Lean.Meta.Instances`): full `whnfCore` reduction, queried under
    reducible transparency on both insert and lookup. -/
def dtConfig : WhnfCoreConfig := {}

-- ---------------------------------------------------------------------------
-- Syntactic conclusion shape (the eager bucket pass; no normalization).

/-- Strip outer `∀` binders, keeping the body. -/
partial def stripForallsE : Expr → Expr
  | .forallE _ _ b _ => stripForallsE b
  | e => e

/-- Strip outer `∀` binders, returning the body and how many were
    stripped. -/
partial def stripForallsN : Expr → (Expr × Nat)
  | .forallE _ _ b _ => let (e, n) := stripForallsN b; (e, n + 1)
  | e => (e, 0)

/-- Syntactic first-order matcher between a producer's stripped
    conclusion (`pat`, whose first `nWild` de-Bruijn indices are the
    telescoped binders treated as wildcards) and the obligation `tgt`.
    Purely a prefilter — cheap and errs toward "no match"; `isDefEq`
    remains the authority that confirms survivors. -/
partial def synMatch (nWild : Nat) (pat tgt : Expr)
    (m : NameMap Expr) : Option (NameMap Expr) :=
  match pat with
  | .bvar i =>
      if i < nWild then
        let k := Name.num `w i
        match m.find? k with
        | some v => if v == tgt then some m else none
        | none => some (m.insert k tgt)
      else none
  | .const n lv => match tgt with | .const n' lv' => if n == n' && lv == lv' then some m else none | _ => none
  | .app f a => match tgt with
    | .app f' a' =>
        match synMatch nWild f f' m with
        | some m' => synMatch nWild a a' m'
        | none => none
    | _ => none
  | .lit l => match tgt with | .lit l' => if l == l' then some m else none | _ => none
  | .sort _ => match tgt with | .sort _ => some m | _ => none
  | .mdata _ b => synMatch nWild b tgt m
  | _ =>
      -- lam/forall/letE/mvar/proj inside a conclusion spine: bail (conservative)
      none

/-- The syntactic head of a conclusion: its stripped spine head when it
    is a constant. -/
def conclHeadName (ty : Expr) : Option Name :=
  match (stripForallsE ty).getAppFn with
  | .const n _ => some n
  | _ => none

-- ---------------------------------------------------------------------------
-- Canonicalization to a hash-comparable representative.

/-- `pidxWild.<k>` — canonical binder/metavariable placeholder name.
    Emitted as an `Expr.fvar` (never a `const`): a free variable is
    opaque to `whnf`/`mkPath`/`getMatch` — no environment resolution —
    and `DiscrTree` encodes it as `Key.fvar`, which matches only
    identically-named keys or a stored `.star` wildcard. That is
    exactly the semantics a rigid obligation binder needs: producers
    keep their telescoped-mvar `.star` children, so any producer arg
    position still matches, while a producer's *specific* constant at
    that position correctly fails. A `const` placeholder would crash
    whnf with `unknown constant`. -/
def wildName (k : Nat) : Name :=
  .num (.str .anonymous "pidxWild") k

def wildExpr (k : Nat) : Expr :=
  .fvar ⟨wildName k⟩

abbrev CanonState := Nat × Std.HashMap Name Nat × Std.HashMap Name Nat

/-- Replace every wildcardable leaf — a free variable in `bound` (the
    obligation's own telescope variables) or a metavariable — by
    `pidxWild.<k>` in first-occurrence order, and strip `mdata`. Free
    variables not in `bound` are kept verbatim: they belong to the
    enclosing context and legitimately distinguish obligations. The
    output is a canonical representative of "same statement up to
    binder naming" suitable for hashing and structural equality. -/
partial def canonExpr (bound : Std.HashSet Name) :
    Expr → StateM CanonState Expr
  | .fvar id => do
      if bound.contains id.name then
        let (n, fm, mm) ← get
        match fm.get? id.name with
        | some k => return wildExpr k
        | none =>
            set (n + 1, fm.insert id.name n, mm)
            return wildExpr n
      else return .fvar id
  | .mvar id => do
      let (n, fm, mm) ← get
      match mm.get? id.name with
      | some k => return wildExpr k
      | none =>
          set (n + 1, fm, mm.insert id.name n)
          return wildExpr n
  | .app f a =>
      return .app (← canonExpr bound f) (← canonExpr bound a)
  | .lam n d b bi =>
      return .lam n (← canonExpr bound d) (← canonExpr bound b) bi
  | .forallE n d b bi =>
      return .forallE n (← canonExpr bound d) (← canonExpr bound b) bi
  | .letE n t v b nd =>
      return .letE n (← canonExpr bound t) (← canonExpr bound v)
        (← canonExpr bound b) nd
  | .mdata _ b => canonExpr bound b
  | .proj s i e => return .proj s i (← canonExpr bound e)
  | e => return e

/-- Normalize and canonicalize a conclusion: `instantiateMVars`, full
    `Meta.reduce` at reducible transparency (beta/iota/zeta/projection
    plus reducible unfolds; types and proofs are skipped inside), then
    binder/metavariable canonicalization. Eta is not applied —
    under-normalization only lowers the exact-hit rate, never
    soundness, since every candidate is confirmed by `isDefEq`. -/
def canonConcl (bound : Std.HashSet Name) (e : Expr) :
    MetaM ExprStructEq := do
  let e ← instantiateMVars e
  let e ← withReducible (Meta.reduce e)
  return ⟨(canonExpr bound e).run (0, {}, {}) |>.1⟩

/-- Table-key canonicalization — *strictly weaker* than `canonConcl`:
    `instantiateMVars` plus binder/metavariable canonicalization only,
    **no reduction**. Two obligations are equal here iff they are
    alpha/meta-renamings of one another, which is exactly the relation
    under which the syntactic gates (`stripForallsN`, arity, `synMatch`)
    and `isDefEq` return identical results — so a table hit replays a
    producer set that is provably the gate loop's own output. Keying on
    `canonConcl` instead would let reduce-collisions smuggle in
    obligations whose survivor sets genuinely differ. -/
def canonKey (bound : Std.HashSet Name) (e : Expr) :
    MetaM ExprStructEq := do
  let e ← instantiateMVars e
  return ⟨(canonExpr bound e).run (0, {}, {}) |>.1⟩

/-- `stmt_q`: hash of the canonical normalized conclusion. -/
def stmtQ (c : ExprStructEq) : UInt64 := hash c

-- ---------------------------------------------------------------------------
-- The index.

/-- A producer reference: declaration name plus its ordinal in the
    environment-constants enumeration order. Ascending `ord` reproduces
    the legacy head-bucket scan order whenever the candidate set
    coincides. -/
abbrev ProdRef := Name × Nat

/-- One materialized entry — the serializable spine of a family. -/
structure Entry where
  name : Name
  ord  : Nat
  q    : UInt64
  keys : Array DiscrTree.Key
  deriving Repr

/-- A not-yet-materialized family member: stripped conclusion, leading
    binder count (the `synMatch` wildcard prefix), and its arity bucket
    key. Kept purely syntactic — no telescope, no normalization — so a
    pending member costs one `Expr` pointer until an obligation's
    `synMatch` gate promotes it. -/
structure PendEnt where
  ref   : ProdRef
  pst   : Expr
  nWild : Nat

/-- One head family: the two keyed structures over the producers whose
    stripped conclusion has the family's syntactic head and which have
    survived some obligation's syntactic gate, plus the still-pending
    syntactic members bucketed by conclusion arity. -/
structure Family where
  /-- exact-hash KV: `stmt_q` → producers (ascending ord). -/
  kv      : Std.HashMap UInt64 (Array ProdRef)
  /-- instance-match index: `Lean.Meta.DiscrTree` over producer
      conclusions, binders as `.star` wildcards. -/
  tree    : DiscrTree ProdRef
  /-- build-order entry list — the serializable spine. -/
  entries : Array Entry := #[]
  /-- pending members by `stripped.getAppNumArgs`; shrinks as
      obligations promote survivors into `kv`/`tree`/`entries`. -/
  pend    : Std.HashMap Nat (Array PendEnt) := {}

/-- A producer index over an environment snapshot. -/
structure ProducerIndex where
  /-- eager bucket map: syntactic conclusion head → producers in
      ascending enumeration order. -/
  heads    : NameMap (Array ProdRef)
  /-- producers with a non-constant stripped conclusion head
      (forall-, lambda-, or variable-headed). Never queried unless
      `withWild`. -/
  wildArr  : Array ProdRef
  /-- also fold `wildArr` producers into every materialized family
      (a superset of the legacy scan domain — off by default so the
      candidate set reproduces the legacy extractor byte-identically). -/
  withWild : Bool
  /-- number of theorems bucketed (diagnostics). -/
  nThms    : Nat
  /-- lazily materialized families, shared by every query of the run. -/
  fams     : IO.Ref (NameMap Family)

/-- Build the pending record for a bucketed producer, or `none` when
    the name no longer resolves to a theorem (stale cache entry). All
    work is syntactic: one `stripForallsN` and an arity bucket key. -/
def mkPendEnt (env : Environment) (ref : ProdRef) : Option PendEnt :=
  match env.find? ref.1 with
  | some (.thmInfo th) =>
      let (pst, nWild) := stripForallsN th.type
      some { ref, pst, nWild }
  | _ => none

/-- Bucket pending members by conclusion arity. -/
def pendBucket (pend : Std.HashMap Nat (Array PendEnt)) (pe : PendEnt) :
    Std.HashMap Nat (Array PendEnt) :=
  let a := pe.pst.getAppNumArgs
  pend.insert a ((pend.get? a |>.getD #[]).push pe)

/-- Fold entries into a `Family` over the given pending buckets
    (shared by `drain` promotion and `load?`). -/
def assembleFam (entries : Array Entry)
    (pend : Std.HashMap Nat (Array PendEnt) := {}) : Family :=
  entries.foldl (init := ⟨{}, {}, #[], pend⟩) fun f e =>
    let cur := f.kv.get? e.q |>.getD #[]
    { f with
      kv      := f.kv.insert e.q (cur.push (e.name, e.ord))
      tree    := f.tree.insertCore e.keys (e.name, e.ord)
      entries := f.entries.push e }

/-- Producer names must be author-named theorems: Lean-generated auxiliary
    declarations are not landable discharge, and their conclusion shapes
    (`Ctor.inj : C a = C b → a = b`, equation lemmas, match splitters) fan
    every Eq-headed obligation into recursive injectivity noise that only
    burns search fuel. Excluded last-component shapes: `.proof_N`,
    `.{_,}eq_N`, `.eq_def`, `._eq_def`, `._unfold`, `.splitter`,
    `.fun_induction`, `.fun_cases`, and ctor/rec aux `.inj`, `.injEq`,
    `.noConfusion`, `.noConfusionType`, `.sizeOf_spec`, `.brecOn`, `.below`,
    `.ibelow`, `.binductionOn`, `.toCtorIdx`, `.ctorIdx`. -/
def isAuxProducerName (n : Name) : Bool :=
  match n with
  | .str _ s =>
      s == "inj" || s == "injEq" || s == "sizeOf_spec" ||
      s == "noConfusion" || s == "noConfusionType" ||
      s == "brecOn" || s == "below" || s == "ibelow" ||
      s == "binductionOn" || s == "toCtorIdx" || s == "ctorIdx" ||
      s == "eq_def" || s == "_eq_def" || s == "_unfold" ||
      s == "sunfold" || s == "splitter" ||
      s == "fun_induction" || s == "fun_cases" ||
      (s.startsWith "proof_" && (s.drop 6).all Char.isDigit) ||
      (s.startsWith "_eq_" && (s.drop 4).all Char.isDigit) ||
      (s.startsWith "eq_" && (s.drop 3).all Char.isDigit)
  | _ => false

/-- Eager bucket pass: `conclHeadName` over every theorem (excluding
    structure projections — they eliminate the hypothesis rather than
    produce it — and compiler-auxiliary declarations, which fan Eq-headed
    obligations into injectivity noise; see `isAuxProducerName`).
    Syntactic only; `withWild` controls whether non-constant-headed
    theorems join query results later. -/
def build (env : Environment) (withWild : Bool := false) :
    IO ProducerIndex := do
  let mut heads : NameMap (Array ProdRef) := {}
  let mut wildArr : Array ProdRef := #[]
  let mut ord := 0
  for (n, ci) in SMap.toList env.constants do
    if let .thmInfo th := ci then
      if (env.getProjectionFnInfo? n).isSome || isAuxProducerName n then
        continue
      match conclHeadName th.type with
      | some h =>
          let cur := heads.find? h |>.getD #[]
          heads := heads.insert h (cur.push (n, ord))
      | none => wildArr := wildArr.push (n, ord)
      ord := ord + 1
  return { heads, wildArr, withWild, nThms := ord,
           fams := (← IO.mkRef {}) }

/-- Ensure a head family exists: bucket every member theorem
    *syntactically* (strip + arity) into `pend` and memoize the family.
    No telescope, `mkPath`, or `Meta.reduce` runs here — that cost is
    paid per obligation by `drain` for `synMatch` survivors only. With
    `withWild`, the wildcard bucket merges into every family's pending
    set (a superset of the legacy scan domain — off by default). -/
def materialize (idx : ProducerIndex) (h : Name) :
    MetaM (Family × Bool) := do
  match (← idx.fams.get).find? h with
  | some f => return (f, false)
  | none =>
      let env ← getEnv
      let refs :=
        ((idx.heads.find? h |>.getD #[]) ++
          (if idx.withWild then idx.wildArr else #[])).qsort
          fun a b => a.2 < b.2
      let mut pend : Std.HashMap Nat (Array PendEnt) := {}
      for r in refs do
        if let some pe := mkPendEnt env r then
          pend := pendBucket pend pe
      let fam := assembleFam #[] pend
      idx.fams.modify (·.insert h fam)
      return (fam, true)

/-- Obligation-directed materialization: scan the pending arity bucket
    matching `hconcl`, promote `synMatch` survivors into the keyed
    structures (telescope + `mkPath` + canonical hash each), and drop
    stale references. Returns the updated family, the number of pending
    members examined, and the number promoted. The gate applied here is
    the *same* `synMatch` the caller re-applies on proposed candidates,
    so every producer the legacy linear scan would have tried is
    guaranteed materialized before the tree/KV lookup runs. -/
def drain (idx : ProducerIndex) (fam0 : Family) (h : Name)
    (hconcl : Expr) : MetaM (Family × Nat × Nat) := do
  let arity := hconcl.getAppNumArgs
  match fam0.pend.get? arity with
  | none => return (fam0, 0, 0)
  | some pents =>
      let env ← getEnv
      let mut fam := fam0
      let mut keep : Array PendEnt := #[]
      let mut nMat := 0
      for pe in pents do
        if (synMatch pe.nWild pe.pst hconcl {}).isSome then
          match env.find? pe.ref.1 with
          | some (.thmInfo th) =>
              let (_, _, pconcl) ← Meta.forallMetaTelescope th.type
              let keys ← DiscrTree.mkPath pconcl dtConfig
              let canon ← canonConcl {} pconcl
              let e : Entry :=
                { name := pe.ref.1, ord := pe.ref.2,
                  q := stmtQ canon, keys := keys }
              let cur := fam.kv.get? e.q |>.getD #[]
              fam := { fam with
                kv      := fam.kv.insert e.q (cur.push (e.name, e.ord))
                tree    := fam.tree.insertCore e.keys (e.name, e.ord)
                entries := fam.entries.push e }
              nMat := nMat + 1
          | _ => pure ()
        else keep := keep.push pe
      fam := { fam with pend := fam.pend.insert arity keep }
      idx.fams.modify (·.insert h fam)
      return (fam, pents.size, nMat)

/-- Look up candidates for an obligation conclusion `hconcl`, where
    `bound` holds the obligation's own telescope variables. Returns the
    candidate producers sorted by ascending environment ordinal (the
    legacy head-bucket order), the per-channel hit flags, the canonical
    premise key (which the caller's memo table reuses), whether the head
    family was created by this call, and drain counters (pending
    examined / promoted). Non-constant-headed obligations have no
    candidates — the legacy scan's domain.

    The candidate union deliberately includes *every* materialized
    entry, not just KV/DiscrTree hits: the caller re-applies the legacy
    arity + `synMatch` gates plus `isDefEq`, so extras cost one cheap
    syntactic check each while the union guarantees the legacy
    candidate set is never under-approximated — the index proposes,
    the gates decide. -/
structure QueryOut where
  cands    : Array ProdRef
  kvHit    : Bool
  treeHit  : Bool
  canon    : ExprStructEq
  freshFam : Bool
  nPend    : Nat := 0
  nMat     : Nat := 0

def query (idx : ProducerIndex) (bound : Std.HashSet Name)
    (hconcl : Expr) : MetaM QueryOut := do
  let canon ← canonConcl bound hconcl
  match hconcl.getAppFn with
  | .const hn _ =>
      let (fam0, fresh) ← materialize idx hn
      let (fam, nPend, nMat) ← drain idx fam0 hn hconcl
      let exacts := fam.kv.get? (stmtQ canon) |>.getD #[]
      -- the tree query runs on the RAW conclusion, not the canonical
      -- representative: real obligation fvars are local-context-valid
      -- (wild placeholders would trip `unknown free variable`), and
      -- `Key.fvar` matches only stored `.star` children — the same
      -- rigid-binder matching the canonized form would give.
      let treeHits ← fam.tree.getMatch hconcl dtConfig
      let mut seen : Std.HashSet Name := {}
      let mut cands : Array ProdRef := #[]
      for p in fam.entries.map (fun e => (e.name, e.ord))
          ++ exacts ++ treeHits do
        if !seen.contains p.1 then
          seen := seen.insert p.1
          cands := cands.push p
      cands := cands.qsort fun a b => a.2 < b.2
      return { cands, kvHit := !exacts.isEmpty,
               treeHit := !treeHits.isEmpty, canon,
               freshFam := fresh, nPend, nMat }
  | _ =>
      return { cands := #[], kvHit := false, treeHit := false,
               canon := canon, freshFam := false }

-- ---------------------------------------------------------------------------
-- Content-addressed persistence.

/-- Hash of the environment snapshot: mixes every transitively imported
    module's `.olean` bytes. -/
def snapshotQ (env : Environment) : IO String := do
  let mut h : UInt64 := 5381
  for mod in env.allImportedModuleNames do
    let path ← Lean.findOLean mod
    let bytes ← IO.FS.readBinFile path
    h := mixHash h (mixHash (hash mod)
      (mixHash bytes.size.toUInt64 (hash bytes)))
  return toString h

/-- Lossless `Name` encoding. `toJson`/`fromJson?` round-trips through
    `String.toName`, which returns `anonymous` for `_private`/`_hyg`/`_@`
    names — silently discarding every macro-scoped private declaration.
    Component-wise encoding preserves `str`/`num` structure exactly. -/
def nameToJson (n : Name) : Json :=
  let rec go (m : Name) (acc : List Json) : List Json :=
    match m with
    | .anonymous => acc
    | .str p s => go p (Json.arr #[Json.str "s", Json.str s] :: acc)
    | .num p i => go p (Json.arr #[Json.str "n", toJson i] :: acc)
  Json.arr (go n []).toArray

def nameFromJson (j : Json) : Option Name := do
  let a ← j.getArr?.toOption
  a.foldlM (init := Name.anonymous) fun n c =>
    match c.getArr?.toOption |>.map (·.toList) with
    | some [Json.str "s", sj] => sj.getStr?.toOption |>.map n.str
    | some [Json.str "n", ij] => ij.getNat?.toOption |>.map n.num
    | _ => none

def keyToJson : DiscrTree.Key → Json
  | .const n a   => Json.arr #[Json.str "c", nameToJson n, toJson a]
  | .fvar id a   => Json.arr #[Json.str "f", nameToJson id.name, toJson a]
  | .lit (.natVal n) => Json.arr #[Json.str "ln", toJson n]
  | .lit (.strVal s) => Json.arr #[Json.str "ls", Json.str s]
  | .star        => Json.str "*"
  | .other       => Json.str "?"
  | .arrow       => Json.str "->"
  | .proj s i a  => Json.arr #[Json.str "p", nameToJson s, toJson i,
                               toJson a]

def keyFromJson (j : Json) : Option DiscrTree.Key :=
  match j with
  | .str "*"  => some .star
  | .str "?"  => some .other
  | .str "->" => some .arrow
  | _ =>
      match j.getArr? with
      | .error _ => none
      | .ok a =>
          match a.toList with
          | [Json.str "c", n, k] => do
              return .const (← nameFromJson n)
                (← k.getNat?.toOption)
          | [Json.str "f", n, k] => do
              return .fvar { name := (← nameFromJson n) }
                (← k.getNat?.toOption)
          | [Json.str "ln", k] =>
              k.getNat?.toOption |>.map fun n => .lit (.natVal n)
          | [Json.str "ls", k] =>
              k.getStr?.toOption |>.map fun s => .lit (.strVal s)
          | [Json.str "p", s, i, k] => do
              return .proj (← nameFromJson s)
                (← i.getNat?.toOption) (← k.getNat?.toOption)
          | _ => none

def cacheFile (dir : System.FilePath) (sq : String) : System.FilePath :=
  dir / s!"pidx-{sq}.json"

def refsToJson (refs : Array ProdRef) : Json :=
  Json.arr (refs.map fun (n, o) =>
    Json.arr #[nameToJson n, toJson o])

def refsFromJson (j : Json) : Option (Array ProdRef) := do
  let a ← j.getArr?.toOption
  a.mapM fun p => do
    match p.getArr?.toOption |>.map (·.toList) with
    | some [n, o] =>
        return (← nameFromJson n,
                ← o.getNat?.toOption)
    | _ => none

def entryToJson (e : Entry) : Json :=
  Json.mkObj [("name", nameToJson e.name), ("ord", toJson e.ord),
              ("q", Json.str (toString e.q)),
              ("keys", Json.arr (e.keys.map keyToJson))]

def entryFromJson (ej : Json) : Option Entry := do
  let n ← (ej.getObjVal? "name").toOption
    |>.bind nameFromJson
  let o ← (ej.getObjVal? "ord").toOption
    |>.bind (fun j => j.getNat?.toOption)
  let q ← (ej.getObjVal? "q").toOption
    |>.bind (fun j => j.getStr?.toOption)
    |>.bind (fun s => s.toNat?)
  let ks ← (ej.getObjVal? "keys").toOption
    |>.bind (fun j => j.getArr?.toOption)
  let mut keys : Array DiscrTree.Key := #[]
  for kj in ks do
    keys := keys.push (← keyFromJson kj)
  return { name := n, ord := o, q := q.toUInt64, keys := keys }

/-- Serialize the index: the eager bucket map plus every family
    materialized so far (cold families need no storage — they rebuild
    on demand). File: `<dir>/pidx-<snapshot_q>.json`. -/
def save (idx : ProducerIndex) (sq : String) (dir : System.FilePath) :
    IO Unit := do
  IO.FS.createDirAll dir
  let mut headsJ : Array Json := #[]
  for (h, refs) in idx.heads do
    headsJ := headsJ.push
      (Json.arr #[nameToJson h, refsToJson refs])
  let fams ← idx.fams.get
  let mut famsJ : Array Json := #[]
  for (h, fam) in fams do
    famsJ := famsJ.push
      (Json.arr #[nameToJson h, Json.arr (fam.entries.map entryToJson)])
  let doc := Json.mkObj [
    ("v", toJson (4 : Nat)),
    ("snapshot_q", Json.str sq),
    ("heads", Json.arr headsJ),
    ("wild", refsToJson idx.wildArr),
    ("n_thms", toJson idx.nThms),
    ("fams", Json.arr famsJ)]
  IO.FS.writeFile (cacheFile dir sq) (doc.pretty ++ "\n")

/-- Load a persisted index for `sq`, or `none` if absent/malformed or
    if a recorded producer no longer resolves to a theorem in `env`
    (stale snapshot). Materialized families reassemble from their
    stored key arrays — no normalization runs on a warm load. -/
def load? (env : Environment) (sq : String) (dir : System.FilePath)
    (withWild : Bool := false) : IO (Option ProducerIndex) := do
  let path := cacheFile dir sq
  if !(← path.pathExists) then return none
  match Json.parse (← IO.FS.readFile path) with
  | .error _ => return none
  | .ok doc =>
      let some v := (doc.getObjVal? "v").toOption
          |>.bind (fun j => j.getNat?.toOption)
        | return none
      if v != 4 then return none
      let some sq' := (doc.getObjVal? "snapshot_q").toOption
          |>.bind (fun j => j.getStr?.toOption)
        | return none
      if sq' != sq then return none
      let some headsJ := (doc.getObjVal? "heads").toOption
          |>.bind (fun j => j.getArr?.toOption)
        | return none
      let some wildJ := (doc.getObjVal? "wild").toOption
        | return none
      let some nThms := (doc.getObjVal? "n_thms").toOption
          |>.bind (fun j => j.getNat?.toOption)
        | return none
      let mut heads : NameMap (Array ProdRef) := {}
      for hj in headsJ do
        match hj.getArr?.toOption |>.map (·.toList) with
        | some [h, rs] =>
            let some h' := nameFromJson h
              | return none
            let some refs := refsFromJson rs
              | return none
            heads := heads.insert h' refs
        | _ => return none
      let some wildArr := refsFromJson wildJ | return none
      -- validate: every recorded producer must still be a theorem
      let mut nSeen := 0
      for (_, refs) in heads do
        for (n, _) in refs do
          match env.find? n with
          | some (.thmInfo _) => nSeen := nSeen + 1
          | _ => return none
      for (n, _) in wildArr do
        match env.find? n with
        | some (.thmInfo _) => nSeen := nSeen + 1
        | _ => return none
      if nSeen != nThms then return none
      let mut fams : NameMap Family := {}
      match (doc.getObjVal? "fams").toOption
          |>.bind (fun j => j.getArr?.toOption) with
      | none => pure ()
      | some fjs =>
          for fj in fjs do
            match fj.getArr?.toOption |>.map (·.toList) with
            | some [h, es] =>
                let some h' := nameFromJson h | return none
                let some esArr := es.getArr?.toOption | return none
                let mut entries : Array Entry := #[]
                for ej in esArr do
                  let some e := entryFromJson ej | return none
                  entries := entries.push e
                -- rebuild the pending tail: every bucketed ref that was
                -- never promoted re-enters `pend` syntactically
                let matSet := entries.foldl
                  (init := ({} : Std.HashSet Name))
                  fun s e => s.insert e.name
                let mut pend : Std.HashMap Nat (Array PendEnt) := {}
                for r in (heads.find? h' |>.getD #[])
                    ++ (if withWild then wildArr else #[]) do
                  if !matSet.contains r.1 then
                    if let some pe := mkPendEnt env r then
                      pend := pendBucket pend pe
                fams := fams.insert h' (assembleFam entries pend)
            | _ => return none
      return some { heads, wildArr, withWild, nThms,
                    fams := (← IO.mkRef fams) }

end ProducerIndex