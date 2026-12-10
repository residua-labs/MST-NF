import Lean
import Lean.Data.Json
import Lean.Util.CollectAxioms
import ProducerIndex
import algorithms.ResiduaRCCProofCarryingOutcome

/-!
# ClaimsGraph — component claims extraction and RCC normalization

Generic extractor: turns a component's committed code into an RCC graph and
runs `ResiduaRCCFormalCore.normalize` over each release root. The component
descriptor is a milestones-style JSON file (see docs/claims-graph/README.md).

No host code: this is in-repo Lean. Resolution is measurement over committed
data (git tree, receipts, catalog, the compiled Lean environment); the RCC
normalizer computes the verdict. A work package whose acceptance is not yet
expressed as resolvable code is reported as the `[acceptance_not_encoded]` gap.

Usage:
  lake env lean --run scripts/ClaimsGraph.lean -- \
    <plan.json> <repo-root> <out-verdicts.json>
-/

open Lean Residua.RCC

namespace ClaimsGraph

-- ---------------------------------------------------------------------------
-- Node model: a measured evidence node.

inductive ResKind where
  | resolved        -- evidence mechanically verified
  | openGap         -- resolvable work, currently failing / not encoded
  | externalAwait   -- dependency outside this component
  | refuted         -- premise mechanically refuted (sealed theorem concluding `False`)
  | haltNode        -- malformed evidence description
  deriving DecidableEq, Repr

structure EvNode where
  wpId : String
  kind : String
  ident : String
  res : ResKind
  reason : String
  deriving Repr

-- ---------------------------------------------------------------------------
-- RCC instantiation over `ProofCarryingOutcome.BranchSystem`: every outcome
-- carries a certificate packet. An `.advanced` edge's certificate is the
-- measured evidence node itself; `Await`'s certificate is the frontier list.
-- A premise with no sealed producer is simply an open node — RCC cannot
-- build the certificate, so the verdict is Await (CertReach gap).

structure CState where
  pending : List EvNode
  closedN : List EvNode
  gaps : List EvNode
  awaits : List EvNode
  deriving Repr

namespace CState

def measure (s : CState) : Nat := s.pending.length

/-- Consume one node into its resolved bucket.  The worklist pop is kept
    outside the `res` match so `(bump s res n rest).pending` reduces to
    `rest` definitionally — the certified-decrease proof depends on it. -/
def bumpBuckets (s : CState) (res : ResKind) (n : EvNode) : CState :=
  match res with
  | .resolved      => { s with closedN := n :: s.closedN }
  | .openGap       => { s with gaps := n :: s.gaps }
  | .externalAwait => { s with awaits := n :: s.awaits }
  | .refuted       => { s with gaps := n :: s.gaps }
  | .haltNode      => { s with gaps := n :: s.gaps }

def bump (s : CState) (res : ResKind) (n : EvNode) (rest : List EvNode) : CState :=
  { bumpBuckets s res n with pending := rest }

/-- Terminal packet: inhabited only when the worklist, gaps and awaits are
    all empty — constructed by the reader, never asserted. -/
structure ClosedPacket (s : CState) : Type where
  pendNil : s.pending = []
  gapsNil : s.gaps = []
  awaitsNil : s.awaits = []

/-- Advance certificate for one resolution edge: the evidence node consumed
    (carrying its measured verdict in `res`/`reason`) and the worklist tail. -/
structure AdvPacket (before after : CState) : Type where
  node : EvNode
  pendingTail : before.pending = node :: after.pending

/-- Wake certificate: pending exhausted; the packet carries the open frontier. -/
structure WakePacket (s : CState) : Type where
  pendingExhausted : s.pending = []
  frontier : List EvNode
  frontierEq : frontier = s.gaps ++ s.awaits

def closedAt : (s : CState) → Option (ClosedPacket s)
  | ⟨[], _, [], []⟩ => some ⟨rfl, rfl, rfl⟩
  | _ => none

def advanceAt (s : CState) :
    Option (ProofCarryingOutcome.CertifiedAdvance CState measure AdvPacket s) :=
  match h : s.pending with
  | [] => none
  | n :: rest =>
      some { next := bump s n.res n rest,
             certificate := { node := n, pendingTail := h },
             decreases := by
               show rest.length < s.pending.length
               rw [h]
               exact Nat.lt_succ_self _ }

def wakeAt (s : CState) : Option (WakePacket s) :=
  match h : s.pending with
  | [] =>
      match s.gaps, s.awaits with
      | [], [] => none
      | _, _ => some ⟨h, s.gaps ++ s.awaits, rfl⟩
  | _ => none

/-- No migration in this instantiation; halt is unreachable (`pending ≠ []`
    always advances; `pending = []` either closes or wakes). -/
def system : Residua.RCC.ProofCarryingOutcome.BranchSystem where
  State := CState
  measure := measure
  ClosedPacket := ClosedPacket
  AdvancePacket := AdvPacket
  WakePacket := WakePacket
  MigrationPacket := fun _ => Empty
  HaltPacket := fun _ => Unit
  closedAt := closedAt
  advanceAt := advanceAt
  wakeAt := wakeAt
  migrationAt := fun _ => none
  haltAt := fun _ => ()

def normalizeRelease (nodes : List EvNode) :
    Residua.RCC.ProofCarryingOutcome.NormalizeOutcome system :=
  Residua.RCC.ProofCarryingOutcome.normalize system
    { pending := nodes, closedN := [], gaps := [], awaits := [] }

end CState

-- ---------------------------------------------------------------------------
-- IO measurement over committed data.

def firstSome (xs : List (Option String)) : Option String :=
  xs.find? (·.isSome) |>.join

def gitArgs (repo : String) (args : List String) : IO UInt32 := do
  let ch ← IO.Process.spawn
    ({ cmd := "git", args := (["-C", repo] ++ args).toArray }
      : IO.Process.SpawnArgs)
  ch.wait

def gitInTree (repo path : String) : IO Bool :=
  return (← gitArgs repo ["cat-file", "-e", s!"HEAD:{path}"]) == 0

def gitAncestor (repo sha target : String) : IO Bool :=
  return (← gitArgs repo ["merge-base", "--is-ancestor", sha, target]) == 0

def gitSha (repo arg : String) : IO String := do
  let out ← IO.Process.output
    ({ cmd := "git", args := #["-C", repo, "rev-parse", arg] }
      : IO.Process.SpawnArgs)
  return out.stdout.trim

def gitHashFile (path : String) : IO String := do
  let out ← IO.Process.output
    ({ cmd := "git", args := #["hash-object", path] } : IO.Process.SpawnArgs)
  return out.stdout.trim

def readJsonFile (path : String) : IO (Except String Json) := do
  try return Lean.Json.parse (← IO.FS.readFile path)
  catch e => return .error s!"{e}"

def jget (j : Json) (key : String) : Option Json :=
  j.getObjVal? key |>.toOption

def jnat (j : Json) : Option Nat := j.getNat? |>.toOption
def jbool (j : Json) : Option Bool := j.getBool? |>.toOption
def jstr (j : Json) : Option String := j.getStr? |>.toOption
def jarr (j : Json) : Option (Array Json) := j.getArr? |>.toOption

def jstrF (j : Json) (k : String) : Option String := jget j k |>.bind jstr
def jnatF (j : Json) (k : String) : Option Nat := jget j k |>.bind jnat

-- ---------------------------------------------------------------------------
-- Axiom policy: the set of axioms the seal audit permits.
--
-- `strict` is the trusted-base set for this repository's own claims (the D4
-- decision): a producer may rely only on `{propext, Quot.sound}` —
-- `Classical.choice` is NOT admitted for our own proofs. `classical`
-- reproduces the pre-policy generic seal (`{propext, Classical.choice,
-- Quot.sound}`), retained as a named preset for external corpora whose
-- axioms are declared. `{"allow": [...]}` declares an absolute set.
--
-- Resolution: `evidence[].axiom_policy` → `work_packages[].axiom_policy` →
-- plan `axiom_policy` → `strict`. A malformed policy value halts the claim
-- it is attached to; a malformed plan-level value refuses the run. The
-- verdict's `inputs.axiom_policy` records the resolved plan policy and
-- `inputs.axiom_policies_used` every distinct policy actually applied.

structure AxiomPolicy where
  tag : String
  allow : List Name

def AxiomPolicy.strict : AxiomPolicy :=
  { tag := "strict", allow := [`propext, `Quot.sound] }

def AxiomPolicy.classical : AxiomPolicy :=
  { tag := "classical", allow := [`propext, `Quot.sound, `Classical.choice] }

def parseAxiomPolicy (j : Json) : Except String AxiomPolicy :=
  match jstr j with
  | some "strict" => .ok AxiomPolicy.strict
  | some "classical" => .ok AxiomPolicy.classical
  | some s => .error s!"unknown axiom_policy preset \"{s}\""
  | none =>
      match jget j "allow" |>.bind jarr with
      | some as =>
          let names := as.toList.map jstr
          if names.any (·.isNone) then
            .error "axiom_policy.allow entries must be strings"
          else
            .ok { tag := "custom",
                  allow := (names.filterMap id).map (·.toName) }
      | none =>
          .error "axiom_policy must be a preset name or {\"allow\":[...]}"

def AxiomPolicy.toJson (p : AxiomPolicy) : Json :=
  Json.mkObj [
    ("name", Json.str p.tag),
    ("allow", Json.arr
      (p.allow.toArray.map fun n => Json.str (toString n)))]

/-- Effective policy for one evidence item: the item's own `axiom_policy`
    field when present, else the claim's (work-package) already-resolved
    policy. -/
def evPolicy (wpPol : AxiomPolicy) (ev : Json) : Except String AxiomPolicy :=
  match jget ev "axiom_policy" with
  | none => .ok wpPol
  | some j => parseAxiomPolicy j

/-- De-dup on (tag, allow) — used to list every distinct policy a run
    actually applied in `inputs.axiom_policies_used`. -/
def polInsert (acc : List AxiomPolicy) (p : AxiomPolicy) : List AxiomPolicy :=
  if acc.any (fun q => q.tag == p.tag && q.allow == p.allow) then acc
  else p :: acc

def jpath (j : Json) (dots : String) : Option Json :=
  (dots.split (· == '.')).foldl (fun acc k => acc.bind (jget · k)) (some j)

def countLinesContaining (s sub : String) : Nat :=
  (s.split (· == '\n')).filter (fun l => (l.splitOn sub).length > 1) |>.length

def cmpOp (op : String) : Nat → Nat → Bool :=
  match op with
  | "ge" => (· ≥ ·) | "le" => (· ≤ ·) | "gt" => (· > ·)
  | "lt" => (· < ·) | "eq" => (· == ·) | "ne" => (· != ·)
  | _ => fun _ _ => false

/-- Shared environment cache: `importModules` of the same module is
    deterministic, so one import per module per run suffices — resolution
    output is unchanged; only the IO cost of re-reading oleans is removed. -/
abbrev EnvCache := IO.Ref (List (String × Environment))

def envOfModule (envCache : EnvCache) (mod : String) : IO Environment := do
  match (← envCache.get).lookup mod with
  | some e => return e
  | none =>
      let e ← Lean.importModules
        #[{ module := mod.toName, runtimeOnly := false }]
        ({} : Lean.Options) 0
      envCache.modify ((mod, e) :: ·)
      return e

def resolveTheorem (envCache : EnvCache) (pol : AxiomPolicy) (ev : Json) :
    IO (ResKind × String) := do
  let some mod := jstrF ev "module"
    | return (.haltNode, "theorem evidence requires module")
  let some name := jstrF ev "name"
    | return (.haltNode, "theorem evidence requires name")
  try
    let env ← envOfModule envCache mod
    let declName := name.toName
    if !(env.contains declName) then
      return (.openGap, s!"declaration {name} absent (module {mod})")
    match env.find? declName with
    | some (.thmInfo _) =>
        let (_, st) := ((CollectAxioms.collect declName).run env).run {}
        let bad := st.axioms.toList.filter (fun a => !(pol.allow.contains a))
        if bad.isEmpty
        then return (.resolved,
          s!"theorem verified, axioms ⊆ {pol.allow} (policy {pol.tag})")
        else return (.openGap,
          s!"disallowed axioms {bad} under axiom_policy {pol.tag} {pol.allow}")
    | some _ => return (.openGap, s!"{name} exists but is not a theorem")
    | none => return (.openGap, s!"declaration {name} absent")
  catch e =>
    return (.openGap, s!"module {mod} not importable: {e}")

def resolveSealed (repo : String) (ev : Json) : IO (ResKind × String) := do
  let some rel := jstrF ev "receipt"
    | return (.haltNode, "sealed_belief requires receipt")
  match ← readJsonFile s!"{repo}/{rel}" with
  | .error e => return (.openGap, s!"receipt unreadable {rel}: {e}")
  | .ok j =>
      let b := jget j "build"
      let sealed := (b.bind fun x => jget x "sealed").bind jbool |>.getD false
      let nc := (b.bind fun x => jget x "n_corpus").bind jnat |>.getD 0
      let na := (b.bind fun x => jget x "n_agrees").bind jnat |>.getD 0
      let nd := (b.bind fun x => jget x "n_mutant_divergences").bind jnat |>.getD 0
      let cc := (jget j "closure_claim").bind jnat |>.getD 1
      if !sealed then return (.openGap, s!"{rel} not sealed")
      if nc == 0 || na != nc then return (.openGap, s!"{rel} corpus {na}/{nc}")
      if nd == 0 then return (.openGap, s!"{rel} zero mutant divergence")
      if cc != 0 then return (.openGap, s!"{rel} closure_claim={cc}")
      return (.resolved, s!"sealed {na}/{nc}, {nd} divergences")

def resolveMeasure (repo : String) (ev : Json) : IO (ResKind × String) := do
  let some rel := jstrF ev "path"
    | return (.haltNode, "measure requires path")
  let op := jstrF ev "op" |>.getD "ge"
  let some bound := jnatF ev "value"
    | return (.haltNode, "measure requires value")
  if let some sub := jstrF ev "grep_count" then
    if !(← gitInTree repo rel) then return (.openGap, s!"file missing {rel}")
    let n := countLinesContaining (← IO.FS.readFile s!"{repo}/{rel}") sub
    if cmpOp op n bound
    then return (.resolved, s!"grep({sub})={n} {op} {bound}")
    else return (.openGap, s!"grep({sub})={n} fails {op} {bound}")
  else match ← readJsonFile s!"{repo}/{rel}" with
  | .error e => return (.openGap, s!"measure file unreadable {rel}: {e}")
  | .ok j =>
      if let some f := jstrF ev "field" then
        match (jpath j f).bind jnat with
        | some n =>
            if cmpOp op n bound
            then return (.resolved, s!"{f}={n} {op} {bound}")
            else return (.openGap, s!"{f}={n} fails {op} {bound}")
        | none => return (.openGap, s!"field {f} absent in {rel}")
      else match jarr j with
      | some a =>
          let n := a.size
          if cmpOp op n bound
          then return (.resolved, s!"count={n} {op} {bound}")
          else return (.openGap, s!"count={n} fails {op} {bound}")
      | none => return (.openGap, s!"{rel} not a JSON array")

/-- A refutation-shaped theorem: binders and hypotheses stripped, the
    conclusion is literally `False` (`¬P`, `P → False`, `∀…, P → False` all
    reduce to this). The theorem's negated/hypothesised parts are the refuted
    premise. -/
partial def refutationShape (T : Expr) : Bool :=
  match T with
  | .forallE _ _ b _ => refutationShape b
  | .const ``False _ => true
  | .app (.const ``Not _) _ => true
  | _ => false

/-- `premise_refuted` evidence: the named declaration must be a sealed theorem
    of refutation shape. The node reports `.refuted` — decided-dead, strictly
    stronger than an open gap — and still lands on the frontier: a refuted
    premise never closes, so the release stays `Await`. -/
def resolveRefuted (envCache : EnvCache) (pol : AxiomPolicy) (ev : Json) :
    IO (ResKind × String) := do
  let some mod := jstrF ev "module"
    | return (.haltNode, "premise_refuted requires module")
  let some name := jstrF ev "name"
    | return (.haltNode, "premise_refuted requires name")
  try
    let env ← envOfModule envCache mod
    let declName := name.toName
    if !(env.contains declName) then
      return (.openGap, s!"refutation {name} absent (module {mod})")
    match env.find? declName with
    | some (.thmInfo th) =>
        if !refutationShape th.type then
          return (.haltNode,
            s!"{name} conclusion is not False — not a refutation")
        let (_, st) := ((CollectAxioms.collect declName).run env).run {}
        let bad := st.axioms.toList.filter (fun a => !(pol.allow.contains a))
        if !bad.isEmpty then
          return (.haltNode,
            s!"refutation {name} has disallowed axioms {bad} \
              under axiom_policy {pol.tag} {pol.allow}")
        let prem := jstrF ev "premise" |>.getD ""
        let note := jstrF ev "superseded_by" |>.map (s!" — superseded by {·}")
          |>.getD ""
        return (.refuted,
          s!"premise refuted by {name} (axioms ⊆ {pol.allow}, \
             policy {pol.tag})" ++
            (if prem.isEmpty then "" else s!": {prem}") ++ note)
    | some _ => return (.openGap, s!"{name} exists but is not a theorem")
    | none => return (.openGap, s!"refutation {name} absent")
  catch e =>
    return (.openGap, s!"module {mod} not importable: {e}")

def resolveNode (repo : String) (catNames : List String) (envCache : EnvCache)
    (pol : AxiomPolicy) (wpId : String) (ev : Json) : IO EvNode := do
  let kind := jstrF ev "kind" |>.getD ""
  let ident := firstSome [jstrF ev "path", jstrF ev "receipt",
    jstrF ev "name", jstrF ev "sha"] |>.getD kind
  match kind with
  | "file" =>
      match jstrF ev "path" with
      | some p =>
          if ← gitInTree repo p then
            return { wpId, kind, ident := p, res := .resolved, reason := "in tree" }
          else
            return { wpId, kind, ident := p, res := .openGap, reason := "file missing" }
      | none => return { wpId, kind, ident, res := .haltNode, reason := "no path" }
  | "theorem" =>
      let (r, why) ← resolveTheorem envCache pol ev
      return { wpId, kind, ident, res := r, reason := why }
  | "merged_pr" =>
      match jstrF ev "sha", jnatF ev "pr" with
      | some sha, some pr =>
          if ← gitAncestor repo sha "origin/main" then
            return { wpId, kind, ident := s!"#{pr} {sha}", res := .resolved,
                     reason := "ancestor of main" }
          else
            return { wpId, kind, ident := s!"#{pr} {sha}", res := .openGap,
                     reason := "not merged to main" }
      | _, _ => return { wpId, kind, ident, res := .haltNode, reason := "needs sha+pr" }
  | "sealed_belief" =>
      let (r, why) ← resolveSealed repo ev
      return { wpId, kind, ident, res := r, reason := why }
  | "measure" =>
      let (r, why) ← resolveMeasure repo ev
      return { wpId, kind, ident, res := r, reason := why }
  | "external_await" =>
      let nm := jstrF ev "name" |>.getD ident
      return { wpId, kind, ident := nm, res := .externalAwait,
               reason := jstrF ev "reason" |>.getD "external dependency" }
  | "gap" =>
      let nm := jstrF ev "name" |>.getD ident
      return { wpId, kind := "acceptance_not_encoded", ident := nm, res := .openGap,
               reason := "acceptance clause not expressed as code" }
  | "residue_present" =>
      let some nm := jstrF ev "name"
        | return { wpId, kind, ident, res := .haltNode, reason := "needs name" }
      if catNames.contains nm then
        return { wpId, kind, ident := nm, res := .resolved, reason := "residue registered" }
      else
        return { wpId, kind, ident := nm, res := .openGap, reason := "residue absent" }
  | "premise_refuted" =>
      let (r, why) ← resolveRefuted envCache pol ev
      return { wpId, kind, ident, res := r, reason := why }
  | _ =>
      return { wpId, kind, ident, res := .haltNode,
               reason := s!"unknown evidence kind {kind}" }

-- ---------------------------------------------------------------------------
-- Residue auto-attach: GAP residues (by what the residue IS, see `isGapResidue`)
-- whose anchors land inside a WP's evidence path prefixes become named gaps on
-- that WP.

def evPaths (evs : Array Json) : List String :=
  evs.toList.filterMap fun ev =>
    (jstrF ev "path").orElse (fun _ => jstrF ev "receipt")

/-- two-component prefix: apps/<dir>/ or research/<dir>/ or scm/<dir>/ or lean/<dir>/ -/
def dirPrefix (p : String) : String :=
  match p.split (· == '/') with
  | a :: b :: _ => s!"{a}/{b}/"
  | _ => s!"{p}/"

/-- A catalog entry is a GAP residue iff its status is not a retired one
(closed / superseded / resolved / retracted / realized, any suffix) AND
(status is `open`, or kind is `open-marker` / `probe` / `named-future`).
`status: active` alone only says the residue is live/raisable; designed
refusals (kind `value`, `runtime`, `program`, ...) are answers, not gaps. -/
def isGapResidue (e : Json) : Bool :=
  let st := (jget e "status" |>.bind jstr |>.getD "").toLower
  let kind := jget e "kind" |>.bind jstr |>.getD ""
  let retired := ["closed", "superseded", "resolved", "retracted", "realized"]
    |>.any (st.startsWith ·)
  !retired && (st == "open" || st.startsWith "open " ||
    ["open-marker", "probe", "named-future"].contains kind)

def catalogGapAnchors (cat : Json) (prefixes : List String) : List (String × String) :=
  match jget cat "entries" |>.bind jarr with
  | none => []
  | some es =>
      es.toList.filterMap fun e =>
        if !isGapResidue e then none
        else
          let nm := jget e "name" |>.bind jstr |>.getD "?"
          let anchors : List String :=
            match jget e "anchors" |>.bind jarr with
            | some as =>
                as.toList.filterMap fun a =>
                  jget a "file" |>.bind jstr
            | none => []
          let rb : List String :=
            match jget e "raised_by" |>.bind jarr with
            | some rs => rs.toList.filterMap jstr
            | none => []
          let hits := (anchors ++ rb).filter fun f =>
            prefixes.any (f.startsWith ·)
          if hits.isEmpty then none else
            match hits with
            | h :: _ => some (nm, h)
            | [] => none

-- ---------------------------------------------------------------------------
-- Producer check: for every open hypothesis of a root theorem (including
-- nested premises inside premise structures), search the environment for a
-- sealed theorem whose conclusion unifies with it. No producer emits the named
-- residue `[premise_no_producer]` carrying the hypothesis. A producer whose
-- own Prop premises are open recurses into them.

def runMeta (env : Environment) (m : MetaM α) : IO α := do
  let m' : MetaM (Except String α) :=
    try pure (.ok (← m))
    catch e =>
      let s ← e.toMessageData.toString
      pure (.error s)
  let opts : Options := ({} : Options).setNat `maxHeartbeats 0
  let eio : EIO Exception ((Except String α) × Core.State) :=
    ((m'.run' {} {}).run
      { fileName := "<claims-graph>", fileMap := default,
        options := opts }) { env := env }
  let res ← ((try
        pure (Sum.inl ((← eio).1))
      catch e => pure (Sum.inr e)
      : EIO Exception ((Except String α) ⊕ Exception)).toIO
        (fun _ => IO.userError "runMeta: unreachable"))
  match res with
  | .inl (.ok a) => return a
  | .inl (.error s) => throw (IO.userError s!"meta failed: {s}")
  | .inr e =>
      let s ← e.toMessageData.toString
      throw (IO.userError s!"meta failed (outer): {s}")

/-- Sealed-producer audit, memoized: `CollectAxioms.State.visited` carries
    the shared transitive closure so repeated audits of shared dependencies
    are near-free. Sound to share `visited` only because `allow` is fixed
    for the state's lifetime — the caller creates a fresh state per
    evidence item, and the policy is per-item. -/
def sealedCheck (env : Environment) (st : CollectAxioms.State)
    (allow : List Name) (decl : Name) : Bool × CollectAxioms.State :=
  if st.visited.contains decl then (true, st)
  else
    let ((), st') := ((CollectAxioms.collect decl).run env).run st
    if (st'.axioms.toList.filter (fun a => !(allow.contains a))).isEmpty then
      -- merge: this closure is clean, so its visited set is safe to share
      (true, st')
    else
      -- discard: keep a bad decl's subdag re-traversable so a later
      -- candidate reaching the same subdag re-discovers the bad axioms
      (false, st)

/-- Cycle-guard set: structural `Expr` keys (`ExprStructEq`), never
    pretty-printed text. `toString` on large dependent types was both the
    cost and a coarser-than-intended equality. -/
abbrev PremSet := Std.HashSet ExprStructEq

/-- A' memo table: canonical normalized leaf conclusion → the confirmed
    producer names for that leaf (the gate loop's output, in try order).
    Tabling at the *producer-confirmation boundary* — never the
    sub-graph boundary: a replayed sub-graph would inject the original
    walk's `seen`/fuel/seal context into a different frontier and change
    verdicts, while re-deriving `pts` per hit through the same capped
    `isDefEq` is exactly what the un-tabled scan does. Deterministic in
    `hconcl`, so the cache replays the search's *result*, not its
    work — downstream seal checks and recursion proceed identically.
    The table is per-environment: producer validity is env-relative,
    and the caller keeps it inside the per-module cache entry. -/
abbrev PremTable := IO.Ref (Std.HashMap ExprStructEq (List Name))

/-- A' search statistics — the raw fields of the phase report. -/
structure IdxStats where
  leaves : Nat := 0
  kvHits : Nat := 0
  treeHits : Nat := 0
  misses : Nat := 0
  confirmsOk : Nat := 0
  confirmsFail : Nat := 0
  confirmsCapped : Nat := 0
  tableHits : Nat := 0
  famsBuilt : Nat := 0
  pendChecked : Nat := 0
  matRefs : Nat := 0

/-- Heartbeat cap for each `isDefEq` confirmation — Lean's own default
    (200k). Capped confirmations are counted and rolled back, never
    silenced: they show up in `--stats` as `confirms_capped`. -/
def confirmBeats : Nat := 200000

mutual

partial def walkPrem (env : Environment)
    (idx : ProducerIndex.ProducerIndex)
    (table : PremTable) (stats : IO.Ref IdxStats)
    (elog : IO.Ref (List (String × String)))
    (pol : AxiomPolicy)
    (wp path : String) (T : Expr) (seen : PremSet)
    (sealSt : CollectAxioms.State) (fuel : IO.Ref Nat) (depth : Nat)
    : MetaM (List EvNode × PremSet × CollectAxioms.State) := do
  let f ← fuel.get
  if f == 0 then
    return ([{ wpId := wp, kind := "premise_fuel", ident := path,
               res := .openGap,
               reason := "premise search fuel exhausted (bounded expansion)" }],
            seen, sealSt)
  fuel.set (f - 1)
  if depth > 8 then
    return ([{ wpId := wp, kind := "premise_depth", ident := path,
               res := .openGap, reason := "premise recursion depth cap" }],
            seen, sealSt)
  Meta.forallTelescope T fun hargs hconcl => do
    -- cycle guard: an obligation already on the path cannot justify itself
    let key : ExprStructEq := ⟨hconcl⟩
    if seen.contains key then
      return ([{ wpId := wp, kind := "premise_cycle", ident := path,
                 res := .openGap,
                 reason := s!"obligation reachable only via itself: {hconcl}" }],
              seen, sealSt)
    let seen := seen.insert key
    let bound := hargs.foldl (init := ({} : Std.HashSet Name))
      fun s a => s.insert a.fvarId!.name
    walkPremGo env idx table stats elog pol wp path T
      hargs hconcl bound seen sealSt fuel depth

partial def walkPremGo (env : Environment)
    (idx : ProducerIndex.ProducerIndex)
    (table : PremTable) (stats : IO.Ref IdxStats)
    (elog : IO.Ref (List (String × String)))
    (pol : AxiomPolicy)
    (wp path : String) (T : Expr) (hargs : Array Expr) (hconcl : Expr)
    (bound : Std.HashSet Name)
    (seen : PremSet) (sealSt : CollectAxioms.State)
    (fuel : IO.Ref Nat) (depth : Nat)
    : MetaM (List EvNode × PremSet × CollectAxioms.State) := do
    -- (a) premise structure in Prop: decompose into named fields
    let mut structRes :
        Option (List EvNode × PremSet × CollectAxioms.State) := none
    match hconcl.getAppFn with
    | .const sn _ =>
        if Lean.isStructure env sn && (← Meta.isProp hconcl) then
          let fields := Lean.getStructureFields env sn
          let ctor := Lean.getStructureCtor env sn
          let r ← Meta.forallTelescope ctor.type fun cargs _ => do
            let np := ctor.numParams
            let instArgs := hconcl.getAppArgs
            let mut nodes : List EvNode := []
            let mut seen' := seen
            let mut st' := sealSt
            for i in [:fields.size] do
              let fb := cargs[np + i]!
              let fty ← Meta.inferType fb
              let spec := fty.replaceFVars
                (cargs.extract 0 np) (instArgs.extract 0 np)
              let premT ← Meta.mkForallFVars hargs spec
              let (ns, s', t') ← walkPrem env idx table stats elog pol wp
                s!"{path}.{fields[i]!}" premT seen' st' fuel (depth + 1)
              nodes := ns ++ nodes
              seen' := s'
              st' := t'
            return (nodes, seen', st')
          structRes := some r
    | _ => pure ()
    match structRes with
    | some r => return r
    | none => pure ()
    -- (b) leaf premise: A' indexed producer search.
    -- Pass 1 (cheap): exact-hash KV + DiscrTree lookup, then one `isDefEq`
    -- confirmation (heartbeat-capped) per surviving candidate.
    -- Pass 2 (expensive): memoized axiom seal + premise recursion, only on
    -- sealed matches, capped — a premise without a sealed producer is the
    -- CertReach gap RCC cannot build a certificate for.
    -- A' tabling: `canonKey` (no reduction) means a table hit fires
    -- only on an alpha/meta-renaming of a prior obligation — a relation
    -- under which `synMatch`/`isDefEq` return identical results. The
    -- stored value is the *synMatch-survivor* names in gate order; the
    -- hit path replays the per-survivor body verbatim (same telescope,
    -- same capped isDefEq, same get/set discipline) so the metavariable
    -- allocation sequence — hence every `?_uniq.N` printed downstream —
    -- is identical to the un-indexed scan's.
    let pkey ← ProducerIndex.canonKey bound hconcl
    let cached ← table.get
    let mut hits : List (Name × Array Expr) := []
    match cached.get? pkey with
    | some survs =>
        stats.modify fun s => { s with
          leaves := s.leaves + 1,
          tableHits := s.tableHits + 1 }
        for pn in survs do
          match env.find? pn with
          | some (.thmInfo pthm) =>
              let s0 ← get
              let (pargs, _bi, pconcl) ←
                Meta.forallMetaTelescope pthm.type
              let ok ←
                tryCatchRuntimeEx
                  (Core.withCurrHeartbeats do
                    withTheReader Core.Context
                      (fun c => { c with maxHeartbeats := confirmBeats })
                      (Meta.isDefEq pconcl hconcl))
                  fun ex => do
                    if ex.isMaxHeartbeat then
                      stats.modify fun s =>
                        { s with confirmsCapped := s.confirmsCapped + 1 }
                      pure false
                    else throw ex
              if ok then
                stats.modify fun s =>
                  { s with confirmsOk := s.confirmsOk + 1 }
                let mut pts : Array Expr := #[]
                for pa in pargs do
                  let pt ← instantiateMVars (← Meta.inferType pa)
                  if ← Meta.isProp pt then pts := pts.push pt
                hits := (pn, pts) :: hits
              else
                stats.modify fun s =>
                  { s with confirmsFail := s.confirmsFail + 1 }
                set s0
          | _ => pure ()
    | none =>
        -- index query under full backtracking: materialization
        -- telescopes and DiscrTree normalization allocate metavariables
        -- the un-indexed scan never allocated. `set` rewinds the
        -- metavariable context; `setNGen` rewinds `Core.State.ngen`
        -- (the `?_uniq.N` counter, which lives outside `Meta.State`),
        -- so printed numbering stays identical to the oracle's.
        let sIdx ← get
        let ng0 ← getNGen
        let q ← ProducerIndex.query idx bound hconcl
        set sIdx
        setNGen ng0
        stats.modify fun s => { s with
          leaves := s.leaves + 1,
          kvHits := s.kvHits + (if q.kvHit then 1 else 0),
          treeHits := s.treeHits + (if q.treeHit then 1 else 0),
          misses := s.misses + (if q.cands.isEmpty then 1 else 0),
          famsBuilt := s.famsBuilt + (if q.freshFam then 1 else 0),
          pendChecked := s.pendChecked + q.nPend,
          matRefs := s.matRefs + q.nMat }
        -- Legacy semantic gates on every index-proposed candidate:
        -- arity, then the syntactic wildcard matcher. The index
        -- proposes; the old filters decide who reaches `isDefEq`
        -- (verdict compatibility), and `isDefEq` remains the authority.
        -- `q.cands` arrives in ascending `SMap.toList`-position order;
        -- the legacy bucket was consed during the same fold, so it ran
        -- in *descending* position order. Iterating `q.cands.reverse`
        -- reproduces the bucket exactly, and consing confirmations
        -- yields `hits` in ascending position order — the legacy try
        -- order (lowest-position producer attempted first).
        let mut survs : List Name := []
        for (pn, _ord) in q.cands.reverse do
          match env.find? pn with
          | some (.thmInfo pthm) =>
              let (pstripped, nWild) :=
                ProducerIndex.stripForallsN pthm.type
              if pstripped.getAppNumArgs != hconcl.getAppNumArgs then
                continue
              if (ProducerIndex.synMatch nWild pstripped hconcl
                  {}).isNone then
                continue
              survs := survs ++ [pn]
              let s0 ← get
              let (pargs, _bi, pconcl) ←
                Meta.forallMetaTelescope pthm.type
              -- `tryCatchRuntimeEx` is required, not `try/catch`:
              -- CoreM's `MonadExcept` rethrows runtime exceptions
              -- (heartbeats, rec-depth) unconditionally.
              -- `withCurrHeartbeats` resets the baseline so the cap
              -- measures this call, not process uptime.
              let ok ←
                tryCatchRuntimeEx
                  (Core.withCurrHeartbeats do
                    withTheReader Core.Context
                      (fun c => { c with maxHeartbeats := confirmBeats })
                      (Meta.isDefEq pconcl hconcl))
                  fun ex => do
                    if ex.isMaxHeartbeat then
                      stats.modify fun s =>
                        { s with confirmsCapped := s.confirmsCapped + 1 }
                      pure false
                    else throw ex
              if ok then
                stats.modify fun s =>
                  { s with confirmsOk := s.confirmsOk + 1 }
                let mut pts : Array Expr := #[]
                for pa in pargs do
                  let pt ← instantiateMVars (← Meta.inferType pa)
                  if ← Meta.isProp pt then pts := pts.push pt
                hits := (pn, pts) :: hits
              else
                stats.modify fun s =>
                  { s with confirmsFail := s.confirmsFail + 1 }
                set s0
          | _ => pure ()
        table.modify (·.insert pkey survs)
    -- try shallower candidates first: an early incumbent with few open
    -- premises lets the alpha-beta check below truncate speculative
    -- attempts that cannot win, instead of letting an unbounded junk
    -- match expand first. Selection is still min-open over ≤6 sealed
    -- candidates; ordering only changes which candidates are tried when
    -- `hits` exceeds the attempt bound.
    let hitsOrd := hits.mergeSort (·.2.size < ·.2.size)
    let mut best : Option (Name × List EvNode) := none
    let mut unsealedMatch : List Name := []
    let mut st := sealSt
    let mut tried := 0
    for (pn, pts) in hitsOrd do
      let (ok, st1) := sealedCheck env st pol.allow pn
      st := st1
      if !ok then
        unsealedMatch := pn :: unsealedMatch
        continue
      tried := tried + 1
      if tried > 6 then continue  -- bounded attempts; report best so far
      -- bounded per-attempt fuel slice: a speculative producer attempt
      -- expands under at most `max 1 (remaining/6)` expansions, matching
      -- the ≤6-attempt bound. A discarded attempt's expansion is waste by
      -- construction; without a slice cap, one unbounded junk match (an
      -- axiom-clean lemma whose premises recurse into library-internal
      -- invariants) consumes the whole root budget and starves every
      -- sibling binder, making the frontier fuel-independent. Fuel
      -- accounting stays exact: only consumed slice is deducted.
      let f0 ← fuel.get
      let cap := max 1 (f0 / 6)
      let subFuel ← IO.mkRef cap
      let mut ns : List EvNode := []
      let mut seen' := seen
      let mut st2 := st
      -- `⇐pn[i]`: a producer with several Prop premises expands each under
      -- its own indexed path — a shared `⇐pn` path keys distinct
      -- obligations onto one edge/ident and drops all but the first.
      for i in [:pts.size] do
        let (s1, s2, t2) ← walkPrem env idx table stats elog pol wp
          s!"{path}⇐{pn}[{i}]" pts[i]! seen' st2 subFuel (depth + 1)
        ns := s1 ++ ns
        seen' := s2
        st2 := t2
        -- alpha-beta: opens only accumulate, so an attempt already at or
        -- above the incumbent's open count can never be strictly better;
        -- stop expanding it. Exact pruning — same best selection.
        match best with
        | some (_, bns) =>
            let bOpen := (bns.filter (·.res != .resolved)).length
            if (ns.filter (·.res != .resolved)).length >= bOpen then break
        | none => pure ()
      fuel.set (f0 - (cap - (← subFuel.get)))
      st := st2
      let nOpen := (ns.filter (·.res != .resolved)).length
      let better : Bool :=
        match best with
        | none => true
        | some (_, bns) =>
            decide (nOpen <
              (bns.filter (·.res != .resolved)).length)
      if better then best := some (pn, ns)
      if nOpen == 0 then break
    match best with
    | none =>
        match unsealedMatch with
        | [] =>
            return ([{ wpId := wp, kind := "premise_no_producer", ident := path,
                       res := .openGap,
                       reason := s!"{T}" }], seen, st)
        | us =>
            return ([{ wpId := wp, kind := "premise_unsealed", ident := path,
                       res := .openGap,
                       reason := s!"conclusion-matching candidates exist but fail the seal (axiom audit): {us} under axiom_policy {pol.tag} {pol.allow}" }], seen, st)
    | some (pn, ns) =>
        -- discovery side-channel: the chosen edge (path → producer) is
        -- recorded for `--emit-edges`; it never enters the verdict nodes.
        elog.modify ((path, toString pn) :: ·)
        if (ns.filter (·.res != .resolved)).isEmpty then
          return ({ wpId := wp, kind := "premise_produced", ident := path,
                    res := .resolved, reason := s!"produced by {pn}" } :: ns,
                  seen, st)
        else
          return ({ wpId := wp, kind := "premise_deferred", ident := path,
                    res := .openGap,
                    reason := s!"producer {pn} has open premises" } :: ns,
                  seen, st)

end -- mutual

/-- Open-hypothesis graph of a root theorem: each Prop-typed binder of the
    root's type is walked; premise structures decompose into named fields.
    `idx` is caller-supplied so several evidence items over one environment
    share a single producer-index build; `fuelN` bounds the expansion. The
    root declaration is itself axiom-audited under `pol` — the claim is a
    producer too: a root proved with disallowed axioms reports
    `premise_root_unsealed` even when every premise is produced. -/
def resolvePremiseGraph (env : Environment)
    (idx : ProducerIndex.ProducerIndex) (table : PremTable)
    (stats : IO.Ref IdxStats)
    (pol : AxiomPolicy)
    (wp : String) (rootName : Name) (fuelN : Nat)
    (elog : IO.Ref (List (String × String))) :
    IO (List EvNode) := do
  match env.find? rootName with
  | some (.thmInfo th) =>
      let (_, rst) := ((CollectAxioms.collect rootName).run env).run {}
      let bad := rst.axioms.toList.filter (fun a => !(pol.allow.contains a))
      let rootAudit : List EvNode :=
        if bad.isEmpty then [] else
          [{ wpId := wp, kind := "premise_root_unsealed",
             ident := s!"{rootName}", res := .openGap,
             reason := s!"root theorem fails the seal (axiom audit): \
               disallowed {bad} under axiom_policy {pol.tag} {pol.allow}" }]
      (rootAudit ++ ·) <$> runMeta env do
        Meta.forallTelescope th.type fun rargs _ => do
          let mut nodes : List EvNode := []
          let mut seen : PremSet := {}
          let mut st : CollectAxioms.State := {}
          let fuel ← IO.mkRef fuelN
          for ra in rargs do
            let rt ← Meta.inferType ra
            if ← Meta.isProp rt then
              let nm ← ra.fvarId!.getUserName
              let (ns, s', t') ← walkPrem env idx table stats elog pol wp
                s!"{rootName}.{nm}" rt seen st fuel 1
              nodes := ns ++ nodes
              seen := s'
              st := t'
          return nodes
  | some _ =>
      return [{ wpId := wp, kind := "premise_root", ident := s!"{rootName}",
                res := .haltNode, reason := "root is not a theorem" }]
  | none =>
      return [{ wpId := wp, kind := "premise_root", ident := s!"{rootName}",
                res := .openGap, reason := "root declaration absent" }]

-- ---------------------------------------------------------------------------
-- Declared-edge premise check (phase B): the descriptor NAMES the producer
-- for each premise; the checker verifies one `isDefEq` per edge plus the
-- shared seal audit, and recurses into the producer's Prop premises through
-- declared edges only. Linear in the edge map, no fuel, no candidate scan.

/-- Edges as declared in the descriptor: premise-path → producer decl name. -/
abbrev EdgeMap := Std.HashMap String String

def edgeMapOf (ev : Json) : EdgeMap :=
  match jget ev "edges" with
  | none => {}
  | some ej =>
      match ej.getObj? with
      | .error _ => {}
      | .ok obj => obj.fold (init := {}) fun m k v =>
          match jstr v with
          | some p => m.insert k p
          | none => m

partial def checkPrem (env : Environment)
    (edges : EdgeMap) (pol : AxiomPolicy)
    (wp path : String) (T : Expr) (seen : PremSet)
    (sealSt : CollectAxioms.State)
    : MetaM (List EvNode × PremSet × CollectAxioms.State) := do
  Meta.forallTelescope T fun hargs hconcl => do
    -- same traversal as walkPrem: cycle guard, then structure decomposition
    let key : ExprStructEq := ⟨hconcl⟩
    if seen.contains key then
      return ([{ wpId := wp, kind := "premise_cycle", ident := path,
                 res := .openGap,
                 reason := s!"obligation reachable only via itself: {hconcl}" }],
              seen, sealSt)
    let seen := seen.insert key
    let mut structRes :
        Option (List EvNode × PremSet × CollectAxioms.State) := none
    match hconcl.getAppFn with
    | .const sn _ =>
        if Lean.isStructure env sn && (← Meta.isProp hconcl) then
          let fields := Lean.getStructureFields env sn
          let ctor := Lean.getStructureCtor env sn
          let r ← Meta.forallTelescope ctor.type fun cargs _ => do
            let np := ctor.numParams
            let instArgs := hconcl.getAppArgs
            let mut nodes : List EvNode := []
            let mut seen' := seen
            let mut st' := sealSt
            for i in [:fields.size] do
              let fb := cargs[np + i]!
              let fty ← Meta.inferType fb
              let spec := fty.replaceFVars
                (cargs.extract 0 np) (instArgs.extract 0 np)
              let premT ← Meta.mkForallFVars hargs spec
              let (ns, s', t') ← checkPrem env edges pol wp
                s!"{path}.{fields[i]!}" premT seen' st'
              nodes := ns ++ nodes
              seen' := s'
              st' := t'
            return (nodes, seen', st')
          structRes := some r
    | _ => pure ()
    match structRes with
    | some r => return r
    | none => pure ()
    -- leaf: check the declared edge — no search, no fuel
    match edges.get? path with
    | none =>
        return ([{ wpId := wp, kind := "premise_undeclared", ident := path,
                   res := .openGap, reason := s!"{T}" }], seen, sealSt)
    | some pns =>
        let pn := pns.toName
        match env.find? pn with
        | some (.thmInfo pthm) =>
            let s0 ← get
            let (pargs, _bi, pconcl) ← Meta.forallMetaTelescope pthm.type
            if !(← Meta.isDefEq pconcl hconcl) then
              set s0
              return ([{ wpId := wp, kind := "premise_edge_bad", ident := path,
                         res := .openGap,
                         reason := s!"declared producer {pn} conclusion does not match {hconcl}" }],
                      seen, sealSt)
            let (ok, st1) := sealedCheck env sealSt pol.allow pn
            if !ok then
              return ([{ wpId := wp, kind := "premise_unsealed", ident := path,
                         res := .openGap,
                         reason := s!"declared producer {pn} fails the seal (axiom audit) under axiom_policy {pol.tag} {pol.allow}" }],
                      seen, st1)
            let mut pts : Array Expr := #[]
            for pa in pargs do
              let pt ← instantiateMVars (← Meta.inferType pa)
              if ← Meta.isProp pt then pts := pts.push pt
            let mut ns : List EvNode := []
            let mut seen' := seen
            let mut st2 := st1
            for i in [:pts.size] do
              let (s1, s2, t2) ← checkPrem env edges pol wp
                s!"{path}⇐{pn}[{i}]" pts[i]! seen' st2
              ns := s1 ++ ns
              seen' := s2
              st2 := t2
            if (ns.filter (·.res != .resolved)).isEmpty then
              return ({ wpId := wp, kind := "premise_produced", ident := path,
                        res := .resolved, reason := s!"produced by {pn}" } :: ns,
                      seen, st2)
            else
              return ({ wpId := wp, kind := "premise_deferred", ident := path,
                        res := .openGap,
                        reason := s!"producer {pn} has open premises" } :: ns,
                      seen, st2)
        | _ =>
            return ([{ wpId := wp, kind := "premise_edge_bad", ident := path,
                       res := .openGap,
                       reason := s!"declared producer {pn} absent or not a theorem" }],
                    seen, sealSt)

/-- Declared-edge check driver: same root/hypothesis enumeration as
    `resolvePremiseGraph`, leaves decided by `edges` alone. The root is
    axiom-audited under `pol` exactly as in search mode. -/
def resolvePremiseChecked (env : Environment) (pol : AxiomPolicy) (wp : String)
    (rootName : Name) (edges : EdgeMap) : IO (List EvNode) := do
  match env.find? rootName with
  | some (.thmInfo th) =>
      let (_, rst) := ((CollectAxioms.collect rootName).run env).run {}
      let bad := rst.axioms.toList.filter (fun a => !(pol.allow.contains a))
      let rootAudit : List EvNode :=
        if bad.isEmpty then [] else
          [{ wpId := wp, kind := "premise_root_unsealed",
             ident := s!"{rootName}", res := .openGap,
             reason := s!"root theorem fails the seal (axiom audit): \
               disallowed {bad} under axiom_policy {pol.tag} {pol.allow}" }]
      (rootAudit ++ ·) <$> runMeta env do
        Meta.forallTelescope th.type fun rargs _ => do
          let mut nodes : List EvNode := []
          let mut seen : PremSet := {}
          let mut st : CollectAxioms.State := {}
          for ra in rargs do
            let rt ← Meta.inferType ra
            if ← Meta.isProp rt then
              let nm ← ra.fvarId!.getUserName
              let (ns, s', t') ← checkPrem env edges pol wp
                s!"{rootName}.{nm}" rt seen st
              nodes := ns ++ nodes
              seen := s'
              st := t'
          return nodes
  | some _ =>
      return [{ wpId := wp, kind := "premise_root", ident := s!"{rootName}",
                res := .haltNode, reason := "root is not a theorem" }]
  | none =>
      return [{ wpId := wp, kind := "premise_root", ident := s!"{rootName}",
                res := .openGap, reason := "root declaration absent" }]

-- ---------------------------------------------------------------------------
-- Driver

def relVerdictString :
    Residua.RCC.ProofCarryingOutcome.NormalizeOutcome CState.system → String
  | .closed _ _ => "Closed"
  | .await _ _ => "Await"
  | .reepoch _ _ => "Reepoch"
  | .halt _ _ => "Halt"

def wpStatus (nodes : List EvNode) : String :=
  let nRes := (nodes.filter (·.res == .resolved)).length
  let nAwait := (nodes.filter (·.res == .externalAwait)).length
  if nodes.isEmpty then "not-started"
  else if nRes == nodes.length then "done"
  else if nRes == 0 && nAwait == nodes.length then "blocked"
  else if nRes == 0 then "not-started"
  else "partial"

def resKindStr : ResKind → String
  | .resolved => "resolved" | .openGap => "open"
  | .externalAwait => "await" | .refuted => "refuted"
  | .haltNode => "halt"

def nodeJson (n : EvNode) : Json :=
  Json.mkObj [
    ("wp", Json.str n.wpId), ("kind", Json.str n.kind),
    ("id", Json.str n.ident), ("verdict", Json.str (resKindStr n.res)),
    ("reason", Json.str n.reason)]

def main (args : List String) : IO UInt32 := do
  -- compiled-exe path: `lean --run` already did this; a bare binary must
  -- seed `searchPathRef` itself or `importModules` sees an empty path,
  -- and must register the toolchain dylib so the env interpreter can
  -- resolve library symbols (the lean frontend is statically linked, so
  -- it never needs this).
  Lean.initSearchPath (← Lean.findSysroot)
  let sysroot ← Lean.findSysroot
  for lib in ["libleanshared", "libleanshared_1", "libInit_shared"] do
    try Lean.loadDynlib (sysroot / "lib" / "lean" / lib) catch _ => pure ()
  -- usage: ClaimsGraph <plan.json> <repo> <out.json> [fuel]
  --          [--emit-edges=f] [--stats=f] [--idx-cache=dir]
  -- `fuel` bounds the premise-graph search (default 400 — the historical
  -- constant). `--emit-edges` dumps the discovery side-channel: the
  -- premise-path → producer map the search chose, droppable into the
  -- descriptor's `edges` field for the declared-edge check.
  -- `--idx-cache` (default `.claims-index` under <repo>) holds the
  -- content-addressed producer indexes; `--stats` writes the A' phase
  -- report (env load / index build|load / lookup+check).
  let (planPath, repo, outPath, fuelN, emitPath, statsPath, idxDir,
       wildIdx) ←
    match args with
    | a :: b :: c :: rest =>
        let mut fuel := 400
        let mut emit : Option String := none
        let mut statsOut : Option String := none
        let mut idxDir : String := ".claims-index"
        let mut wildIdx := false
        let mut bad := false
        for arg in rest do
          if arg.startsWith "--emit-edges=" then
            emit := some (arg.drop "--emit-edges=".length)
          else if arg.startsWith "--stats=" then
            statsOut := some (arg.drop "--stats=".length)
          else if arg.startsWith "--idx-cache=" then
            idxDir := arg.drop "--idx-cache=".length
          else if arg == "--idx-wild" then
            wildIdx := true
          else
            match arg.toNat? with
            | some n => fuel := n
            | none => bad := true
        if bad then
          IO.eprintln "usage: ClaimsGraph <plan.json> <repo> <out.json> [fuel] [--emit-edges=file] [--stats=file] [--idx-cache=dir] [--idx-wild]"
          return 2
        pure (a, b, c, fuel, emit, statsOut, idxDir, wildIdx)
    | _ =>
        IO.eprintln "usage: ClaimsGraph <plan.json> <repo> <out.json> [fuel] [--emit-edges=file] [--stats=file] [--idx-cache=dir] [--idx-wild]"
        return 2
  let tMain ← IO.monoNanosNow
  let planJ ← match ← readJsonFile planPath with
    | .error e => IO.eprintln s!"plan unreadable: {e}"; return 2
    | .ok j => pure j
  -- Descriptor-level axiom policy: the plan's `axiom_policy` field, or the
  -- strict trusted-base set when absent. Malformed => refuse (a policy that
  -- cannot be read must never silently default).
  let planPol ← match jget planJ "axiom_policy" with
    | none => pure AxiomPolicy.strict
    | some j =>
        match parseAxiomPolicy j with
        | .ok p => pure p
        | .error e =>
            IO.eprintln s!"plan axiom_policy malformed: {e}"; return 2
  let mut polsUsed : List AxiomPolicy := []
  let catJ ← readJsonFile s!"{repo}/residues/catalog.json"
  let catNames : List String :=
    match catJ with
    | .ok c =>
        (jget c "entries" |>.bind jarr |>.getD #[]).toList.filterMap
          (fun e => jget e "name" |>.bind jstr)
    | _ => []
  let compPrefixes : List String :=
    match jget planJ "component_files" |>.bind jarr with
    | some ps => ps.toList.filterMap jstr
    | none => []
  let gapRes :=
    match catJ with
    | .ok c => catalogGapAnchors c compPrefixes
    | _ => []
  let mainSha ← gitSha repo "origin/main"
  let headSha ← gitSha repo "HEAD"
  let planQ ← gitHashFile planPath
  let milestones := jget planJ "milestones" |>.bind jarr |>.getD #[]
  -- release -> (wp -> nodes)
  let mut rels : List (String × List (String × List EvNode)) := []
  let mut wpStatusPairs : List (String × String) := []
  let envCache ← IO.mkRef ([] : List (String × Environment))
  -- per-module: producer index + its premise memo table + build source
  -- + snapshot key (for the end-of-run index persist)
  let mut idxCache : List (String × ProducerIndex.ProducerIndex ×
    PremTable × String × String) := []
  let elog ← IO.mkRef ([] : List (String × String))
  let stats ← IO.mkRef ({} : IdxStats)
  let mut envLoadNs : Nat := 0
  let mut indexNs : Nat := 0
  let mut searchNs : Nat := 0
  let mut indexInfo : List (String × String × Nat × String) := []
  let idxDirPath : System.FilePath :=
    if idxDir.startsWith "/" then ⟨idxDir⟩ else ⟨s!"{repo}/{idxDir}"⟩
  -- Producer scope for premise_graph evidence: the union environment of
  -- every module named by a premise_graph entry, plus any modules the plan
  -- lists under `producer_modules`. A premise's producer can legitimately
  -- live DOWNSTREAM of the face module (e.g. `drRoleBridge` in
  -- RcicF3EqDRoleBridge supplying `stepDAt_drEnv_of_bridge.h`, or the
  -- StepAG/StepDG conditional apices supplying the tier faces' `hA`/`hD`);
  -- scoping the search to each face's own import cone made landed producers
  -- invisible. Measurement precision, not a rule weakening: the component's
  -- producer scope is the declared module set. If the union import fails,
  -- per-face-module imports are used as a fallback (pre-union behavior).
  let mut prodMods : List String := []
  for mj in milestones do
    for wj in (jget mj "work_packages" |>.bind jarr |>.getD #[]) do
      for ev in (jget wj "evidence" |>.bind jarr |>.getD #[]) do
        if (jstrF ev "kind") == some "premise_graph" then
          match jstrF ev "module" with
          | some m =>
              if !(prodMods.contains m) then prodMods := m :: prodMods
          | none => pure ()
  for m in Array.filterMap jstr
      (jget planJ "producer_modules" |>.bind jarr |>.getD #[]) do
    if !(prodMods.contains m) then prodMods := m :: prodMods
  let tScope ← IO.monoNanosNow
  let scopeEnv? ←
    try
      pure (some (← Lean.importModules
        (prodMods.toArray.map fun m =>
          ({ module := m.toName, runtimeOnly := false } : Import))
        ({} : Lean.Options) 0))
    catch e =>
      IO.eprintln s!"producer-scope union import failed ({e}); \
        falling back to per-face-module envs"
      pure none
  envLoadNs := envLoadNs + ((← IO.monoNanosNow) - tScope)
  -- One shared producer index over the union env — same disk-cache
  -- contract as the per-module path (content-addressed by env snapshot).
  let scopeIdx? ← match scopeEnv? with
    | none => pure none
    | some e =>
        let tIdx ← IO.monoNanosNow
        let sq ← ProducerIndex.snapshotQ e
        let (i, src) ← match
            ← ProducerIndex.load? e sq idxDirPath wildIdx with
          | some i => pure (i, "cache")
          | none => pure ((← ProducerIndex.build e wildIdx), "build")
        indexNs := indexNs + ((← IO.monoNanosNow) - tIdx)
        let ptab ← IO.mkRef
          ({} : Std.HashMap ExprStructEq (List Name))
        idxCache := ("__union_scope__", (i, ptab, src, sq)) :: idxCache
        indexInfo := ("__union_scope__", src, i.nThms, sq) :: indexInfo
        pure (some (i, ptab))
  for mj in milestones do
    let rel := jget mj "release" |>.bind jstr |>.getD "?"
    for wj in (jget mj "work_packages" |>.bind jarr |>.getD #[]) do
      let wid := jget wj "id" |>.bind jstr |>.getD "?"
      let evs := jget wj "evidence" |>.bind jarr |>.getD #[]
      -- Per-claim policy: `axiom_policy` on the work package overrides the
      -- plan default; a malformed value halts the claim (loud, never a
      -- silent fallback). Bound inside a nested `do`: a bare doSeq `match`'s
      -- last alternative swallows the rest of this for-body, which would
      -- silently drop malformed-policy work packages from the verdict.
      let nodesB : List EvNode ← do
        match (match jget wj "axiom_policy" with
          | none => Except.ok planPol
          | some j => parseAxiomPolicy j) with
        | .error e =>
            pure [{ wpId := wid, kind := "axiom_policy_bad", ident := wid,
                    res := .haltNode,
                    reason := s!"work_package axiom_policy malformed: {e}" }]
        | .ok wpPol =>
            if evs.isEmpty then
              pure [{ wpId := wid, kind := "acceptance_not_encoded",
                      ident := wid, res := .openGap,
                      reason := "no evidence binding declared" }]
            else do
              let mut ns : List EvNode := []
              for ev in evs do
                match evPolicy wpPol ev with
                | .error e =>
                    ns := { wpId := wid,
                            kind := (jstrF ev "kind").getD
                              "axiom_policy_bad",
                            ident := wid, res := .haltNode,
                            reason := s!"evidence axiom_policy malformed: {e}"
                          } :: ns
                | .ok pol =>
                    polsUsed := polInsert polsUsed pol
                    if (jstrF ev "kind") == some "premise_graph" then
                      match jstrF ev "module", jstrF ev "name" with
                      | some mod, some nm =>
                          let tEnv ← IO.monoNanosNow
                          let (env, scopeIx) ←
                            match scopeEnv?, scopeIdx? with
                            | some e, some si => pure (e, some si)
                            | _, _ =>
                                let e ← try
                                    envOfModule envCache mod
                                  catch e =>
                                    IO.eprintln s!"import {mod} failed: {e}"
                                    pure (← Lean.importModules #[]
                                      ({} : Lean.Options) 0)
                                pure (e, none)
                          envLoadNs := envLoadNs +
                            ((← IO.monoNanosNow) - tEnv)
                          if (jget ev "edges").isSome then
                            -- declared-edge mode: check each edge,
                            -- never search
                            let rns ← resolvePremiseChecked env pol wid
                              nm.toName (edgeMapOf ev)
                            ns := rns ++ ns
                          else
                            let tIdx ← IO.monoNanosNow
                            let (idx, ptab) ← match scopeIx with
                              | some (i, t) => pure (i, t)
                              | none =>
                                  let (i, t, _src, _sq) ←
                                    match idxCache.lookup mod with
                                    | some x => pure x
                                    | none =>
                                        let sq ← ProducerIndex.snapshotQ env
                                        let (i, src) ← match
                                            ← ProducerIndex.load? env sq
                                              idxDirPath wildIdx with
                                          | some i => pure (i, "cache")
                                          | none =>
                                              pure ((← ProducerIndex.build
                                                env wildIdx), "build")
                                        let t ← IO.mkRef
                                          ({} : Std.HashMap ExprStructEq
                                            (List Name))
                                        let x := (i, t, src, sq)
                                        idxCache := (mod, x) :: idxCache
                                        indexInfo :=
                                          (mod, src, i.nThms, sq)
                                            :: indexInfo
                                        pure x
                                  pure (i, t)
                            indexNs := indexNs +
                              ((← IO.monoNanosNow) - tIdx)
                            let tS ← IO.monoNanosNow
                            let rns ← resolvePremiseGraph env idx ptab
                              stats pol wid nm.toName fuelN elog
                            searchNs := searchNs +
                              ((← IO.monoNanosNow) - tS)
                            ns := rns ++ ns
                      | _, _ =>
                          ns := { wpId := wid, kind := "premise_graph",
                                  ident := wid, res := .haltNode,
                                  reason :=
                                    "premise_graph requires module+name"
                                } :: ns
                    else
                      ns := (← resolveNode repo catNames envCache pol wid ev)
                        :: ns
              pure ns
      let mut nodes := nodesB
      -- residue auto-attach: gap residues anchored in this WP's dirs
      let wprefixes := (evPaths evs).map dirPrefix |>.eraseDups
      for (nm, hit) in gapRes do
        if wprefixes.any (hit.startsWith ·) then
          nodes := { wpId := wid, kind := "gap_residue", ident := nm,
                     res := .openGap, reason := s!"gap residue at {hit}" } :: nodes
      nodes := nodes.reverse
      wpStatusPairs := (wid, wpStatus nodes) :: wpStatusPairs
      let cur := rels.lookup rel |>.getD []
      rels := (rels.filter (·.1 != rel)) ++ [(rel, cur ++ [(wid, nodes)])]
  let mut relObjs : List (String × Json) := []
  for (rel, wps) in rels do
    let allNodes := wps.flatMap (·.2)
    let result := CState.normalizeRelease allNodes
    let verdict := relVerdictString result
    let st := match result with
      | .closed s _ => s | .await s _ => s | .reepoch s _ => s | .halt s _ => s
    let frontier := ((st.gaps ++ st.awaits).map nodeJson).toArray
    let closedJ := (st.closedN.map nodeJson).toArray
    relObjs := (rel, Json.mkObj [
      ("verdict", Json.str verdict),
      ("traced", Json.bool (verdict == "Closed")),
      ("n_nodes", Json.num allNodes.length),
      ("closed", Json.arr closedJ),
      ("frontier", Json.arr frontier)]) :: relObjs
  let out := Json.mkObj [
    ("schema", Json.str "residua.claims-graph-verdict.v1"),
    ("component", (jget planJ "project" |>.bind jstr).orElse
      (fun _ => jget planJ "component" |>.bind jstr)
        |>.map Json.str |>.getD (Json.str "assay")),
    ("inputs", Json.mkObj [
      ("plan_q", Json.str planQ), ("main_q", Json.str mainSha),
      ("head_q", Json.str headSha),
      ("fuel", Json.num fuelN),
      ("producer_scope_modules", Json.num prodMods.length),
      ("producer_scope_union", Json.bool scopeEnv?.isSome),
      ("axiom_policy", planPol.toJson),
      ("axiom_policies_used", Json.arr
        (polsUsed.reverse.map (·.toJson)).toArray),
      ("n_active_component_residues", Json.num gapRes.length)]),
    ("releases", Json.mkObj relObjs.reverse),
    ("wp_status", Json.mkObj (wpStatusPairs.reverse.map
      fun (a, b) => (a, Json.str b)))]
  match emitPath with
  | some ep =>
      let pairs := (← elog.get).reverse
      let edgeJ := Json.mkObj [("edges", Json.mkObj
        (pairs.foldl (init := []) fun acc (a, b) =>
          if acc.any (·.1 == a) then acc else acc ++ [(a, Json.str b)]))]
      -- single-line emit: Format.pretty's layout engine recurses per
      -- sibling, so the ~110k-entry union-scope dump needs ~110k stack
      -- frames (over the default 8MB main stack); Json.compress is
      -- bounded by document depth. Machine-consumed: a descriptor's
      -- `edges` blocks are authored by filtering this superset dump to
      -- verdict-reachable idents (lane-side tooling; not committed).
      IO.FS.writeFile ep (edgeJ.compress ++ "\n")
  | none => pure ()
  -- content-addressed persist: families materialized during search go
  -- out with the bucket map, so a warm rerun skips all normalization.
  for (_, i, _, _, sq) in idxCache do
    try ProducerIndex.save i sq idxDirPath catch _ => pure ()
  let wallNs := (← IO.monoNanosNow) - tMain
  let st ← stats.get
  let statsDoc := Json.mkObj [
    ("phases", Json.mkObj [
      ("env_load_ns", toJson envLoadNs),
      ("index_ns", toJson indexNs),
      ("lookup_check_ns", toJson searchNs),
      ("wall_ns", toJson wallNs)]),
    ("indexes", Json.arr ((indexInfo.reverse.map
      fun (m, s, n, q) => Json.mkObj [
        ("module", Json.str m), ("source", Json.str s),
        ("producers", toJson n), ("snapshot_q", Json.str q)]).toArray)),
    ("search", Json.mkObj [
      ("leaves", toJson st.leaves),
      ("kv_hits", toJson st.kvHits),
      ("tree_hits", toJson st.treeHits),
      ("misses", toJson st.misses),
      ("confirm_ok", toJson st.confirmsOk),
      ("confirm_fail", toJson st.confirmsFail),
      ("confirm_capped", toJson st.confirmsCapped),
      ("table_hits", toJson st.tableHits),
      ("families_built", toJson st.famsBuilt),
      ("pending_checked", toJson st.pendChecked),
      ("materialized", toJson st.matRefs)])]
  match statsPath with
  | some sp => IO.FS.writeFile sp (statsDoc.pretty ++ "\n")
  | none => pure ()
  IO.eprintln s!"phases env={envLoadNs} index={indexNs} search={searchNs} wall={wallNs} leaves={st.leaves} kv={st.kvHits} tree={st.treeHits} miss={st.misses} defeq={st.confirmsOk}/{st.confirmsFail}/{st.confirmsCapped} tabled={st.tableHits} fams={st.famsBuilt} pend={st.pendChecked} mat={st.matRefs}"
  IO.FS.writeFile outPath (out.pretty ++ "\n")
  IO.println (out.pretty)
  return 0

end ClaimsGraph

def main (args : List String) : IO UInt32 := ClaimsGraph.main args
