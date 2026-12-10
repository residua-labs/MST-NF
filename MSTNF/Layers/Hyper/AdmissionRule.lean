import MSTNF.Layers.Hyper.Hypergraph
/-! Positive premises and checked admission for an abstract hypergraph. -/

namespace Round2.AdmissionGraph
open Round2 Round2.Hypergraph

/-- Sets, not mutable heads or occurrence-multisets. -/
def setUnion (S T : A → Prop) : A → Prop := fun x => S x ∨ T x

theorem union_assoc (S T U : A → Prop) : setUnion (setUnion S T) U = setUnion S (setUnion T U) := by
  funext x; apply propext; exact or_assoc

theorem union_comm (S T : A → Prop) : setUnion S T = setUnion T S := by
  funext x; apply propext; exact or_comm

theorem union_idempotent (S : A → Prop) : setUnion S S = S := by
  funext x; simp [setUnion]

/-- A fixed checker/cut interpretation. checked does not read the changing
set S; all dynamic reads are POSITIVE declared premises. -/
def admitSet (premises : C → List Q) (checked : C → Prop)
    (cut : Q → Prop) (candidates : C → Prop) : C → Prop :=
  fun c => candidates c ∧ checked c ∧ ∀ p ∈ premises c, cut p

theorem premise_local (premises : C → List Q) (checked : C → Prop)
    (S T : Q → Prop) (candidates : C → Prop) (c : C)
    (same : ∀ p ∈ premises c, S p ↔ T p) :
    admitSet premises checked S candidates c ↔ admitSet premises checked T candidates c := by
  constructor
  · rintro ⟨hc,hk,hp⟩; exact ⟨hc,hk,fun p hm => (same p hm).mp (hp p hm)⟩
  · rintro ⟨hc,hk,hp⟩; exact ⟨hc,hk,fun p hm => (same p hm).mpr (hp p hm)⟩

theorem positive_premise_monotone (premises : C → List Q) (checked : C → Prop)
    (S T : Q → Prop) (candidates : C → Prop) (growth : ∀ p, S p → T p)
    (c : C) (h : admitSet premises checked S candidates c) :
    admitSet premises checked T candidates c :=
  ⟨h.1,h.2.1,fun p hp => growth p (h.2.2 p hp)⟩

/-- Pointwise checking of a candidate batch distributes over batch union,
provided BOTH shards use the SAME complete premise cut and checker. -/
theorem candidate_union (premises : C → List Q) (checked : C → Prop)
    (cut : Q → Prop) (S T : C → Prop) :
    admitSet premises checked cut (setUnion S T) =
      setUnion (admitSet premises checked cut S) (admitSet premises checked cut T) := by
  funext c; apply propext
  constructor
  · rintro ⟨hs | ht,hk,hp⟩
    · exact Or.inl ⟨hs,hk,hp⟩
    · exact Or.inr ⟨ht,hk,hp⟩
  · rintro (⟨hs,hk,hp⟩ | ⟨ht,hk,hp⟩)
    · exact ⟨Or.inl hs,hk,hp⟩
    · exact ⟨Or.inr ht,hk,hp⟩

def produced (head : C → Q) (edges : C → Prop) : Q → Prop :=
  fun q => ∃ e, edges e ∧ head e = q

/-- In particular, positive premise reading is monotone in the published
edge set. No semiring theorem is used to manufacture admitted edges. -/
theorem grow_only_edges_monotone (premises : C → List Q) (checked : C → Prop)
    (head : C → Q) (S T candidates : C → Prop) (growth : ∀ e, S e → T e)
    (c : C) (h : admitSet premises checked (produced head S) candidates c) :
    admitSet premises checked (produced head T) candidates c := by
  apply positive_premise_monotone premises checked _ _ candidates _ c h
  rintro q ⟨e,he,hq⟩
  exact ⟨e,growth e he,hq⟩

/-- Cross-kind admission is itself an all-of edge with explicit identity
coordinates. The checker identity is an operand, NOT ambient metadata. -/
structure Candidate (n : Nat) where
  source : Fin n
  evidence : Fin n
  checker : Fin n
  target : Fin n
  extra : List (Fin n)
  deriving DecidableEq, Repr

def Candidate.edge (c : Candidate n) : Edge n :=
  ⟨c.target,[c.source,c.evidence,c.checker] ++ c.extra⟩

theorem checker_is_required (c : Candidate n) (s : BVec n)
    (h : enabled s c.edge = true) : s c.checker = true := by
  apply (enabled_iff s c.edge).mp h c.checker
  simp [Candidate.edge]

theorem source_and_evidence_required (c : Candidate n) (s : BVec n)
    (h : enabled s c.edge = true) : s c.source = true ∧ s c.evidence = true := by
  have hp := (enabled_iff s c.edge).mp h
  constructor <;> apply hp <;> simp [Candidate.edge]

/-- Premise-shard distribution needs an extra premise-completeness condition.
This hypothesis is NOT implied by locality or monotonicity. -/
theorem premise_union_with_complete_shard (c : Candidate n) (S T : BVec n)
    (complete : enabled (union S T) c.edge = true →
      enabled S c.edge = true ∨ enabled T c.edge = true) :
    enabled (union S T) c.edge = (enabled S c.edge || enabled T c.edge) := by
  apply bool_ext
  constructor
  · intro h; simpa only [Bool.or_eq_true] using complete h
  · intro h
    apply (enabled_iff (union S T) c.edge).mpr
    have split : enabled S c.edge = true ∨ enabled T c.edge = true := by
      simpa only [Bool.or_eq_true] using h
    rcases split with hs | ht
    · intro p hp; simp [union,(enabled_iff S c.edge).mp hs p hp]
    · intro p hp; simp [union,(enabled_iff T c.edge).mp ht p hp]

end Round2.AdmissionGraph
