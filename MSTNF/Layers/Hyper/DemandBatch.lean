import MSTNF.Layers.Hyper.Delta
namespace Round2.Hypergraph
open Round2

def BackwardClosed (E : Graph n) (cone : BVec n) : Prop :=
  ∀ e ∈ E, cone e.head = true → ∀ p ∈ e.prem, cone p = true

def restrictBase (cone b : BVec n) : BVec n := fun v => cone v && b v
def restrictGraph (cone : BVec n) (E : Graph n) : Graph n := E.filter (fun e => cone e.head)

theorem heads_restrict (E : Graph n) (cone full part : BVec n)
    (closed : BackwardClosed E cone)
    (agree : ∀ v, cone v = true → part v = full v) (v : Fin n) (hv : cone v = true) :
    heads (restrictGraph cone E) part v = heads E full v := by
  apply bool_ext
  constructor
  · intro h
    obtain ⟨e,hm,hh,hp⟩ := (heads_iff _ _ _).mp h
    have mem : e ∈ E := (List.mem_filter.mp hm).1
    have eh : cone e.head = true := hh ▸ hv
    refine (heads_iff _ _ _).mpr ⟨e,mem,hh,?_⟩
    intro p hmem
    rw [← agree p (closed e mem eh p hmem)]
    exact hp p hmem
  · intro h
    obtain ⟨e,hm,hh,hp⟩ := (heads_iff _ _ _).mp h
    have eh : cone e.head = true := hh ▸ hv
    refine (heads_iff _ _ _).mpr ⟨e,List.mem_filter.mpr ⟨hm,eh⟩,hh,?_⟩
    intro p hmem
    rw [agree p (closed e hm eh p hmem)]
    exact hp p hmem

theorem demand_rounds (E : Graph n) (b cone : BVec n)
    (closed : BackwardClosed E cone) (k : Nat) :
    ∀ v, cone v = true →
      naive (restrictGraph cone E) (restrictBase cone b) k v = naive E b k v := by
  induction k with
  | zero => intro v hv; rfl
  | succ k ih =>
      intro v hv
      change step (restrictGraph cone E) (restrictBase cone b)
        (naive (restrictGraph cone E) (restrictBase cone b) k) v = step E b (naive E b k) v
      simp only [step,restrictBase,hv,Bool.true_and]
      rw [ih v hv,heads_restrict E cone (naive E b k)
        (naive (restrictGraph cone E) (restrictBase cone b) k) closed ih v hv]

theorem demand_restricted_closure (E : Graph n) (b cone : BVec n)
    (closed : BackwardClosed E cone) (v : Fin n) (hv : cone v = true) :
    closure (restrictGraph cone E) (restrictBase cone b) v = closure E b v :=
  demand_rounds E b cone closed n v hv

/-- Reverse dependency incidence: a demanded HEAD demands EVERY premise,
not a forward reachability walk and not an any-premise approximation. -/
def reverseEdges (E : Graph n) : Graph n :=
  E.flatMap (fun e => e.prem.map (fun p => Edge.mk p [e.head]))

def demandCone (E : Graph n) (roots : BVec n) : BVec n := closure (reverseEdges E) roots

theorem computed_cone_closed (E : Graph n) (roots : BVec n) :
    BackwardClosed E (demandCone E roots) := by
  intro e he hh p hp
  have edge : (Edge.mk p [e.head]) ∈ reverseEdges E := by
    apply List.mem_flatMap.mpr
    exact ⟨e,he,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  apply (closure_closed (reverseEdges E) roots).2 (Edge.mk p [e.head]) edge
  intro q hq
  have : q = e.head := by simpa using hq
  subst q; exact hh

theorem roots_demand_agree (E : Graph n) (b roots : BVec n) (v : Fin n) (hv : roots v = true) :
    closure (restrictGraph (demandCone E roots) E) (restrictBase (demandCone E roots) b) v =
      closure E b v :=
  demand_restricted_closure E b _ (computed_cone_closed E roots) v
    (closure_base (reverseEdges E) roots v hv)

/-- B^k: query lanes are independent semiring coordinates. The hyperedge
multiplies ALL premises within EACH lane before the alternative-edge OR. -/
abbrev Batch (n k : Nat) := Fin n → Fin k → Bool

def batchStep (E : Graph n) (b s : Batch n k) : Batch n k :=
  fun v q => b v q || s v q ||
    E.any (fun e => decide (e.head = v) && e.prem.all (fun p => s p q))

def batchRun (E : Graph n) (b : Batch n k) : Nat → Batch n k :=
  iterate (batchStep E b) (fun _ _ => false)

def batchClosure (E : Graph n) (b : Batch n k) : Batch n k := batchRun E b n

theorem product_boolean_rounds (E : Graph n) (b : Batch n k) (q : Fin k) (r : Nat) :
    (fun v => batchRun E b r v q) = naive E (fun v => b v q) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change step E (fun v => b v q) (fun v => batchRun E b r v q) =
        step E (fun v => b v q) (naive E (fun v => b v q) r)
      rw [ih]

/-- Multi-source sharing for ALL-OF hyperedges, not merely ordinary BFS. -/
theorem product_boolean_closures (E : Graph n) (b : Batch n k) (v : Fin n) (q : Fin k) :
    batchClosure E b v q = closure E (fun p => b p q) v :=
  congrFun (product_boolean_rounds E b q n) v

theorem batch_is_fixed (E : Graph n) (b : Batch n k) :
    batchStep E b (batchClosure E b) = batchClosure E b := by
  funext v q
  change step E (fun p => b p q) (fun p => batchClosure E b p q) v = _
  have hc : (fun p => batchClosure E b p q) = closure E (fun p => b p q) := by
    funext p; exact product_boolean_closures E b p q
  rw [hc,closure_fixed]
  exact (product_boolean_closures E b v q).symm

end Round2.Hypergraph
