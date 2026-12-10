import MSTNF.Layers.Graph.GraphLayerCore
import MSTNF.Layers.Hyper.BooleanSemiring
import MSTNF.Layers.Boolean.Layer2Union
import MSTNF.Layers.Boolean.WeightedView
/-! The Layer 1 carrier projects into the single ground semiring engine.
Weights annotate exactly its admitted rule occurrences; erasing the weights
recovers the carrier's existing hypergraph projection, including duplicates. -/

namespace NfCompose.GraphLayer

open MSTNecessityExecModelMWE
open Round2.Hypergraph Round2.Weighted

def Carrier.weightedRules (G : Carrier M n)
    (weight : WitnessedRule M n → A) : List (Edge n × A) :=
  G.edges.map (fun e => (e.rule.edge, weight e))

theorem weightedRules_erase (G : Carrier M n)
    (weight : WitnessedRule M n → A) :
    (G.weightedRules weight).map Prod.fst = G.hyperedges := by
  simp [Carrier.weightedRules, Carrier.hyperedges, List.map_map]

/-- Every weighted occurrence came from a candidate that passed the exact
Layer 1 admission check. The weight does not create a second admission path. -/
theorem weightedRule_admitted (G : Carrier M n)
    (weight : WitnessedRule M n → A) (edge : Edge n) (w : A)
    (h : (edge, w) ∈ G.weightedRules weight) :
    ∃ e ∈ G.candidates, G.admitted e = true ∧
      e.rule.edge = edge ∧ weight e = w := by
  obtain ⟨e, he, heq⟩ := List.mem_map.mp h
  obtain ⟨hc, ha⟩ := List.mem_filter.mp he
  have hEdge : e.rule.edge = edge := congrArg Prod.fst heq
  have hWeight : weight e = w := congrArg Prod.snd heq
  exact ⟨e, hc, ha, hEdge, hWeight⟩

/-- A second candidate batch uses exactly the first carrier's node table and
admission check. Thus rule union does not silently change identity or policy. -/
def Carrier.appendCandidates (G : Carrier M n)
    (more : List (WitnessedRule M n)) : Carrier M n :=
  { G with candidates := G.candidates ++ more }

def Carrier.weightedBatch (G : Carrier M n)
    (more : List (WitnessedRule M n))
    (weight : WitnessedRule M n → A) : List (Edge n × A) :=
  (more.filter G.admitted).map (fun e => (e.rule.edge, weight e))

/-- Admission distributes over candidate append, preserving rule occurrence
order and multiplicity for the shared ground engine. -/
theorem Carrier.weightedRules_appendCandidates (G : Carrier M n)
    (more : List (WitnessedRule M n))
    (weight : WitnessedRule M n → A) :
    (G.appendCandidates more).weightedRules weight =
      G.weightedRules weight ++ G.weightedBatch more weight := by
  change ((G.candidates ++ more).filter G.admitted).map
      (fun e => (e.rule.edge, weight e)) =
    (G.candidates.filter G.admitted).map
      (fun e => (e.rule.edge, weight e)) ++
    (more.filter G.admitted).map (fun e => (e.rule.edge, weight e))
  simp [List.filter_append, List.map_append]

/-- A merged carrier's polynomial is the one Layer 2 union polynomial; its
base contribution is counted once even for nonidempotent semirings. -/
theorem carrier_append_round (G : Carrier M n)
    (more : List (WitnessedRule M n))
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (b s : Fin n → A) :
    wStep R ((G.appendCandidates more).weightedRules weight) b s =
      Round2.Layer2.mergeValues R
        (wStep R (G.weightedRules weight) b s)
        (contribution R (G.weightedBatch more weight) s) := by
  rw [Carrier.weightedRules_appendCandidates]
  exact Round2.Layer2.wStep_append R (G.weightedRules weight)
    (G.weightedBatch more weight) b s

/-- For an idempotent instance, a checked stable run on appended admitted
rules is the least point prefixed for both original and added batches. -/
theorem carrier_append_joint_least (G : Carrier M n)
    (more : List (WitnessedRule M n))
    (R : OrderedSemiring A) (hadd : ∀ a, R.add a a = a)
    (weight : WitnessedRule M n → A) (b : Fin n → A) (N : Nat)
    (stable : wStep R ((G.appendCandidates more).weightedRules weight) b
      (wNaive R ((G.appendCandidates more).weightedRules weight) b N) =
      wNaive R ((G.appendCandidates more).weightedRules weight) b N) :
    Round2.Layer2.JointLeast R (G.weightedRules weight)
      (G.weightedBatch more weight) b
      (wNaive R ((G.appendCandidates more).weightedRules weight) b N) := by
  rw [Carrier.weightedRules_appendCandidates] at stable ⊢
  exact Round2.Layer2.stable_union_least_joint R hadd
    (G.weightedRules weight) (G.weightedBatch more weight) b N stable

/-- A trust set selects witnessed candidate classes before admission. It
shares the carrier's node identities and checker, and cannot add a rule. -/
def Carrier.trustCut (G : Carrier M n) (trust : M.Class → Bool) : Carrier M n :=
  { G with candidates := G.candidates.filter (fun e => trust (G.witnessQ e)) }

theorem Carrier.trustCut_nodeQ (G : Carrier M n)
    (trust : M.Class → Bool) (i : Fin n) :
    (G.trustCut trust).nodeQ i = G.nodeQ i := rfl

/-- Every rule in a trust view has both the original admission and an
explicit trusted witness class. -/
theorem trustedRule_admitted (G : Carrier M n)
    (trust : M.Class → Bool) (weight : WitnessedRule M n → A)
    (edge : Edge n) (w : A)
    (h : (edge, w) ∈ (G.trustCut trust).weightedRules weight) :
    ∃ e ∈ G.candidates, G.admitted e = true ∧
      trust (G.witnessQ e) = true ∧
      e.rule.edge = edge ∧ weight e = w := by
  obtain ⟨e, hc, ha, he, hw⟩ :=
    weightedRule_admitted (G.trustCut trust) weight edge w h
  have ⟨hcG, ht⟩ := List.mem_filter.mp hc
  change G.admitted e = true at ha
  exact ⟨e, hcG, ha, ht, he, hw⟩

/-- Every trust view evaluates the same admitted ground polynomial, then
projects its result for a consumer. -/
def Carrier.trustedView (G : Carrier M n) (R : OrderedSemiring A)
    (weight : WitnessedRule M n → A) (trust : M.Class → Bool)
    (b : Fin n → A) (observe : A → B) (N : Nat) : Fin n → B :=
  Round2.Layer2.projectView observe
    (wNaive R ((G.trustCut trust).weightedRules weight) b N)

def Carrier.trustViewChange [DecidableEq B] (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (oldTrust newTrust : M.Class → Bool)
    (b : Fin n → A) (observe : A → B) (oldRound newRound : Nat) :
    Fin n → Option (B × B) :=
  Round2.Layer2.viewChange
    (G.trustedView R weight oldTrust b observe oldRound)
    (G.trustedView R weight newTrust b observe newRound)

theorem trustViewChange_exact [DecidableEq B] (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (oldTrust newTrust : M.Class → Bool)
    (b : Fin n → A) (observe : A → B) (oldRound newRound : Nat) :
    Round2.Layer2.applyViewChange
      (G.trustedView R weight oldTrust b observe oldRound)
      (G.trustViewChange R weight oldTrust newTrust b observe oldRound newRound) =
    G.trustedView R weight newTrust b observe newRound := by
  exact Round2.Layer2.applyViewChange_exact _ _

/-- The diff of a changed trust set does not depend on which certified
stable round of the new view was used. -/
theorem trustViewChange_unique [DecidableEq B] (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (oldTrust newTrust : M.Class → Bool)
    (b : Fin n → A) (observe : A → B) (oldRound N K : Nat)
    (stableN : wStep R ((G.trustCut newTrust).weightedRules weight) b
      (wNaive R ((G.trustCut newTrust).weightedRules weight) b N) =
      wNaive R ((G.trustCut newTrust).weightedRules weight) b N)
    (stableK : wStep R ((G.trustCut newTrust).weightedRules weight) b
      (wNaive R ((G.trustCut newTrust).weightedRules weight) b K) =
      wNaive R ((G.trustCut newTrust).weightedRules weight) b K) :
    G.trustViewChange R weight oldTrust newTrust b observe oldRound N =
      G.trustViewChange R weight oldTrust newTrust b observe oldRound K := by
  exact Round2.Layer2.certified_viewChange_unique R
    ((G.trustCut newTrust).weightedRules weight) b observe
    (G.trustedView R weight oldTrust b observe oldRound) N K stableN stableK

/-- A trust edit changes the selected rules before evaluation. If both the
old and new computations are certified stable, neither choice of certified
round changes the resulting view delta. -/
theorem trustViewChange_unique_both [DecidableEq B] (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (oldTrust newTrust : M.Class → Bool)
    (b : Fin n → A) (observe : A → B)
    (oldN oldK newN newK : Nat)
    (oldStableN : wStep R ((G.trustCut oldTrust).weightedRules weight) b
      (wNaive R ((G.trustCut oldTrust).weightedRules weight) b oldN) =
      wNaive R ((G.trustCut oldTrust).weightedRules weight) b oldN)
    (oldStableK : wStep R ((G.trustCut oldTrust).weightedRules weight) b
      (wNaive R ((G.trustCut oldTrust).weightedRules weight) b oldK) =
      wNaive R ((G.trustCut oldTrust).weightedRules weight) b oldK)
    (newStableN : wStep R ((G.trustCut newTrust).weightedRules weight) b
      (wNaive R ((G.trustCut newTrust).weightedRules weight) b newN) =
      wNaive R ((G.trustCut newTrust).weightedRules weight) b newN)
    (newStableK : wStep R ((G.trustCut newTrust).weightedRules weight) b
      (wNaive R ((G.trustCut newTrust).weightedRules weight) b newK) =
      wNaive R ((G.trustCut newTrust).weightedRules weight) b newK) :
    G.trustViewChange R weight oldTrust newTrust b observe oldN newN =
      G.trustViewChange R weight oldTrust newTrust b observe oldK newK := by
  simp only [Carrier.trustViewChange, Carrier.trustedView]
  rw [Round2.Layer2.certified_projectView_unique R
      ((G.trustCut oldTrust).weightedRules weight) b observe oldN oldK
      oldStableN oldStableK,
    Round2.Layer2.certified_projectView_unique R
      ((G.trustCut newTrust).weightedRules weight) b observe newN newK
      newStableN newStableK]

/-- Boolean weights are the established `weightedTrue` adapter on the
carrier's admitted hypergraph; order and multiplicity are retained. -/
theorem weightedTrue_hyperedges (G : Carrier M n) :
    weightedTrue G.hyperedges = G.weightedRules (fun _ => true) := by
  simp [Carrier.weightedRules, Carrier.hyperedges, weightedTrue, List.map_map]

/-- The carrier's Boolean closure is already a run of the same ground
semiring engine at every round, not an independently defined solver. -/
theorem boolean_rounds_agree (G : Carrier M n) (b : Round2.BVec n) (k : Nat) :
    wNaive boolean (G.weightedRules (fun _ => true)) b k =
      naive G.hyperedges b k := by
  rw [← weightedTrue_hyperedges G]
  exact boolean_semiring_agrees G.hyperedges b k

theorem boolean_closure_agree (G : Carrier M n) (b : Round2.BVec n) :
    wNaive boolean (G.weightedRules (fun _ => true)) b n =
      closure G.hyperedges b := by
  exact boolean_rounds_agree G b n

/-- Finite Boolean closure supplies a stabilization certificate on every
Layer 1 carrier, including cyclic and empty admitted graphs. -/
theorem boolean_carrier_stable (G : Carrier M n) (b : Round2.BVec n) :
    wStep boolean (G.weightedRules (fun _ => true)) b
      (wNaive boolean (G.weightedRules (fun _ => true)) b n) =
    wNaive boolean (G.weightedRules (fun _ => true)) b n := by
  rw [← weightedTrue_hyperedges G]
  calc
    wStep boolean (weightedTrue G.hyperedges) b
        (wNaive boolean (weightedTrue G.hyperedges) b n)
        = wNaive boolean (weightedTrue G.hyperedges) b (n + 1) := rfl
    _ = naive G.hyperedges b (n + 1) :=
      boolean_semiring_agrees G.hyperedges b (n + 1)
    _ = step G.hyperedges b (closure G.hyperedges b) := rfl
    _ = closure G.hyperedges b := closure_fixed G.hyperedges b
    _ = wNaive boolean (weightedTrue G.hyperedges) b n :=
      (boolean_semiring_agrees G.hyperedges b n).symm

theorem boolean_carrier_least_fixed_point (G : Carrier M n)
    (b : Round2.BVec n) :
    wStep boolean (G.weightedRules (fun _ => true)) b
        (wNaive boolean (G.weightedRules (fun _ => true)) b n) =
      wNaive boolean (G.weightedRules (fun _ => true)) b n ∧
    ∀ t, VLe boolean
      (wStep boolean (G.weightedRules (fun _ => true)) b t) t →
      VLe boolean (wNaive boolean (G.weightedRules (fun _ => true)) b n) t :=
  weighted_least_fixed_point boolean (G.weightedRules (fun _ => true)) b n
    (boolean_carrier_stable G b)

theorem boolean_carrier_unique_stable (G : Carrier M n)
    (b : Round2.BVec n) (N : Nat)
    (stableN : wStep boolean (G.weightedRules (fun _ => true)) b
      (wNaive boolean (G.weightedRules (fun _ => true)) b N) =
      wNaive boolean (G.weightedRules (fun _ => true)) b N) :
    wNaive boolean (G.weightedRules (fun _ => true)) b N =
      wNaive boolean (G.weightedRules (fun _ => true)) b n :=
  weighted_least_fixed_point_unique boolean
    (G.weightedRules (fun _ => true)) b N n stableN (boolean_carrier_stable G b)

/-- The weighted instances use the same Layer 1 projection and the same
generic least-fixed-point uniqueness law once their run certifies stability. -/
theorem carrier_weighted_unique_stable (G : Carrier M n)
    (R : OrderedSemiring A) (weight : WitnessedRule M n → A)
    (b : Fin n → A) (N K : Nat)
    (stableN : wStep R (G.weightedRules weight) b
      (wNaive R (G.weightedRules weight) b N) =
      wNaive R (G.weightedRules weight) b N)
    (stableK : wStep R (G.weightedRules weight) b
      (wNaive R (G.weightedRules weight) b K) =
      wNaive R (G.weightedRules weight) b K) :
    wNaive R (G.weightedRules weight) b N =
      wNaive R (G.weightedRules weight) b K :=
  weighted_least_fixed_point_unique R (G.weightedRules weight) b N K
    stableN stableK

/-- For Boolean trust views, any certified old and new rounds produce the
delta of the two actual finite closures, even across trust-set withdrawals. -/
theorem boolean_trustViewChange_is_closure [DecidableEq B] (G : Carrier M n)
    (oldTrust newTrust : M.Class → Bool) (b : Round2.BVec n)
    (observe : Bool → B) (oldRound newRound : Nat)
    (oldStable : wStep boolean
      ((G.trustCut oldTrust).weightedRules (fun _ => true)) b
      (wNaive boolean ((G.trustCut oldTrust).weightedRules (fun _ => true))
        b oldRound) =
      wNaive boolean ((G.trustCut oldTrust).weightedRules (fun _ => true))
        b oldRound)
    (newStable : wStep boolean
      ((G.trustCut newTrust).weightedRules (fun _ => true)) b
      (wNaive boolean ((G.trustCut newTrust).weightedRules (fun _ => true))
        b newRound) =
      wNaive boolean ((G.trustCut newTrust).weightedRules (fun _ => true))
        b newRound) :
    G.trustViewChange boolean (fun _ => true) oldTrust newTrust b observe
      oldRound newRound =
    Round2.Layer2.viewChange
      (Round2.Layer2.projectView observe
        (closure (G.trustCut oldTrust).hyperedges b))
      (Round2.Layer2.projectView observe
        (closure (G.trustCut newTrust).hyperedges b)) := by
  rw [trustViewChange_unique_both G boolean (fun _ => true)
    oldTrust newTrust b observe oldRound n newRound n oldStable
    (boolean_carrier_stable (G.trustCut oldTrust) b) newStable
    (boolean_carrier_stable (G.trustCut newTrust) b)]
  simp only [Carrier.trustViewChange, Carrier.trustedView]
  rw [boolean_closure_agree (G.trustCut oldTrust) b,
    boolean_closure_agree (G.trustCut newTrust) b]

/-- Replaying a Boolean trust change yields the new closure, and an empty
value delta is equivalent to equal observed closures. This says nothing
about reusing the old read trace when the trust set changes. -/
theorem boolean_trustViewChange_replay [DecidableEq B] (G : Carrier M n)
    (oldTrust newTrust : M.Class → Bool) (b : Round2.BVec n)
    (observe : Bool → B) (oldRound newRound : Nat)
    (oldStable : wStep boolean
      ((G.trustCut oldTrust).weightedRules (fun _ => true)) b
      (wNaive boolean ((G.trustCut oldTrust).weightedRules (fun _ => true))
        b oldRound) =
      wNaive boolean ((G.trustCut oldTrust).weightedRules (fun _ => true))
        b oldRound)
    (newStable : wStep boolean
      ((G.trustCut newTrust).weightedRules (fun _ => true)) b
      (wNaive boolean ((G.trustCut newTrust).weightedRules (fun _ => true))
        b newRound) =
      wNaive boolean ((G.trustCut newTrust).weightedRules (fun _ => true))
        b newRound) :
    let oldView := Round2.Layer2.projectView observe
      (closure (G.trustCut oldTrust).hyperedges b)
    let newView := Round2.Layer2.projectView observe
      (closure (G.trustCut newTrust).hyperedges b)
    Round2.Layer2.applyViewChange oldView
      (G.trustViewChange boolean (fun _ => true) oldTrust newTrust b observe
        oldRound newRound) = newView ∧
    (G.trustViewChange boolean (fun _ => true) oldTrust newTrust b observe
        oldRound newRound = (fun _ => none) ↔ oldView = newView) := by
  rw [boolean_trustViewChange_is_closure G oldTrust newTrust b observe
    oldRound newRound oldStable newStable]
  exact ⟨Round2.Layer2.applyViewChange_exact _ _,
    Round2.Layer2.viewChange_empty_iff _ _⟩

end NfCompose.GraphLayer
