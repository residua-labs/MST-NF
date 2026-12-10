import MSTNF.Layers.Boolean.SCCScheduleBridge
import MSTNF.Layers.Boolean.RankedSelection

namespace MSTNF.Boolean.SCCScheduleBridge

open Round2 Round2.Hypergraph
open MSTNF.Boolean.NamedCone MSTNF.Boolean.RankedSelection

variable {n : Nat}

private theorem reachSelf (arcs : List (Arc n)) (i : Fin n) : Reach arcs [i] i :=
  Reach.root i (by simp)

private theorem reachTrans {arcs : List (Arc n)} {i j k : Fin n}
    (ij : Reach arcs [i] j) (jk : Reach arcs [j] k) : Reach arcs [i] k := by
  induction jk with
  | root u mem =>
    have eq : u = j := by simpa using mem
    subst u
    exact ij
  | next a member _ ih => exact Reach.next a member ih

private def reachable (arcs : List (Arc n)) (i j : Fin n) : Bool :=
  (cone arcs [i]).read j

private theorem reachable_iff (arcs : List (Arc n)) (i j : Fin n) :
    reachable arcs i j = true ↔ Reach arcs [i] j :=
  cone_exact arcs [i] j

private def sameComponent (arcs : List (Arc n)) (i j : Fin n) : Bool :=
  reachable arcs i j && reachable arcs j i

private theorem sameComponent_iff (arcs : List (Arc n)) (i j : Fin n) :
    sameComponent arcs i j = true ↔ Reach arcs [i] j ∧ Reach arcs [j] i := by
  simp only [sameComponent, Bool.and_eq_true, reachable_iff]

private def representative (arcs : List (Arc n)) (i : Fin n) : Fin n :=
  ((vertices n).find? (sameComponent arcs i)).getD i

private theorem representative_reaches (arcs : List (Arc n)) (i : Fin n) :
    Reach arcs [i] (representative arcs i) ∧ Reach arcs [representative arcs i] i := by
  apply (sameComponent_iff arcs i _).mp
  unfold representative
  cases found : (vertices n).find? (sameComponent arcs i) with
  | none => exact (sameComponent_iff arcs i i).mpr ⟨reachSelf arcs i, reachSelf arcs i⟩
  | some j => exact List.find?_some found

private theorem representative_eq_iff (arcs : List (Arc n)) (i j : Fin n) :
    representative arcs i = representative arcs j ↔
      Reach arcs [i] j ∧ Reach arcs [j] i := by
  constructor
  · intro same
    have hi := representative_reaches arcs i
    have hj := representative_reaches arcs j
    rw [← same] at hj
    exact ⟨reachTrans hi.1 hj.2, reachTrans hj.1 hi.2⟩
  · rintro ⟨ij, ji⟩
    have predicates : sameComponent arcs i = sameComponent arcs j := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simp only [sameComponent_iff]
      exact ⟨fun ⟨ik, ki⟩ => ⟨reachTrans ji ik, reachTrans ki ij⟩,
        fun ⟨jk, kj⟩ => ⟨reachTrans ij jk, reachTrans kj ji⟩⟩
    have found : ((vertices n).find? (sameComponent arcs j)).isSome :=
      List.find?_isSome.mpr ⟨j, mem_vertices j,
        (sameComponent_iff arcs j j).mpr ⟨reachSelf arcs j, reachSelf arcs j⟩⟩
    unfold representative
    rw [predicates]
    cases inspected : (vertices n).find? (sameComponent arcs j) with
    | none => simp [inspected] at found
    | some _ => rfl

private def labelFor (arcs : List (Arc n)) (i : Fin n) : Nat :=
  (representative arcs i).val

private theorem labelFor_eq_iff (arcs : List (Arc n)) (i j : Fin n) :
    labelFor arcs i = labelFor arcs j ↔ Reach arcs [i] j ∧ Reach arcs [j] i :=
  ⟨fun h => (representative_eq_iff arcs i j).mp (Fin.eq_of_val_eq h),
    fun h => congrArg Fin.val ((representative_eq_iff arcs i j).mpr h)⟩

private def reachesCount (arcs : List (Arc n)) (i : Fin n) : Nat :=
  (vertices n).countP (reachable arcs i)

private theorem reachesCount_pos (arcs : List (Arc n)) (i : Fin n) :
    0 < reachesCount arcs i :=
  List.countP_pos_iff.mpr ⟨i, mem_vertices i, (reachable_iff arcs i i).mpr (reachSelf arcs i)⟩

private theorem reachesCount_le (arcs : List (Arc n)) (i : Fin n) :
    reachesCount arcs i ≤ n := by
  have bound := List.countP_le_length (p := reachable arcs i) (l := vertices n)
  simpa [reachesCount, vertices, List.length_attach] using bound

private theorem reachesCount_congr {arcs : List (Arc n)} {i j : Fin n}
    (ij : Reach arcs [i] j) (ji : Reach arcs [j] i) :
    reachesCount arcs i = reachesCount arcs j := by
  apply List.countP_congr
  intro k _
  simp only [reachable_iff]
  exact ⟨reachTrans ji, reachTrans ij⟩

private theorem countP_strict {α : Type} (l : List α) (p q : α → Bool)
    (included : ∀ x ∈ l, p x = true → q x = true)
    (extra : ∃ x ∈ l, p x = false ∧ q x = true) : l.countP p < l.countP q := by
  have split := List.length_eq_countP_add_countP p (l.filter q)
  rw [← List.countP_eq_length_filter, List.countP_filter, List.countP_filter] at split
  have common : l.countP (fun x => p x && q x) = l.countP p := by
    apply List.countP_congr
    intro x hx
    simp only [Bool.and_eq_true]
    exact ⟨And.left, fun px => ⟨px, included x hx px⟩⟩
  have remainder : 0 < l.countP (fun x => decide (¬p x = true) && q x) := by
    obtain ⟨x, hx, px, qx⟩ := extra
    exact List.countP_pos_iff.mpr ⟨x, hx, by simp [px, qx]⟩
  omega

private theorem reachesCount_strict {arcs : List (Arc n)} {i j : Fin n}
    (ij : Reach arcs [i] j) (noBack : ¬ Reach arcs [j] i) :
    reachesCount arcs j < reachesCount arcs i := by
  apply countP_strict
  · intro k _ jk
    exact (reachable_iff arcs i k).mpr (reachTrans ij ((reachable_iff arcs j k).mp jk))
  · refine ⟨i, mem_vertices i, ?_, (reachable_iff arcs i i).mpr (reachSelf arcs i)⟩
    cases back : reachable arcs j i with
    | false => rfl
    | true => exact False.elim (noBack ((reachable_iff arcs j i).mp back))

private def rankFor (arcs : List (Arc n)) (label : Nat) : Nat :=
  if h : label < n then reachesCount arcs ⟨label, h⟩ - 1 else 0

private theorem rankFor_label (arcs : List (Arc n)) (i : Fin n) :
    rankFor arcs (labelFor arcs i) = reachesCount arcs i - 1 := by
  have linked := representative_reaches arcs i
  have countEq := reachesCount_congr linked.2 linked.1
  have bounded : labelFor arcs i < n := (representative arcs i).isLt
  simp only [rankFor, dif_pos bounded]
  exact congrArg (fun count : Nat => count - 1) countEq

/-- Every finite dependency hypergraph has labels and a bounded rank that
pass the reachability-based SCC and condensation-order checks. The rank
counts reachable vertices other than the starting vertex. A cross-component
arc strictly reduces that count, since its source is absent from the target's
reachable set. -/
theorem checkBridge_exists (rules : Graph n) :
    ∃ (label : Fin n → Nat) (rank : Nat → Nat) (count : Nat),
      checkBridge rules label rank count = true := by
  let arcs := premiseArcs rules
  refine ⟨labelFor arcs, rankFor arcs, n, ?_⟩
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · change NamedSCC.checkCandidate arcs (labelFor arcs) = true
    simp only [NamedSCC.checkCandidate, decide_eq_true_eq]
    intro i j
    simpa [NamedSCC.rows, cone_exact] using labelFor_eq_iff arcs i j
  · simp only [checkCondensationRank, Bool.and_eq_true, decide_eq_true_eq,
      SCCBound.allFin_eq_true, List.all_eq_true, Nat.le_refl, true_and]
    constructor
    · intro i
      rw [rankFor_label]
      have positive := reachesCount_pos arcs i
      have bound := reachesCount_le arcs i
      omega
    · intro a member
      by_cases same : labelFor arcs a.source = labelFor arcs a.target
      · exact Or.inl same
      · apply Or.inr
        rw [rankFor_label, rankFor_label]
        have forward : Reach arcs [a.source] a.target := Reach.next a member (reachSelf arcs a.source)
        have noBack : ¬ Reach arcs [a.target] a.source :=
          fun back => same ((labelFor_eq_iff arcs a.source a.target).mpr ⟨forward, back⟩)
        have strict := reachesCount_strict forward noBack
        have positive := reachesCount_pos arcs a.target
        omega

end MSTNF.Boolean.SCCScheduleBridge
