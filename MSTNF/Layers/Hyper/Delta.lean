import MSTNF.Layers.Hyper.Hypergraph
namespace Round2.Hypergraph
open Round2

/-- A genuinely frontier-restricted firing: at least one premise changed.
Zero-premise rules are already accounted for in the initial full step. -/
def woken (old current : BVec n) (e : Edge n) : Bool := e.prem.any (delta old current)
def semiStep (E : Graph n) (old current : BVec n) : BVec n :=
  union current (heads (E.filter (woken old current)) current)

theorem all_old_or_delta (old current : BVec n) (ps : List (Fin n))
    (h : ps.all current = true) :
    ps.all old = true ∨ ps.any (delta old current) = true := by
  induction ps with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
      have hp : current p = true := (List.all_eq_true.mp h) p (by simp)
      have hs : ps.all current = true := List.all_eq_true.mpr
        (fun q hq => (List.all_eq_true.mp h) q (by simp [hq]))
      cases ho : old p with
      | false => exact Or.inr (by simp [List.any_cons,delta,hp,ho])
      | true =>
          rcases ih hs with hold | hd
          · exact Or.inl (by simp [List.all_cons,ho,hold])
          · exact Or.inr (by simp [List.any_cons,hd])

/-- Exact semi-naive step: do not re-add old provenance/counts. This theorem
is specifically for Boolean AND-premises/OR-alternatives. -/
theorem semi_step_eq_naive (E : Graph n) (b old current : BVec n)
    (previous : step E b old = current) : semiStep E old current = step E b current := by
  funext v
  apply bool_ext
  constructor
  · intro h
    have hs : current v = true ∨ heads (E.filter (woken old current)) current v = true := by
      simpa only [semiStep,union,Bool.or_eq_true] using h
    rcases hs with hc | he
    · exact (step_iff E b current v).mpr (Or.inr (Or.inl hc))
    · obtain ⟨e,hm,hh,hp⟩ := (heads_iff _ _ _).mp he
      have mem : e ∈ E := (List.mem_filter.mp hm).1
      exact (step_iff E b current v).mpr (Or.inr (Or.inr ((heads_iff _ _ _).mpr ⟨e,mem,hh,hp⟩)))
  · intro h
    rcases (step_iff E b current v).mp h with hb | hc | he
    · have hc : current v = true := by rw [← previous]; exact base_step E b old v hb
      simp only [semiStep,union,hc,Bool.true_or]
    · simp only [semiStep,union,hc,Bool.true_or]
    · obtain ⟨e,hm,hh,hp⟩ := (heads_iff _ _ _).mp he
      have allnow : e.prem.all current = true := List.all_eq_true.mpr hp
      rcases all_old_or_delta old current e.prem allnow with ho | hd
      · have hc : current v = true := by
          rw [← previous]
          exact (step_iff E b old v).mpr (Or.inr (Or.inr
            ((heads_iff _ _ _).mpr ⟨e,hm,hh,List.all_eq_true.mp ho⟩)))
        simp only [semiStep,union,hc,Bool.true_or]
      · have hw : e ∈ E.filter (woken old current) := List.mem_filter.mpr ⟨hm,hd⟩
        have hr := (heads_iff _ _ _).mpr ⟨e,hw,hh,hp⟩
        simp only [semiStep,union,hr,Bool.or_true]

def semiRun (E : Graph n) (b : BVec n) : Nat → BVec n × BVec n
  | 0 => (empty,step E b empty)
  | k+1 => let s := semiRun E b k; (s.2,semiStep E s.1 s.2)

theorem semi_naive_equals_naive (E : Graph n) (b : BVec n) (k : Nat) :
    (semiRun E b k).1 = naive E b k ∧ (semiRun E b k).2 = naive E b (k+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
      have hp : step E b (semiRun E b k).1 = (semiRun E b k).2 := by
        rw [ih.1,ih.2]; rfl
      constructor
      · exact ih.2
      · change semiStep E (semiRun E b k).1 (semiRun E b k).2 = _
        rw [semi_step_eq_naive E b _ _ hp,ih.2]
        rfl

theorem semi_closure (E : Graph n) (b : BVec n) :
    (semiRun E b n).2 = closure E b := by
  rw [(semi_naive_equals_naive E b n).2]
  exact closure_fixed E b

end Round2.Hypergraph
