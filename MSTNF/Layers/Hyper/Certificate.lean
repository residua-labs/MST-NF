import MSTNF.Layers.Hyper.DemandBatch
/-! Ground specialization of CertifyingDatalog's ordered proof-graph pattern:
base facts are available initially, every named edge is checked, ALL premises
must already be available, then the head is published. No variable grounding,
unification, Mathlib dependency or trusted producer is imported. -/
namespace Round2.Hypergraph
open Round2

def mark (s : BVec n) (h : Fin n) : BVec n := fun v => s v || decide (v = h)

def checkStep (E : Graph n) (s : BVec n) (e : Edge n) : Option (BVec n) :=
  if e ∈ E ∧ enabled s e = true then some (mark s e.head) else none

def checkRun (E : Graph n) (s : BVec n) : List (Edge n) → Option (BVec n)
  | [] => some s
  | e::es => (checkStep E s e).bind (fun t => checkRun E t es)

def check (E : Graph n) (b : BVec n) (cert : List (Edge n)) (root : Fin n) : Bool :=
  match checkRun E b cert with | some s => s root | none => false

theorem mark_extends (s : BVec n) (h : Fin n) : Included s (mark s h) := by
  intro v hv; simp [mark,hv]

theorem mark_head (s : BVec n) (h : Fin n) : mark s h h = true := by simp [mark]

theorem mark_mono {s t : BVec n} (h : Included s t) (v : Fin n) :
    Included (mark s v) (mark t v) := by
  intro w hw
  have hs : s w = true ∨ w = v := by simpa [mark] using hw
  rcases hs with hs | rfl
  · exact mark_extends t v w (h w hs)
  · exact mark_head t w

theorem checkStep_extends (E : Graph n) (s t : BVec n) (e : Edge n)
    (h : checkStep E s e = some t) : Included s t := by
  unfold checkStep at h
  split at h
  · cases h; exact mark_extends s e.head
  · cases h

theorem checkRun_extends (E : Graph n) (s t : BVec n) (cert : List (Edge n))
    (h : checkRun E s cert = some t) : Included s t := by
  induction cert generalizing s with
  | nil =>
      have he : s = t := Option.some.inj h
      subst t; exact included_refl s
  | cons e es ih =>
      simp only [checkRun] at h
      cases he : checkStep E s e with
      | none => simp [he] at h
      | some u =>
          have hu : checkRun E u es = some t := by simpa [he] using h
          exact included_trans (checkStep_extends E s u e he) (ih u hu)

theorem checkRun_append (E : Graph n) (s : BVec n) (xs ys : List (Edge n)) :
    checkRun E s (xs++ys) = (checkRun E s xs).bind (fun t => checkRun E t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
      simp only [List.cons_append,checkRun]
      cases he : checkStep E s e with
      | none => rfl
      | some t => exact ih t

theorem checkStep_mono (E : Graph n) (s s' t : BVec n) (e : Edge n)
    (inc : Included s s') (h : checkStep E s e = some t) :
    ∃ t', checkStep E s' e = some t' ∧ Included t t' := by
  unfold checkStep at h
  split at h
  next hg =>
    cases h
    have hp : enabled s' e = true := (enabled_iff s' e).mpr
      (fun p hm => inc p ((enabled_iff s e).mp hg.2 p hm))
    exact ⟨mark s' e.head,by simp [checkStep,hg.1,hp],mark_mono inc e.head⟩
  next => cases h

theorem checkRun_mono (E : Graph n) (s s' t : BVec n) (cert : List (Edge n))
    (inc : Included s s') (h : checkRun E s cert = some t) :
    ∃ t', checkRun E s' cert = some t' ∧ Included t t' := by
  induction cert generalizing s s' with
  | nil => cases h; exact ⟨s',rfl,inc⟩
  | cons e es ih =>
      simp only [checkRun] at h
      cases he : checkStep E s e with
      | none => simp [he] at h
      | some u =>
          have hu : checkRun E u es = some t := by simpa [he] using h
          obtain ⟨u',he',hi⟩ := checkStep_mono E s s' u e inc he
          obtain ⟨t',ht',hc⟩ := ih u u' hi hu
          exact ⟨t',by simp [checkRun,he',ht'],hc⟩

theorem checkStep_below_closed (E : Graph n) (b s t c : BVec n) (e : Edge n)
    (closed : Saturated E b c) (inc : Included s c) (h : checkStep E s e = some t) : Included t c := by
  unfold checkStep at h
  split at h
  next hg =>
    cases h
    have head : c e.head = true := closed.2 e hg.1
      (fun p hm => inc p ((enabled_iff s e).mp hg.2 p hm))
    intro v hv
    have hs : s v = true ∨ v = e.head := by simpa [mark] using hv
    rcases hs with hs | rfl
    · exact inc v hs
    · exact head
  next => cases h

theorem checkRun_below_closed (E : Graph n) (b s t c : BVec n) (cert : List (Edge n))
    (closed : Saturated E b c) (inc : Included s c) (h : checkRun E s cert = some t) : Included t c := by
  induction cert generalizing s with
  | nil => cases h; exact inc
  | cons e es ih =>
      simp only [checkRun] at h
      cases he : checkStep E s e with
      | none => simp [he] at h
      | some u =>
          apply ih u (checkStep_below_closed E b s u c e closed inc he)
          simpa [he] using h

theorem checker_sound (E : Graph n) (b : BVec n) (cert : List (Edge n)) (v : Fin n)
    (h : check E b cert v = true) : closure E b v = true := by
  unfold check at h
  cases hr : checkRun E b cert with
  | none => simp [hr] at h
  | some s =>
      have hv : s v = true := by simpa [hr] using h
      exact checkRun_below_closed E b b s (closure E b) cert (closure_closed E b)
        (closure_base E b) hr v hv

def Certified (E : Graph n) (b : BVec n) (v : Fin n) : Prop :=
  ∃ cert s, checkRun E b cert = some s ∧ s v = true

/-- Concatenate ordered certificates while retaining previously established
heads. Sharing is permitted; duplicate evidence is not required for soundness. -/
theorem collect_certificates (E : Graph n) (b s : BVec n) (ps : List (Fin n))
    (base : Included b s) (certified : ∀ p ∈ ps, Certified E b p) :
    ∃ cert t, checkRun E s cert = some t ∧ Included s t ∧ ∀ p ∈ ps, t p = true := by
  induction ps generalizing s with
  | nil => exact ⟨[],s,rfl,included_refl s,by simp⟩
  | cons p ps ih =>
      obtain ⟨cp,u,hcp,hp⟩ := certified p (by simp)
      obtain ⟨u',hcu,hinc⟩ := checkRun_mono E b s u cp base hcp
      have su := checkRun_extends E s u' cp hcu
      obtain ⟨cs,t,hcs,ut,all⟩ := ih u' (included_trans base su)
        (fun q hq => certified q (by simp [hq]))
      refine ⟨cp++cs,t,?_,included_trans su ut,?_⟩
      · rw [checkRun_append,hcu]; exact hcs
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ut q (hinc q hp)
        · exact all q hq

theorem derivation_has_certificate (E : Graph n) (b : BVec n) (v : Fin n)
    (h : Derives E b v) : Certified E b v := by
  induction h with
  | base v hv => exact ⟨[],b,rfl,hv⟩
  | edge e he hp ih =>
      obtain ⟨cert,s,hr,hbs,hs⟩ := collect_certificates E b b e.prem (included_refl b) ih
      have enabledS : enabled s e = true := (enabled_iff s e).mpr hs
      have next : checkStep E s e = some (mark s e.head) := by simp [checkStep,he,enabledS]
      refine ⟨cert++[e],mark s e.head,?_,mark_head s e.head⟩
      rw [checkRun_append,hr]
      simp only [Option.bind,checkRun,next]

theorem checker_complete (E : Graph n) (b : BVec n) (v : Fin n)
    (h : closure E b v = true) : ∃ cert, check E b cert v = true := by
  obtain ⟨cert,s,hr,hv⟩ := derivation_has_certificate E b v ((membership_iff_derives E b v).mp h)
  exact ⟨cert,by simp [check,hr,hv]⟩

theorem checker_sound_complete (E : Graph n) (b : BVec n) (v : Fin n) :
    (∃ cert, check E b cert v = true) ↔ closure E b v = true :=
  ⟨fun ⟨cert,h⟩ => checker_sound E b cert v h,checker_complete E b v⟩

end Round2.Hypergraph
