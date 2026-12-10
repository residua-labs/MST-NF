import MSTNF.Layers.Boolean.RankedCheck
namespace MSTNF.Boolean.NegativeGraphCheck

open Round2 Round2.Hypergraph RankedSelection RankedCheck

/-- A graph edge is retained in the ordered rule range of its head.  The
payload is irrelevant to a Boolean negative certificate, so it is unit. -/
def graphProgram (edges : Graph n) (seed : BVec n) : Program n Unit :=
  { seed := seed
    rules := fun head =>
      (edges.filter (fun e => decide (e.head = head))).map
        (fun e => ⟨e.prem, ()⟩) }

theorem graphProgram_members (edges : Graph n) (seed : BVec n) (e : Edge n) :
    e ∈ (graphProgram edges seed).graph ↔ e ∈ edges := by
  rw [RankedSelection.graph_members]
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨original, hfilter, heq⟩ := List.mem_map.mp hr
    obtain ⟨hin, hhead⟩ := List.mem_filter.mp hfilter
    have hhead' : original.head = e.head := by
      simpa only [decide_eq_true_eq] using hhead
    cases e with
    | mk head prem =>
      simp only at hhead'
      cases hhead'
      cases heq
      cases hp
      exact hin
  · intro hin
    refine ⟨⟨e.prem, ()⟩, ?_, rfl⟩
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨hin, by simp⟩, rfl⟩

theorem graphProgram_graph (edges : Graph n) (seed : BVec n) :
    ∀ e, e ∈ (graphProgram edges seed).graph ↔ e ∈ edges :=
  graphProgram_members edges seed

theorem graphProgram_derives (edges : Graph n) (seed : BVec n)
    (target : Fin n) (derived : Derives edges seed target) :
    Derives (graphProgram edges seed).graph
      (graphProgram edges seed).seed target := by
  change Derives (graphProgram edges seed).graph seed target
  induction derived with
  | base v hv => exact .base v hv
  | edge e he _ ih =>
      exact .edge e ((graphProgram_members edges seed e).mpr he) ih

theorem graphProgram_saturated_iff (edges : Graph n) (seed model : BVec n) :
    Saturated (graphProgram edges seed).graph seed model ↔
      Saturated edges seed model := by
  constructor
  · intro h
    exact ⟨h.1, fun e he => h.2 e ((graphProgram_members edges seed e).mpr he)⟩
  · intro h
    exact ⟨h.1, fun e he => h.2 e ((graphProgram_members edges seed e).mp he)⟩

/-- The executable checker accepts exactly a base-containing closed model
that excludes the queried target.  It does not authenticate a captured edge
range; the caller must establish that the supplied graph is complete. -/
def checkNegative (edges : Graph n) (seed model : BVec n) (target : Fin n) : Bool :=
  RankedCheck.negative (graphProgram edges seed) model target

theorem checkNegative_iff (edges : Graph n) (seed model : BVec n)
    (target : Fin n) :
    checkNegative edges seed model target = true ↔
      Saturated edges seed model ∧ model target = false := by
  constructor
  · intro accepted
    obtain ⟨checked, absent⟩ :=
      (Bool.and_eq_true _ _).mp accepted
    have closed := (RankedCheck.checkModel_iff (graphProgram edges seed) model).mp checked
    change Saturated (graphProgram edges seed).graph seed model at closed
    exact ⟨(graphProgram_saturated_iff edges seed model).mp closed,
      by simpa only [Bool.not_eq_true'] using absent⟩
  · rintro ⟨closed, absent⟩
    apply (Bool.and_eq_true _ _).mpr
    constructor
    · apply (RankedCheck.checkModel_iff (graphProgram edges seed) model).mpr
      change Saturated (graphProgram edges seed).graph seed model
      exact (graphProgram_saturated_iff edges seed model).mpr closed
    · simpa only [Bool.not_eq_true'] using absent

theorem checkNegative_sound (edges : Graph n) (seed model : BVec n)
    (target : Fin n) (accepted : checkNegative edges seed model target = true) :
    ¬ Derives edges seed target := by
  obtain ⟨closed, absent⟩ := (checkNegative_iff edges seed model target).mp accepted
  intro derived
  have member : closure edges seed target = true :=
    (membership_iff_derives edges seed target).mpr derived
  have inModel := (least_fixed_point edges seed).2 model closed target member
  rw [absent] at inModel
  cases inModel

/-- A scoped negative certificate is valid against a larger graph when the
captured head ranges and seeds are complete wherever the scope is open.  The
checker itself also verifies that every premise of a captured open head stays
inside the scope.  The completeness premises need an authenticated source. -/
def checkScopedNegative (captured : Graph n) (seed scope model : BVec n)
    (target : Fin n) : Bool :=
  RankedCheck.scopedNegative (graphProgram captured seed) scope model target

theorem checkScopedNegative_completeRead_sound
    (captured full : Graph n) (capturedSeed fullSeed scope model : BVec n)
    (target : Fin n)
    (seed_complete : ∀ v, scope v = true → fullSeed v = true → capturedSeed v = true)
    (head_complete : ∀ e, scope e.head = true → e ∈ full → e ∈ captured)
    (accepted : checkScopedNegative captured capturedSeed scope model target = true) :
    ¬ Derives full fullSeed target := by
  have rejected : ¬ Derives (graphProgram full fullSeed).graph
      (graphProgram full fullSeed).seed target := by
    apply RankedCheck.scopedNegative_completeRead_sound
      (graphProgram captured capturedSeed) (graphProgram full fullSeed)
      scope model target
    · exact seed_complete
    · intro e opened mem
      exact (graphProgram_members captured capturedSeed e).mpr
        (head_complete e opened ((graphProgram_members full fullSeed e).mp mem))
    · exact accepted
  intro derived
  exact rejected (graphProgram_derives full fullSeed target derived)

/-- Planted omission control: the candidate model is closed only if the
target's head range omits the real enabled rule.  Range completeness is thus
an indispensable premise of the full-graph negative theorem. -/
private def omissionSeed : BVec 2 := fun v => decide (v = 0)
private def omissionModel : BVec 2 := fun v => decide (v = 0)
private def omittedRule : Edge 2 := ⟨1, [0]⟩

#guard checkNegative [] omissionSeed omissionModel 1
#guard !(checkNegative [omittedRule] omissionSeed omissionModel 1)

end MSTNF.Boolean.NegativeGraphCheck
