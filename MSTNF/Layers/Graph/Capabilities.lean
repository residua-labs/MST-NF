import MSTNF.algorithms.MSTNFCompositionBasicMWE
import MSTNF.algorithms.MSTNFCompositionProdMWE
/-!
Optional typed capabilities over the execution model.

Every structure is phrased directly over `activeClass M c := ∃ raw, M.q raw = c`
so the pinned `ExecModel` stays unchanged and no existing model changes meaning:

1. `SectionProfile`: canonical reification `reify : M.Rep → M.Raw` on reachable
   classes, bundling `hasMSTNFProfile M` so representative existence on active
   admissible classes is non-vacuous (`sigma := fun _ => none` cannot inhabit it).
2. `RealizesProfile`: soundness of returned representatives on reachable classes
   with respect to an externally specified, context-bound relation `Realizes`
   quantified at the model's context `ctx`. `RealizesAvailability` and
   `RealizesCompleteness` remain separately named requirements.
3. `StrictGateProfile`: on reachable classes, admissibility is equivalent to
   `rho c = none ∧ ∃ p, sigma c = some p`. Suitable for strict validation gates
   (and preserved by `prodModel` with multi-cause `ProdResidue.both`), not for
   `incrNF` fuel-exhausted runs.
4. `NamedRefusalProfile`: every residue emitted on a reachable class satisfies
   an externally defined tag-specific predicate `Refutes r c`. For resource
   limits or missing evidence, `Refutes` states that fact about the attempt,
   not logical falsity of a proposition. `IsolatedFaultSelection` is kept
   separate for callers that additionally claim diagnostic precedence.
-/

namespace NfCompose

open MSTNecessityExecModelMWE

/-- Canonical reification capability on reachable (`activeClass`) classes.
    Requires `hasMSTNFProfile M` so `sigma` cannot vacuously return `none` on
    active admissible classes. -/
structure SectionProfile (M : ExecModel) where
  profile : hasMSTNFProfile M
  reify : M.Rep → M.Raw
  section_law : ∀ (c : M.Class) (p : M.Rep),
    activeClass M c → M.sigma c = some p → M.q (reify p) = c

theorem SectionProfile.admitted_has_section {M : ExecModel} (S : SectionProfile M)
    {c : M.Class} (hc : activeClass M c) (hadm : M.admissible c = true) :
    ∃ p : M.Rep, M.sigma c = some p ∧ M.q (S.reify p) = c := by
  have hsig := S.profile.2.2.2 c hc hadm
  cases hs : M.sigma c with
  | none => exact absurd hs hsig
  | some p => exact ⟨p, rfl, S.section_law c p hc hs⟩

theorem SectionProfile.sigma_injective_on_active {M : ExecModel} (S : SectionProfile M)
    {c1 c2 : M.Class} {p : M.Rep}
    (hc1 : activeClass M c1) (hc2 : activeClass M c2)
    (hs1 : M.sigma c1 = some p) (hs2 : M.sigma c2 = some p) :
    c1 = c2 := by
  have h1 := S.section_law c1 p hc1 hs1
  have h2 := S.section_law c2 p hc2 hs2
  exact h1.symm.trans h2

/-- Execution-result capability on reachable (`activeClass`) classes, bound to an
    independently specified relation `Realizes` at the model's context `ctx`. -/
structure RealizesProfile {Context : Type u} (M : ExecModel) (ctx : Context)
    (Realizes : Context → M.Class → M.Rep → Prop) : Prop where
  profile : hasMSTNFProfile M
  realizes_on_active : ∀ (c : M.Class) (r : M.Rep),
    activeClass M c → M.sigma c = some r → Realizes ctx c r

theorem RealizesProfile.admitted_realizes {Context : Type u} {M : ExecModel}
    {ctx : Context} {Realizes : Context → M.Class → M.Rep → Prop}
    (R : RealizesProfile M ctx Realizes)
    {c : M.Class} (hc : activeClass M c) (hadm : M.admissible c = true) :
    ∃ r : M.Rep, M.sigma c = some r ∧ Realizes ctx c r := by
  have hsig := R.profile.2.2.2 c hc hadm
  cases hs : M.sigma c with
  | none => exact absurd hs hsig
  | some r => exact ⟨r, rfl, R.realizes_on_active c r hc hs⟩

/-- Separately named availability requirement on a context-scoped supported domain. -/
structure RealizesAvailability {Context : Type u} (M : ExecModel) (ctx : Context)
    (Supported : Context → M.Class → Prop) : Prop where
  available_on_active : ∀ c : M.Class,
    activeClass M c → Supported ctx c → ∃ r : M.Rep, M.sigma c = some r

/-- Separately named completeness requirement relative to `Realizes` at `ctx`. -/
structure RealizesCompleteness {Context : Type u} (M : ExecModel) (ctx : Context)
    (Realizes : Context → M.Class → M.Rep → Prop) : Prop where
  complete_on_active : ∀ (c : M.Class) (r : M.Rep),
    activeClass M c → Realizes ctx c r →
      M.admissible c = true ∧ ∃ r' : M.Rep, M.sigma c = some r'

/-- Strict validation-gate capability on reachable (`activeClass`) classes:
    admission holds iff there is no residue and a representative is present. -/
structure StrictGateProfile (M : ExecModel) : Prop where
  profile : hasMSTNFProfile M
  strict_gate : ∀ c : M.Class, activeClass M c →
    (M.admissible c = true ↔ (M.rho c = none ∧ ∃ p : M.Rep, M.sigma c = some p))

theorem StrictGateProfile.admitted_rho_none {M : ExecModel} (S : StrictGateProfile M)
    {c : M.Class} (hc : activeClass M c) (hadm : M.admissible c = true) :
    M.rho c = none :=
  ((S.strict_gate c hc).mp hadm).1

theorem StrictGateProfile.rho_some_inadmissible {M : ExecModel} (S : StrictGateProfile M)
    {c : M.Class} {r : M.Residue} (hc : activeClass M c) (hrho : M.rho c = some r) :
    M.admissible c = false := by
  cases hadm : M.admissible c with
  | false => rfl
  | true =>
    have hnone := S.admitted_rho_none hc hadm
    cases hrho.symm.trans hnone

theorem StrictGateProfile.rho_some_sigma_none {M : ExecModel} (S : StrictGateProfile M)
    {c : M.Class} {r : M.Residue} (hc : activeClass M c) (hrho : M.rho c = some r) :
    M.sigma c = none := by
  have hadm := S.rho_some_inadmissible hc hrho
  cases hs : M.sigma c with
  | none => rfl
  | some p =>
    have htrue := S.profile.2.1 c p hs
    cases hadm.symm.trans htrue

/-- Product composition (`ProdResidue.both`) preserves `StrictGateProfile`:
    one canonical diagnostic object may carry simultaneous component causes. -/
theorem prod_strictGate {M1 M2 : ExecModel}
    (S1 : StrictGateProfile M1) (S2 : StrictGateProfile M2) :
    StrictGateProfile (prodModel M1 M2) where
  profile := prod_profile M1 M2 S1.profile S2.profile
  strict_gate := by
    intro c hc
    rcases c with ⟨c1, c2⟩
    have ⟨hc1, hc2⟩ := (prod_active_iff M1 M2 c1 c2).mp hc
    constructor
    · intro hadm
      have hadmAnd : (M1.admissible c1 && M2.admissible c2) = true := by
        simpa [prodModel] using hadm
      have ⟨ha1, ha2⟩ := bool_and_true hadmAnd
      rcases (S1.strict_gate c1 hc1).mp ha1 with ⟨hr1, p1, hs1⟩
      rcases (S2.strict_gate c2 hc2).mp ha2 with ⟨hr2, p2, hs2⟩
      refine ⟨?_, ⟨.both p1 p2, ?_⟩⟩
      · simp [prodModel, prodRhoOf, ha1, ha2]
      · simp [prodModel, prodSigmaOf, hs1, hs2]
    · rintro ⟨_, p, hsig⟩
      cases hs1 : M1.sigma c1 with
      | none => simp [prodModel, prodSigmaOf, hs1] at hsig
      | some p1 =>
        cases hs2 : M2.sigma c2 with
        | none => simp [prodModel, prodSigmaOf, hs1, hs2] at hsig
        | some p2 =>
          have ha1 := S1.profile.2.1 c1 p1 hs1
          have ha2 := S2.profile.2.1 c2 p2 hs2
          simp [prodModel, ha1, ha2]

/-- Tag-specific named-refusal capability on reachable (`activeClass`) classes:
    every emitted residue code satisfies its externally defined `Refutes` predicate. -/
structure NamedRefusalProfile (M : ExecModel)
    (Refutes : M.Residue → M.Class → Prop) : Prop where
  profile : hasMSTNFProfile M
  named_refusal : ∀ (c : M.Class) (r : M.Residue),
    activeClass M c → M.rho c = some r → Refutes r c

theorem NamedRefusalProfile.inadmissible_has_named_refusal {M : ExecModel}
    {Refutes : M.Residue → M.Class → Prop}
    (N : NamedRefusalProfile M Refutes)
    {c : M.Class} (hc : activeClass M c) (hadm : M.admissible c = false) :
    ∃ r : M.Residue, M.rho c = some r ∧ Refutes r c := by
  have hrho := N.profile.2.2.1 c hc hadm
  cases hr : M.rho c with
  | none => exact absurd hr hrho
  | some r => exact ⟨r, rfl, N.named_refusal c r hc hr⟩

/-- Separately named diagnostic-selection requirement for callers claiming
    isolated-fault tag selection in addition to refusal soundness. -/
structure IsolatedFaultSelection (M : ExecModel)
    (Planted : M.Residue → M.Class → Prop) : Prop where
  selects_expected : ∀ (c : M.Class) (r : M.Residue),
    activeClass M c → Planted r c → M.rho c = some r

/-! Vacuity guard for `SectionProfile`: without `hasMSTNFProfile`, `sigma = none`
    satisfies the bare section implication vacuously on an active admitted class,
    but cannot inhabit `SectionProfile`. -/

def vacuousNoSigmaModel : ExecModel where
  Raw := Unit
  Class := Unit
  Rep := Unit
  Residue := Unit
  Outcome := Unit
  q := id
  evalRaw := id
  evalClass := id
  admissible := fun _ => true
  rho := fun _ => none
  sigma := fun _ => none

theorem vacuousNoSigma_bare_implication :
    ∀ (c : vacuousNoSigmaModel.Class) (p : vacuousNoSigmaModel.Rep),
      activeClass vacuousNoSigmaModel c →
      vacuousNoSigmaModel.sigma c = some p →
      vacuousNoSigmaModel.q p = c := by
  intro _ _ _ hs
  cases hs

theorem vacuousNoSigma_no_sectionProfile :
    SectionProfile vacuousNoSigmaModel → False := by
  intro S
  exact S.profile.2.2.2 () ⟨(), rfl⟩ rfl rfl

end NfCompose
