import MSTNF.Layers.Hyper.Certificate

namespace Round2.Authority

open Round2.Hypergraph

-- A productive edge has an independently checked representative for its head.
structure CheckedGraph (n : Nat) (Rep : Fin n → Type u) where
  edges : Graph n
  sigma : (v : Fin n) → Option (Rep v)
  checkedHead : ∀ e ∈ edges, ∃ r, sigma e.head = some r

theorem closure_base_or_representative (G : CheckedGraph n Rep) (b : BVec n)
    (v : Fin n) (h : closure G.edges b v = true) :
    b v = true ∨ ∃ r, G.sigma v = some r := by
  cases (membership_iff_derives G.edges b v).mp h with
  | base v hv => exact Or.inl hv
  | edge e he _ => exact Or.inr (G.checkedHead e he)

theorem closure_original_admission (G : CheckedGraph n Rep) (b admissible : BVec n)
    (representativeAdmitted : ∀ v r, G.sigma v = some r → admissible v = true)
    (seeds : ∀ v, b v = true → admissible v = true)
    (v : Fin n) (h : closure G.edges b v = true) : admissible v = true := by
  rcases closure_base_or_representative G b v h with hb | ⟨r, hr⟩
  · exact seeds v hb
  · exact representativeAdmitted v r hr

theorem certificate_original_admission (G : CheckedGraph n Rep) (b admissible : BVec n)
    (representativeAdmitted : ∀ v r, G.sigma v = some r → admissible v = true)
    (seeds : ∀ v, b v = true → admissible v = true)
    (cert : List (Edge n)) (v : Fin n) (h : check G.edges b cert v = true) :
    admissible v = true :=
  closure_original_admission G b admissible representativeAdmitted seeds v
    (checker_sound G.edges b cert v h)

#print axioms closure_base_or_representative
#print axioms closure_original_admission
#print axioms certificate_original_admission

end Round2.Authority
