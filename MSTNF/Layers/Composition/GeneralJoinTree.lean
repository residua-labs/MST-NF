import MSTNF.Layers.Hyper.Witnesses

import Init

namespace Residua.Round4.Join

abbrev Foot := Nat → Bool
abbrev Val := Nat → Bool

def agree (F : Foot) (v w : Val) : Prop :=
  ∀ i, F i = true → v i = w i

def union (F G : Foot) : Foot := fun i => F i || G i

def overlap (F G : Foot) : Foot := fun i => F i && G i

structure Bag where
  foot : Foot
  rel : Val → Prop
  stable : ∀ v w, agree foot v w → (rel v ↔ rel w)

inductive JoinTree where
  | root (bag : Bag) : JoinTree
  | attach (prior : JoinTree) (parent child : Bag) : JoinTree

def cover : JoinTree → Foot
  | .root b => b.foot
  | .attach prior _ child => union (cover prior) child.foot

def models : JoinTree → Val → Prop
  | .root b, v => b.rel v
  | .attach prior _ child, v => models prior v ∧ child.rel v

def contains : JoinTree → Bag → Prop
  | .root b, p => b = p
  | .attach prior _ child, p => contains prior p ∨ child = p

def running (previous : JoinTree) (parent child : Bag) : Prop :=
  ∀ i, child.foot i = true → cover previous i = true →
    parent.foot i = true

def projectSurjective (parent child : Bag) : Prop :=
  ∀ v, parent.rel v →
    ∃ w, child.rel w ∧ agree (overlap parent.foot child.foot) v w

def Good : JoinTree → Prop
  | .root b => ∃ v, b.rel v
  | .attach prev parent child =>
    Good prev ∧ contains prev parent ∧ running prev parent child ∧
    projectSurjective parent child

theorem agree_union_left (F G : Foot) (v w : Val)
    (h : agree (union F G) v w) : agree F v w := by
  intro i hi
  exact h i (by simp [union, hi])

theorem agree_union_right (F G : Foot) (v w : Val)
    (h : agree (union F G) v w) : agree G v w := by
  intro i hi
  exact h i (by simp [union, hi])

theorem models_congr :
    ∀ (t : JoinTree) (v w : Val),
      agree (cover t) v w → models t v → models t w := by
  intro t
  induction t with
  | root b =>
      intro v w h hv
      exact (b.stable v w h).mp hv
  | attach prev parent child ih =>
      intro v w h hv
      exact ⟨ih v w (agree_union_left _ _ _ _ h) hv.1,
        (child.stable v w (agree_union_right _ _ _ _ h)).mp hv.2⟩

theorem models_contains :
    ∀ (t : JoinTree) (parent : Bag) (v : Val),
      contains t parent → models t v → parent.rel v := by
  intro t
  induction t with
  | root bag =>
      intro parent v hc hm
      cases hc
      exact hm
  | attach prev p child ih =>
      intro parent v hc hm
      rcases hc with hp | heq
      · exact ih parent v hp hm.1
      · cases heq
        exact hm.2

def merge (F : Foot) (child current : Val) : Val :=
  fun i => if F i then child i else current i

theorem merge_preserves_previous (prev : JoinTree)
    (parent child : Bag) (cur next : Val)
    (hrun : running prev parent child)
    (hsep : agree (overlap parent.foot child.foot) cur next) :
    agree (cover prev) cur (merge child.foot next cur) := by
  intro i hi
  unfold merge
  by_cases hc : child.foot i = true
  · have hp : parent.foot i = true := hrun i hc hi
    simp [hc]
    exact hsep i (by simp [overlap, hp, hc])
  · simp [hc]

theorem merge_models_child (child : Bag) (cur next : Val)
    (h : child.rel next) :
    child.rel (merge child.foot next cur) := by
  have heq : agree child.foot next (merge child.foot next cur) := by
    intro i hi
    simp [merge, hi]
  exact (child.stable next (merge child.foot next cur) heq).mp h

theorem join_tree_global :
    ∀ t : JoinTree, Good t → ∃ v, models t v := by
  intro t
  induction t with
  | root b =>
      intro h
      exact h
  | attach prev parent child ih =>
      intro h
      rcases h with ⟨hgood, hcontains, hrun, hproject⟩
      obtain ⟨cur, hmodel⟩ := ih hgood
      have hparent : parent.rel cur :=
        models_contains prev parent cur hcontains hmodel
      obtain ⟨next, hchild, hsep⟩ := hproject cur hparent
      let merged := merge child.foot next cur
      have hprev : models prev merged :=
        models_congr prev cur merged
          (merge_preserves_previous prev parent child cur next hrun hsep)
          hmodel
      exact ⟨merged, hprev, merge_models_child child cur next hchild⟩

-- Two non-root attachments: the second is attached to the first child,
-- not the root, demonstrating a genuine length-two join-tree.
def trueBag : Bag where
  foot := fun _ => true
  rel := fun v => v 0 = true
  stable := by
    intro v w h
    have h0 : v 0 = w 0 := h 0 (by decide)
    constructor
    · intro hv
      change w 0 = true
      rw [← h0]
      exact hv
    · intro hw
      change v 0 = true
      rw [h0]
      exact hw


-- Separator-only frame does not preserve every joined row.
def rootRel (v : Val) : Prop := v 0 = true
def childRel (v : Val) : Prop := v 0 = true ∧ v 1 = true
def localUpdate (v : Val) : Val :=
  fun i => if i == 1 then false else v i

theorem separator_frame_example (v : Val) :
    (localUpdate v) 0 = v 0 := by
  simp [localUpdate]

theorem separator_frame_not_universal :
    ∃ v, rootRel v ∧ childRel v ∧
      (localUpdate v) 0 = v 0 ∧
      ¬ childRel (localUpdate v) := by
  let v : Val := fun _ => true
  refine ⟨v, rfl, ⟨rfl, rfl⟩, separator_frame_example v, ?_⟩
  simp [childRel, localUpdate]

-- Stronger context-uniform local certificates suffice for EVERY
-- sequence of update functions. This does not require join-tree acyclicity.
def preservesBag (b : Bag) (f : Val → Val) : Prop :=
  ∀ v, b.rel v → b.rel (f v)

def allLocalFrames (t : JoinTree) (f : Val → Val) : Prop :=
  ∀ b, contains t b → preservesBag b f

private theorem models_of_contains (t : JoinTree) (v : Val)
    (satisfies : ∀ b, contains t b → b.rel v) : models t v := by
  induction t with
  | root b => exact satisfies b rfl
  | attach prev _ child ih =>
      exact ⟨ih (fun b member => satisfies b (Or.inl member)), satisfies child (Or.inr rfl)⟩

theorem universal_join_preservation (t : JoinTree) (f : Val → Val)
    (hframes : allLocalFrames t f) :
    ∀ v, models t v → models t (f v) := by
  intro v hv
  let Member := {b : Bag // contains t b}
  have stable := Round2.MSTNFWitnesses.reuse_join_preservation
    (fun (b : Member) => b.val.rel) f (fun b => hframes b.val b.property) v
    (fun b => models_contains t b.val v b.property hv)
  exact models_of_contains t (f v) (fun b member => stable ⟨b, member⟩)

theorem every_finite_ordered_composition (t : JoinTree) :
    ∀ (fs : List (Val → Val)),
      (∀ f, f ∈ fs → allLocalFrames t f) →
      ∀ v, models t v → models t (fs.foldl (fun state f => f state) v) := by
  intro fs
  induction fs with
  | nil =>
      intro h v hv
      exact hv
  | cons f fs ih =>
      intro h v hv
      simp only [List.foldl_cons]
      apply ih
      · intro g hg
        exact h g (List.mem_cons_of_mem _ hg)
      · exact universal_join_preservation t f
          (h f (List.mem_cons_self ..)) v hv



def chain : JoinTree :=
  .attach (.attach (.root trueBag) trueBag trueBag) trueBag trueBag

theorem chain_good : Good chain := by
  unfold chain Good
  refine ⟨⟨⟨(fun _ => true), rfl⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · intro i hi _
    exact hi
  · intro v hv
    exact ⟨v, hv, by intro i hi; rfl⟩
  · exact Or.inr rfl
  · intro i hi _
    exact hi
  · intro v hv
    exact ⟨v, hv, by intro i hi; rfl⟩

theorem chain_nonempty : ∃ v, models chain v :=
  join_tree_global chain chain_good



-- Equality of separator projections yields the one-sided extension
-- certificate consumed by the arbitrary rooted join-tree induction.
def equalSeparatorProjections (parent child : Bag) : Prop :=
  ∀ s : Val,
    (∃ v, parent.rel v ∧
      agree (overlap parent.foot child.foot) v s) ↔
    (∃ w, child.rel w ∧
      agree (overlap parent.foot child.foot) w s)

theorem equal_projection_gives_extension (parent child : Bag)
    (heq : equalSeparatorProjections parent child) :
    projectSurjective parent child := by
  intro v hv
  have hleft : ∃ w, parent.rel w ∧
      agree (overlap parent.foot child.foot) w v :=
    ⟨v, hv, by intro i hi; rfl⟩
  obtain ⟨w, hw, hsep⟩ := (heq v).mp hleft
  exact ⟨w, hw, by intro i hi; exact (hsep i hi).symm⟩

#print axioms merge_preserves_previous
#print axioms merge_models_child
#print axioms join_tree_global
#print axioms universal_join_preservation
#print axioms every_finite_ordered_composition

end Residua.Round4.Join
