import algorithms.ResiduaRCCFormalCore
namespace Residua.RCC.ProofCarryingOutcome

open Residua.RCC

universe u a c w m h

/-- One certified internal successor, including its structural decrease. -/
structure CertifiedAdvance
    (State : Type u)
    (measure : State → Nat)
    (AdvancePacket : State → State → Type a)
    (state : State) where
  next : State
  certificate : AdvancePacket state next
  decreases : measure next < measure state

/--
The proof-carrying branch vocabulary for one executable RCC instance.

The readers are ordinary total Lean functions.  They return either an indexed
certificate or `none`; there is no caller-supplied final branch tag.
-/
structure BranchSystem where
  State : Type u
  measure : State → Nat

  ClosedPacket : State → Type c
  AdvancePacket : State → State → Type a
  WakePacket : State → Type w
  MigrationPacket : State → Type m
  HaltPacket : State → Type h

  closedAt :
    (state : State) → Option (ClosedPacket state)
  advanceAt :
    (state : State) →
      Option (CertifiedAdvance State measure AdvancePacket state)
  wakeAt :
    (state : State) → Option (WakePacket state)
  migrationAt :
    (state : State) → Option (MigrationPacket state)
  haltAt :
    (state : State) → HaltPacket state

/-- One common open-state decision tree. -/
inductive OpenOutcome
    (K : BranchSystem) (state : K.State) where
  | advanced
      (next : K.State)
      (certificate : K.AdvancePacket state next)
      (decreases : K.measure next < K.measure state)
  | await
      (certificate : K.WakePacket state)
  | reepoch
      (certificate : K.MigrationPacket state)
  | halt
      (certificate : K.HaltPacket state)

/--
Only the common derivation selects a branch.  The priority is fixed:
`Advanced > Await > Reepoch > Halt`.
-/
def deriveOpen (K : BranchSystem) (state : K.State) :
    OpenOutcome K state :=
  match K.advanceAt state with
  | some next =>
      .advanced next.next next.certificate next.decreases
  | none =>
      match K.wakeAt state with
      | some wake => .await wake
      | none =>
          match K.migrationAt state with
          | some migration => .reepoch migration
          | none => .halt (K.haltAt state)

/-- The four externally visible outcomes, all proof-carrying. -/
inductive NormalizeOutcome (K : BranchSystem) where
  | closed
      (state : K.State)
      (certificate : K.ClosedPacket state)
  | await
      (state : K.State)
      (certificate : K.WakePacket state)
  | reepoch
      (state : K.State)
      (certificate : K.MigrationPacket state)
  | halt
      (state : K.State)
      (certificate : K.HaltPacket state)

namespace NormalizeOutcome

end NormalizeOutcome

/--
Well-founded same-epoch normalization.  No external branch recurses.
-/
def normalize (K : BranchSystem) (state : K.State) :
    NormalizeOutcome K :=
  match K.closedAt state with
  | some closed => .closed state closed
  | none =>
      match deriveOpen K state with
      | .advanced next _ _decreases =>
          normalize K next
      | .await wake =>
          .await state wake
      | .reepoch migration =>
          .reepoch state migration
      | .halt residue =>
          .halt state residue
termination_by K.measure state
decreasing_by exact _decreases

/--
The closed reader is exact when every semantically available closed packet is
returned.  Soundness is inherent in the dependent codomain of `closedAt`.
-/
structure ClosedReaderComplete (K : BranchSystem) : Prop where
  complete :
    ∀ state,
      Nonempty (K.ClosedPacket state) →
        ∃ certificate, K.closedAt state = some certificate

/--
Exactness of every optional branch reader.  This is the closed-world premise
that prevents a reader from hiding a lawful higher-priority continuation and
thereby selecting Await, Reepoch, or Halt too early.
-/
structure BranchReadersComplete (K : BranchSystem) : Prop where
  closed : ClosedReaderComplete K
  advance :
    ∀ state,
      Nonempty
          (CertifiedAdvance K.State K.measure K.AdvancePacket state) →
        ∃ certificate, K.advanceAt state = some certificate
  wake :
    ∀ state,
      Nonempty (K.WakePacket state) →
        ∃ certificate, K.wakeAt state = some certificate
  migration :
    ∀ state,
      Nonempty (K.MigrationPacket state) →
        ∃ certificate, K.migrationAt state = some certificate

end Residua.RCC.ProofCarryingOutcome
