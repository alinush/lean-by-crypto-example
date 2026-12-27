/-
  4. AUDIT (Mechanical contract & axiom lock)

  Verifies that `Merkle.Proofs.merkleVCSecure` proves
  `VectorCommitment.Spec.CorrectAndSecure` for `Merkle.Construction.merkleVC`
  using only Lean's standard foundational axioms (no `sorryAx`, no custom
  `axiom`s, no `Lean.ofReduceBool`), and runs an executable sanity check on a
  4-element vector with a toy hash.
-/

import Spec
import Construction
import Proofs

namespace Merkle.Audit

open VectorCommitment.Spec
open Merkle.Construction

/--
  Explicitly pin the VC interface instantiated by `merkleVC`:
  power-of-two vector length `2 ^ d`, single-`Digest` commitment,
  cached `PerfectMerkleTree` auth data, and depth-`d` `MerklePath`.
-/
def scheme {α Digest : Type} [DecidableEq Digest]
    (d : Nat) (H : MerkleHashInput α Digest → Digest) :
    Scheme α (2 ^ d) Digest (PerfectMerkleTree α Digest d) (MerklePath Digest d) :=
  merkleVC H d

/-- Confirm `merkleVCSecure` satisfies `Spec.CorrectAndSecure` for `scheme`. -/
def verified {α Digest : Type} [DecidableEq Digest]
    (d : Nat) (H : MerkleHashInput α Digest → Digest) :
    CorrectAndSecure H (scheme d H) :=
  Merkle.Proofs.merkleVCSecure d H

/-- info: 'Merkle.Audit.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verified

/-! ### Executable sanity check: extracting a collision from two distinct 4-element vectors -/

private def toyHash : MerkleHashInput Nat Nat → Nat
  | .leaf v => v % 16
  | .node l r => (3 * l + 7 * r + 1) % 16

private def vecA : Vector Nat (2 ^ 2) := #v[1, 2, 3, 4]
private def vecB : Vector Nat (2 ^ 2) := #v[17, 2, 3, 4]

private def demoCollision : Collision toyHash :=
  (Merkle.Proofs.commitmentBinding (verified 2 toyHash)).commitment_binding
    vecA vecB (by decide) (by decide)

#guard demoCollision.x = .leaf 1
#guard demoCollision.y = .leaf 17

end Merkle.Audit
