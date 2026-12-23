/-
  4. AUDIT (Mechanical contract & axiom lock)

  Verifies that `Proofs.merkleSecure` proves `Spec.CorrectAndSecure` for
  `Construction.merkleScheme` using only Lean's standard foundational axioms
  (no `sorryAx`, no custom `axiom`s, no `Lean.ofReduceBool`), and runs an
  executable sanity check on a toy hash.
-/

import Spec
import Construction
import Proofs

namespace Merkle.Audit

open Merkle.Spec
open Merkle.Construction

/-- Confirm `Proofs.merkleSecure` satisfies the exact spec for `Construction.merkleScheme`. -/
def verified {α Digest : Type} [DecidableEq Digest]
    (H : HashInput α Digest → Digest) :
    CorrectAndSecure H (merkleScheme H) :=
  Merkle.Proofs.merkleSecure H

/-- info: 'Merkle.Audit.verified' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms verified

/-! ### Executable sanity check: running the collision extractor on a toy hash -/

private def toyHash : HashInput Nat Nat → Nat
  | .leaf v => v % 16
  | .node l r => (3 * l + 7 * r + 1) % 16

private def treeA : MerkleTree Nat :=
  .node (.leaf 1) (.leaf 2)

private def treeB : MerkleTree Nat :=
  .node (.leaf 17) (.leaf 2)

private def demoCollision : Collision toyHash :=
  (verified toyHash).commitment_binding treeA treeB (by decide) (by decide)

#guard demoCollision.x = .leaf 1
#guard demoCollision.y = .leaf 17

end Merkle.Audit
