/-
  MECHANICAL AUDIT CHECK

  Verifies that `Proofs.merkleContract` satisfies `Spec.MerkleContract` using
  only Lean's standard foundational axioms (no `sorryAx`, no custom `axiom`s,
  no `Lean.ofReduceBool`), and runs an executable sanity check on a toy hash.
-/

import Spec
import Proofs

namespace Merkle.Audit

/-- Confirm `Proofs.merkleContract` has the exact contracted type from `Spec.lean`. -/
def verified {α Digest : Type} [DecidableEq Digest]
    (H : HashInput α Digest → Digest) : MerkleContract H :=
  Merkle.Proofs.merkleContract H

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
  (verified toyHash).whole_tree_binding treeA treeB (by decide) (by decide)

#guard demoCollision.x = .leaf 1
#guard demoCollision.y = .leaf 17

end Merkle.Audit
