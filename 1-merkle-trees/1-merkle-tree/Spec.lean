/-
  TRUSTED AUDIT SURFACE (Specification + Security Contract)

  Read ONLY this file (together with `Audit.lean`'s axiom lock) to audit what
  we modeled and what we proved. No proofs or tactics live here.
-/

namespace Merkle

/-! ### 1. Data types -/

/-- Which child to descend into at an internal node of a binary Merkle tree. -/
inductive Side where
  | left
  | right
deriving DecidableEq, Repr

/-- A path from the root of a binary Merkle tree down to a leaf. -/
abbrev Path := List Side

/-- A binary Merkle tree storing leaf values of type `α`. -/
inductive MerkleTree (α : Type) where
  | leaf (value : α)
  | node (left right : MerkleTree α)
deriving DecidableEq, Repr

/--
  Domain-separated input to the hash function `H`:
  - `.leaf v` hashes a leaf value `v` (in practice: `H(0x00 || v)`),
  - `.node l r` hashes two child digests `l, r` (in practice: `H(0x01 || l || r)`).

  Because `.leaf` and `.node` are distinct constructors of an `inductive` type,
  Lean guarantees `HashInput.leaf v ≠ HashInput.node l r`.
-/
inductive HashInput (α Digest : Type) where
  | leaf (value : α)
  | node (left right : Digest)
deriving DecidableEq, Repr

/-- One step of a Merkle inclusion proof (stored top-down from root to leaf). -/
structure ProofStep (Digest : Type) where
  side : Side
  sibling : Digest
deriving DecidableEq, Repr

/-- A Merkle inclusion proof is a top-down list of `ProofStep`s. -/
abbrev Proof (Digest : Type) := List (ProofStep Digest)

/-- Extract the root-to-leaf `Path` encoded by an inclusion proof. -/
def Proof.path {Digest : Type} (π : Proof Digest) : Path :=
  π.map ProofStep.side

/-! ### 2. Merkle tree algorithms -/

section Algorithms

variable {α Digest : Type}
variable (H : HashInput α Digest → Digest)

/-- Compute the Merkle root digest of a tree `t`. -/
def root : MerkleTree α → Digest
  | .leaf v => H (.leaf v)
  | .node l r => H (.node (root l) (root r))

/-- Look up the leaf at `path` in `t`, returning `none` if `path` does not match `t`'s shape. -/
def lookup : MerkleTree α → Path → Option α
  | .leaf v, [] => some v
  | .node l _, .left :: rest => lookup l rest
  | .node _ r, .right :: rest => lookup r rest
  | _, _ => none

/-- Generate a Merkle inclusion proof for the leaf at `path` in `t`. -/
def prove : MerkleTree α → Path → Option (Proof Digest)
  | .leaf _, [] => some []
  | .node l r, .left :: rest =>
      (prove l rest).map (fun π => ⟨.left, root H r⟩ :: π)
  | .node l r, .right :: rest =>
      (prove r rest).map (fun π => ⟨.right, root H l⟩ :: π)
  | _, _ => none

/-- Recompute the candidate root digest from a leaf `v` and an inclusion proof `π`. -/
def recomputeRoot (v : α) : Proof Digest → Digest
  | [] => H (.leaf v)
  | ⟨.left, sib⟩ :: rest => H (.node (recomputeRoot v rest) sib)
  | ⟨.right, sib⟩ :: rest => H (.node sib (recomputeRoot v rest))

/-- Verify a Merkle inclusion proof `π` for leaf `v` at `path` against expected root `r`. -/
def verify [DecidableEq Digest] (r : Digest) (p : Path) (v : α) (π : Proof Digest) : Bool :=
  decide (π.path = p ∧ recomputeRoot H v π = r)

end Algorithms

/-! ### 3. Security primitive & full correctness/security contract -/

/--
  A concrete hash collision for `H`: two distinct domain-separated inputs `x ≠ y`
  such that `H x = H y`.

  Lives in `Type` (not `Prop`), so every binding field below is a constructive
  reduction that explicitly outputs the colliding pair `(x, y)`.
-/
structure Collision {α Digest : Type} (H : HashInput α Digest → Digest) where
  x : HashInput α Digest
  y : HashInput α Digest
  neq : x ≠ y
  eq_hash : H x = H y

/--
  The complete specification (correctness + binding security) for our binary
  Merkle tree scheme under an arbitrary hash function `H`.

  Any implementation in `Proofs.lean` must inhabit every field of this contract.
-/
structure MerkleContract {α Digest : Type} [DecidableEq Digest]
    (H : HashInput α Digest → Digest) where
  /-- Correctness (existence): every valid leaf in `t` has an honestly-generated proof that verifies. -/
  prove_correct :
    ∀ (t : MerkleTree α) (p : Path) (v : α),
      lookup t p = some v →
      ∃ π, prove H t p = some π ∧
           π.path = p ∧
           recomputeRoot H v π = root H t

  /-- Correctness (`verify` accepts): any proof produced by `prove` for a valid leaf passes `verify`. -/
  verify_prove :
    ∀ (t : MerkleTree α) (p : Path) (v : α) (π : Proof Digest),
      lookup t p = some v →
      prove H t p = some π →
      verify H (root H t) p v π = true

  /--
    Position binding: two valid proofs for distinct leaves `v₁ ≠ v₂` at the same
    path `p` under the same root `r` yield an explicit collision in `H`.
  -/
  position_binding :
    ∀ (r : Digest) (p : Path) (v₁ v₂ : α) (π₁ π₂ : Proof Digest),
      v₁ ≠ v₂ →
      verify H r p v₁ π₁ = true →
      verify H r p v₂ π₂ = true →
      Collision H

  /--
    Tree binding (arbitrary depth): any proof `π` that recomputes `root H t`
    either authenticates the real leaf at `π.path` in `t`, or yields a collision
    in `H` (with depth mismatches caught directly by domain separation).
  -/
  tree_binding :
    [DecidableEq α] →
    ∀ (t : MerkleTree α) (v : α) (π : Proof Digest),
      recomputeRoot H v π = root H t →
      PSum (lookup t π.path = some v) (Collision H)

  /--
    Whole-tree (commitment) binding: two distinct trees `t₁ ≠ t₂` with the same
    root digest yield an explicit collision in `H`.
  -/
  whole_tree_binding :
    [DecidableEq α] →
    ∀ (t₁ t₂ : MerkleTree α),
      t₁ ≠ t₂ →
      root H t₁ = root H t₂ →
      Collision H

end Merkle
