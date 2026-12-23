/-
  2. CONSTRUCTION (The concrete binary Merkle tree scheme)

  Implements `Spec.Scheme` using a domain-separated binary Merkle tree.
  Contains ONLY executable data types and algorithms — no proofs or tactics.
-/

import Spec

namespace Merkle.Construction

open Merkle.Spec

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

/-- Package the binary Merkle tree algorithms as an instance of `Spec.Scheme`. -/
def merkleScheme [DecidableEq Digest] :
    Scheme α Path Digest (MerkleTree α) (Proof Digest) where
  lookup := lookup
  commit := root H
  prove := prove H
  verify := verify H

end Algorithms

end Merkle.Construction
