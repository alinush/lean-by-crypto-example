/-
  Learning Lean by Formalizing Cryptography — Part 1, Example 1:
  Binary Merkle trees, inclusion proofs, and proof of correctness.
-/

namespace MerkleCorrectness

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
  One step of a Merkle inclusion proof (stored top-down from root to leaf):
  - `side`: whether the proved leaf lies in the left or right subtree at this level,
  - `sibling`: the root digest of the *other* (sibling) subtree.
-/
structure ProofStep (Digest : Type) where
  side : Side
  sibling : Digest
deriving DecidableEq, Repr

/-- A Merkle inclusion proof is a top-down list of `ProofStep`s. -/
abbrev Proof (Digest : Type) := List (ProofStep Digest)

/-- Extract the root-to-leaf `Path` encoded by an inclusion proof. -/
def Proof.path {Digest : Type} (π : Proof Digest) : Path :=
  π.map ProofStep.side

section MerkleOps

variable {α Digest : Type}
variable (hLeaf : α → Digest) (hNode : Digest → Digest → Digest)

/-- Compute the Merkle root digest of a tree `t`. -/
def root : MerkleTree α → Digest
  | .leaf v => hLeaf v
  | .node l r => hNode (root l) (root r)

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
      (prove l rest).map (fun π => ⟨.left, root hLeaf hNode r⟩ :: π)
  | .node l r, .right :: rest =>
      (prove r rest).map (fun π => ⟨.right, root hLeaf hNode l⟩ :: π)
  | _, _ => none

/-- Recompute the candidate root digest from a leaf `v` and an inclusion proof `π`. -/
def recomputeRoot (v : α) : Proof Digest → Digest
  | [] => hLeaf v
  | ⟨.left, sib⟩ :: rest => hNode (recomputeRoot v rest) sib
  | ⟨.right, sib⟩ :: rest => hNode sib (recomputeRoot v rest)

/-- Verify a Merkle inclusion proof `π` for leaf `v` at `path` against expected root `r`. -/
def verify [DecidableEq Digest] (r : Digest) (p : Path) (v : α) (π : Proof Digest) : Bool :=
  decide (π.path = p ∧ recomputeRoot hLeaf hNode v π = r)

/-- Every honestly generated proof records the exact path that was queried. -/
theorem prove_path (t : MerkleTree α) (p : Path) (π : Proof Digest)
    (hπ : prove hLeaf hNode t p = some π) :
    π.path = p := by
  induction t generalizing p π with
  | leaf v =>
      cases p with
      | nil =>
          simp [prove] at hπ
          subst hπ
          rfl
      | cons s rest =>
          simp [prove] at hπ
  | node l r ihl ihr =>
      cases p with
      | nil =>
          simp [prove] at hπ
      | cons s rest =>
          cases s with
          | left =>
              simp only [prove, Option.map_eq_some_iff] at hπ
              obtain ⟨π', hπ', rfl⟩ := hπ
              have ih := ihl rest π' hπ'
              simpa [Proof.path] using ih
          | right =>
              simp only [prove, Option.map_eq_some_iff] at hπ
              obtain ⟨π', hπ', rfl⟩ := hπ
              have ih := ihr rest π' hπ'
              simpa [Proof.path] using ih

/--
  **Correctness (existence):** whenever `lookup t p = some v`, `prove` succeeds
  and produces an inclusion proof `π` whose path equals `p` and whose recomputed
  root equals `root t`.
-/
theorem prove_correct (t : MerkleTree α) (p : Path) (v : α)
    (hlookup : lookup t p = some v) :
    ∃ π, prove hLeaf hNode t p = some π ∧
         π.path = p ∧
         recomputeRoot hLeaf hNode v π = root hLeaf hNode t := by
  induction t generalizing p with
  | leaf w =>
      cases p with
      | nil =>
          simp [lookup] at hlookup
          subst hlookup
          exact ⟨[], rfl, rfl, rfl⟩
      | cons s rest =>
          simp [lookup] at hlookup
  | node l r ihl ihr =>
      cases p with
      | nil =>
          simp [lookup] at hlookup
      | cons s rest =>
          cases s with
          | left =>
              simp [lookup] at hlookup
              obtain ⟨π', hprove', hpath', hroot'⟩ := ihl rest hlookup
              refine ⟨⟨.left, root hLeaf hNode r⟩ :: π', ?_, ?_, ?_⟩
              · simp [prove, hprove']
              · simpa [Proof.path] using hpath'
              · simp [recomputeRoot, root, hroot']
          | right =>
              simp [lookup] at hlookup
              obtain ⟨π', hprove', hpath', hroot'⟩ := ihr rest hlookup
              refine ⟨⟨.right, root hLeaf hNode l⟩ :: π', ?_, ?_, ?_⟩
              · simp [prove, hprove']
              · simpa [Proof.path] using hpath'
              · simp [recomputeRoot, root, hroot']

/--
  **Correctness (Boolean `verify`):** any inclusion proof returned by `prove`
  for a valid leaf is accepted by `verify`.
-/
theorem verify_prove [DecidableEq Digest] (t : MerkleTree α) (p : Path) (v : α) (π : Proof Digest)
    (hlookup : lookup t p = some v)
    (hprove : prove hLeaf hNode t p = some π) :
    verify hLeaf hNode (root hLeaf hNode t) p v π = true := by
  obtain ⟨π', hprove', hpath', hroot'⟩ := prove_correct hLeaf hNode t p v hlookup
  rw [hprove'] at hprove
  injection hprove with hEq
  subst hEq
  simp [verify, hpath', hroot']

end MerkleOps

end MerkleCorrectness
