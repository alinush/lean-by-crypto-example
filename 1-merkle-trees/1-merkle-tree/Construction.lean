/-
  2. CONSTRUCTION (Merkle-tree Vector Commitment)

  Implements `VectorCommitment.Spec.Scheme` for vectors of power-of-two length
  `n = 2 ^ d` using a domain-separated perfect binary Merkle tree of depth `d`.
  `AuthData` is the cached tree itself so `prove` runs in `O(d)` without
  re-hashing subtrees, and a `MerklePath` stores only the `d` sibling digests.

  Contains ONLY executable data types and algorithms — no proofs or tactics.
-/

import Spec

namespace Merkle.Construction

open VectorCommitment.Spec

/--
  Domain-separated input to the hash function `H`:
  - `.leaf v` hashes a leaf value `v` (in practice: `H(0x00 || v)`),
  - `.node l r` hashes two child digests `l, r` (in practice: `H(0x01 || l || r)`).
-/
inductive MerkleHashInput (α Digest : Type) where
  | leaf (value : α)
  | node (left right : Digest)
deriving DecidableEq, Repr

/--
  A perfect binary Merkle tree of depth `d` (covering `2 ^ d` leaves), caching
  the digest at every node so `prove` reads sibling digests in `O(d)` time.
-/
inductive PerfectMerkleTree (α Digest : Type) : Nat → Type where
  | leaf (value : α) (digest : Digest)
      : PerfectMerkleTree α Digest 0
  | node {d : Nat} (digest : Digest) (left right : PerfectMerkleTree α Digest d)
      : PerfectMerkleTree α Digest (d + 1)
deriving Repr

/-- Cached root digest of a `PerfectMerkleTree`. -/
def PerfectMerkleTree.digest {α Digest : Type} {d : Nat}
    (t : PerfectMerkleTree α Digest d) : Digest :=
  match t with
  | .leaf _ dig => dig
  | .node dig _ _ => dig

/--
  A Merkle path for a perfect binary tree of depth `d`:
  exactly `d` sibling digests listed top-down from root to leaf.
  No left/right direction bits are needed because the verifier already knows `j : Fin (2 ^ d)`.
-/
inductive MerklePath (Digest : Type) : Nat → Type where
  | nil : MerklePath Digest 0
  | cons {d : Nat} (sibling : Digest) (rest : MerklePath Digest d) : MerklePath Digest (d + 1)
deriving DecidableEq, Repr

/-- Left half of a length-`2^(d+1)` vector. -/
def leftHalf {α : Type} {d : Nat} (v : Vector α (2 ^ (d + 1))) : Vector α (2 ^ d) :=
  Vector.ofFn fun i : Fin (2 ^ d) =>
    v[i.val]'(by have := Nat.pow_succ 2 d; omega)

/-- Right half of a length-`2^(d+1)` vector. -/
def rightHalf {α : Type} {d : Nat} (v : Vector α (2 ^ (d + 1))) : Vector α (2 ^ d) :=
  Vector.ofFn fun i : Fin (2 ^ d) =>
    v[2 ^ d + i.val]'(by have := Nat.pow_succ 2 d; omega)

/-- Re-index a position in the right half `[2^d, 2^(d+1))` into `Fin (2^d)`. -/
def rightSubIndex {d : Nat} (j : Fin (2 ^ (d + 1))) (h : ¬ j.val < 2 ^ d) : Fin (2 ^ d) :=
  ⟨j.val - 2 ^ d, by have := Nat.pow_succ 2 d; omega⟩

section Algorithms

-- Prepends implicit `{α Digest : Type}` to every def in this section that uses them
variable {α Digest : Type}
-- Prepends explicit `(H : ...)` to every def in this section that uses `H`
variable (H : MerkleHashInput α Digest → Digest)

/-- Build a cached perfect binary Merkle tree of depth `d` from a vector of `2 ^ d` elements. -/
def buildTree (d : Nat) (v : Vector α (2 ^ d)) : PerfectMerkleTree α Digest d :=
  match d, v with
  | 0, v =>
      let x := v[0]'(by decide)
      .leaf x (H (.leaf x))
  | d + 1, v =>
      let l := buildTree d (leftHalf v)
      let r := buildTree d (rightHalf v)
      .node (H (.node l.digest r.digest)) l r

/-- `VC.Commit`: build the cached Merkle tree and return `(rootDigest, tree)`. -/
def commit (d : Nat) (v : Vector α (2 ^ d)) : Digest × PerfectMerkleTree α Digest d :=
  let t := buildTree H d v -- buildTree expects H first (prepended by variable)
  (t.digest, t)

/-- `VC.Prove`: extract the `d` sibling digests along the path to index `j`. -/
def prove {d : Nat} (t : PerfectMerkleTree α Digest d) (j : Fin (2 ^ d)) : MerklePath Digest d :=
  match d, t, j with
  | 0, .leaf _ _, _ => .nil
  | d + 1, .node _ l r, j =>
      if h : j.val < 2 ^ d then
        -- j is in the left half: record right digest and recurse left at j
        .cons r.digest (prove l ⟨j.val, h⟩)
      else
        -- j is in the right half: record left digest and recurse right at j - 2^d
        .cons l.digest (prove r (rightSubIndex j h))

/-- Recompute the candidate root digest from position `j`, leaf `x`, and Merkle path `π`. -/
def recomputeRoot {d : Nat} (j : Fin (2 ^ d)) (x : α) (π : MerklePath Digest d) : Digest :=
  match d, j, π with
  | 0, _, .nil => H (.leaf x)
  | d + 1, j, .cons sib rest =>
      if h : j.val < 2 ^ d then
        -- j is in the left half: recompute left child at j, pair with right sibling sib
        H (.node (recomputeRoot ⟨j.val, h⟩ x rest) sib)
      else
        -- j is in the right half: pair left sibling sib with recomputed right child at j - 2^d
        H (.node sib (recomputeRoot (rightSubIndex j h) x rest))

/-- `VC.Verify`: recompute the root from `(j, x, π)` and compare against commitment `c`. -/
def verify [DecidableEq Digest] {d : Nat}
    (c : Digest) (j : Fin (2 ^ d)) (x : α) (π : MerklePath Digest d) : Bool :=
  decide (recomputeRoot H j x π = c)

/-- Package the Merkle tree algorithms as a `VectorCommitment.Spec.Scheme`. -/
def merkleVC (d : Nat) [DecidableEq Digest] :
    Scheme α (2 ^ d) Digest (PerfectMerkleTree α Digest d) (MerklePath Digest d) where
  commit := commit H d
  prove := prove
  verify := verify H

end Algorithms

end Merkle.Construction
