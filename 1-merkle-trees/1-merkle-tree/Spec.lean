/-
  1. SPEC (Trusted audit surface: Vector Commitment interface, correctness & security)

  Defines a deterministic **vector commitment (VC)** scheme for length-`n`
  vectors (matching https://alinush.github.io/vc) and what it means for *any*
  hash-based VC construction to be correct and position-binding.

  Contains NO Merkle tree details and NO proof tactics.
-/

namespace VectorCommitment.Spec

/--
  A concrete collision for a hash function `H : HashInput → Digest`:
  two distinct inputs `x ≠ y` such that `H x = H y`.

  Lives in `Type` (not `Prop`), so `position_binding` below is a constructive
  reduction that explicitly outputs the colliding pair `(x, y)`.
-/
structure Collision {HashInput Digest : Type} (H : HashInput → Digest) where
  x : HashInput
  y : HashInput
  neq : x ≠ y
  eq_hash : H x = H y

/--
  Abstract interface of a static **vector commitment (VC)** scheme over
  length-`n` vectors of elements of type `α`:
  - `Commitment`: the short commitment `c` to a vector `v`,
  - `AuthData`: auxiliary data `ad` output by `commit` to speed up `prove`
    (e.g., for a Merkle VC, the cached Merkle tree itself),
  - `Proof`: an individual opening proof `π` for a single position `j : Fin n`.
-/
structure Scheme (α : Type) (n : Nat) (Commitment AuthData Proof : Type) where
  /-- Commit to a vector `v`, returning its commitment `c` and authentication data `ad`. -/
  commit : Vector α n → Commitment × AuthData
  /-- Produce an opening proof `π` for the `j`-th element using `ad`. -/
  prove  : AuthData → Fin n → Proof
  /-- Verify that `π` proves element `x` sits at position `j` of the vector committed in `c`. -/
  verify : Commitment → Fin n → α → Proof → Bool

/--
  Correctness and binding-security contract for a vector commitment `S` whose
  security reduces to collision resistance of a hash function `H : HashInput → Digest`.
-/
structure CorrectAndSecure {α : Type} {n : Nat}
    {Commitment AuthData Proof HashInput Digest : Type}
    (H : HashInput → Digest)
    (S : Scheme α n Commitment AuthData Proof) where
  /--
    **Correctness:** committing to any vector `v` and generating a proof for any
    position `j` produces a proof accepted by `verify` for `v[j]`.
  -/
  correctness :
    ∀ (v : Vector α n) (j : Fin n),
      let (c, ad) := S.commit v
      S.verify c j v[j] (S.prove ad j) = true

  /--
    **Strong position binding (Merkle proof consistency):**
    for *any* commitment `c` (not necessarily produced by `commit`), two valid
    proofs `π₁, π₂` opening `c` at the same position `j` to distinct values
    `x₁ ≠ x₂` constructively yield a collision in `H`.
  -/
  position_binding :
    ∀ (c : Commitment) (j : Fin n) (x₁ x₂ : α) (π₁ π₂ : Proof),
      x₁ ≠ x₂ →
      S.verify c j x₁ π₁ = true →
      S.verify c j x₂ π₂ = true →
      Collision H

end VectorCommitment.Spec
