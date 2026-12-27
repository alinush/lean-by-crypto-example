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
  - `Opening`: an individual VC opening `π` for a single position `j : Fin n`.
-/
structure Scheme (α : Type) (n : Nat) (Commitment AuthData Opening : Type) where
  /-- Commit to a vector `v`, returning its commitment `c` and authentication data `ad`. -/
  commit : Vector α n → Commitment × AuthData
  /-- Produce a VC opening `π` for the `j`-th element using `ad`. -/
  prove  : AuthData → Fin n → Opening
  /-- Verify that `π` opens position `j` of the vector committed in `c` to `x`. -/
  verify : Commitment → Fin n → α → Opening → Bool

/--
  Correctness and binding-security contract for a vector commitment `S` whose
  security reduces to collision resistance of a hash function `H : HashInput → Digest`.
-/
structure CorrectAndSecure {α : Type} {n : Nat}
    {Commitment AuthData Opening HashInput Digest : Type}
    (H : HashInput → Digest)
    (S : Scheme α n Commitment AuthData Opening) where
  /--
    **Correctness:** committing to any vector `v` and generating an opening for any
    position `j` produces an opening accepted by `verify` for `v[j]`.
  -/
  correctness :
    ∀ (v : Vector α n) (j : Fin n),
      let (c, ad) := S.commit v
      S.verify c j v[j] (S.prove ad j) = true

  /--
    **Strong position binding (Merkle proof consistency):**
    for *any* commitment `c` (not necessarily produced by `commit`), two valid
    openings `π₁, π₂` opening `c` at the same position `j` to distinct values
    `x₁ ≠ x₂` constructively yield a collision in `H`.
  -/
  position_binding :
    ∀ (c : Commitment) (j : Fin n) (x₁ x₂ : α) (π₁ π₂ : Opening),
      x₁ ≠ x₂ →
      S.verify c j x₁ π₁ = true →
      S.verify c j x₂ π₂ = true →
      Collision H

/--
  **Weak position binding:** opening an *honestly-generated* commitment `c`
  (from `S.commit v`) at position `j` to any value `x ≠ v[j]` constructively
  yields a collision in `H`.
-/
structure WeakPositionBinding {α : Type} {n : Nat}
    {Commitment AuthData Opening HashInput Digest : Type}
    (H : HashInput → Digest)
    (S : Scheme α n Commitment AuthData Opening) where
  weak_position_binding :
    ∀ (v : Vector α n) (j : Fin n) (x : α) (π : Opening),
      x ≠ v[j] →
      let (c, _) := S.commit v
      S.verify c j x π = true →
      Collision H

/--
  **Commitment binding:** finding two distinct vectors `v₁ ≠ v₂` that produce
  the same commitment constructively yields a collision in `H`.
-/
structure CommitmentBinding {α : Type} {n : Nat}
    {Commitment AuthData Opening HashInput Digest : Type}
    (H : HashInput → Digest)
    (S : Scheme α n Commitment AuthData Opening) where
  commitment_binding :
    ∀ (v₁ v₂ : Vector α n),
      v₁ ≠ v₂ →
      let (c₁, _) := S.commit v₁
      let (c₂, _) := S.commit v₂
      c₁ = c₂ →
      Collision H

end VectorCommitment.Spec
