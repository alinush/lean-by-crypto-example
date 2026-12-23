/-
  1. SPEC (Trusted audit surface: abstract interface, correctness & security)

  Defines what a hash-based static commitment / authenticated tree scheme is
  and what it means for *any* construction to be correct and collision-resistant
  (binding). Contains NO Merkle tree construction details and NO proof tactics.
-/

namespace Merkle.Spec

/--
  A concrete collision for a hash function `H : HashIn → Digest`:
  two distinct inputs `x ≠ y` such that `H x = H y`.

  Lives in `Type` (not `Prop`), so every binding property below is a
  constructive reduction that explicitly outputs the colliding pair `(x, y)`.
-/
structure Collision {HashIn Digest : Type} (H : HashIn → Digest) where
  x : HashIn
  y : HashIn
  neq : x ≠ y
  eq_hash : H x = H y

/--
  Abstract interface of a static position-authenticated commitment scheme
  (e.g., a Merkle tree viewed as a static vector/tree commitment):
  - `Data`: the committed dataset (e.g., a tree or vector of leaves of type `α`),
  - `Pos`: a position / index into `Data`,
  - `Digest`: the short commitment (root hash),
  - `Proof`: an inclusion proof authenticating a value at a position.
-/
structure Scheme (α Pos Digest Data Proof : Type) where
  /-- Ground-truth value stored at position `p` in dataset `d` (if `p` is valid in `d`). -/
  lookup : Data → Pos → Option α
  /-- Compute a short commitment (root digest) to `d`. -/
  commit : Data → Digest
  /-- Generate an inclusion proof for the value at position `p` in `d`. -/
  prove : Data → Pos → Option Proof
  /-- Verify an inclusion proof `π` claiming value `v` sits at position `p` under commitment `r`. -/
  verify : Digest → Pos → α → Proof → Bool

/--
  Full correctness and binding-security specification for a `Scheme` built from
  a hash function `H : HashIn → Digest`.

  Any construction in `Construction.lean` must be shown (in `Proofs.lean`) to
  inhabit every field of this contract.
-/
structure CorrectAndSecure {α Pos Digest Data Proof HashIn : Type}
    (H : HashIn → Digest)
    (S : Scheme α Pos Digest Data Proof) where
  /--
    Correctness (existence): whenever dataset `d` stores value `v` at position `p`,
    `prove` succeeds and produces a proof accepted by `verify` against `commit d`.
  -/
  prove_correct :
    ∀ (d : Data) (p : Pos) (v : α),
      S.lookup d p = some v →
      ∃ π, S.prove d p = some π ∧ S.verify (S.commit d) p v π = true

  /--
    Correctness (consistency): any proof returned by `prove` for a valid entry
    `(p, v)` in `d` is accepted by `verify` against `commit d`.
  -/
  verify_prove :
    ∀ (d : Data) (p : Pos) (v : α) (π : Proof),
      S.lookup d p = some v →
      S.prove d p = some π →
      S.verify (S.commit d) p v π = true

  /--
    Position binding: two valid proofs for distinct values `v₁ ≠ v₂` at the same
    position `p` under the same commitment `r` constructively yield a collision in `H`.
  -/
  position_binding :
    ∀ (r : Digest) (p : Pos) (v₁ v₂ : α) (π₁ π₂ : Proof),
      v₁ ≠ v₂ →
      S.verify r p v₁ π₁ = true →
      S.verify r p v₂ π₂ = true →
      Collision H

  /--
    Opening soundness (binding to a committed dataset): any valid proof for
    `(p, v)` against `commit d` implies either `d` genuinely stores `v` at `p`,
    or we constructively extract a collision in `H`.
  -/
  opening_binding :
    [DecidableEq α] →
    ∀ (d : Data) (p : Pos) (v : α) (π : Proof),
      S.verify (S.commit d) p v π = true →
      PSum (S.lookup d p = some v) (Collision H)

  /--
    Commitment binding (collision resistance of `commit`): two distinct datasets
    `d₁ ≠ d₂` with the same commitment `commit d₁ = commit d₂` constructively
    yield a collision in `H`.
  -/
  commitment_binding :
    [DecidableEq α] →
    ∀ (d₁ d₂ : Data),
      d₁ ≠ d₂ →
      S.commit d₁ = S.commit d₂ →
      Collision H

end Merkle.Spec
