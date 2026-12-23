/-
  Learning Lean by Formalizing Cryptography — Part 1:
  Domain-separated binary Merkle trees: correctness + constructive binding
  (collision extraction) proofs.
-/

namespace Merkle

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
  Lean guarantees `HashInput.leaf v ≠ HashInput.node l r` automatically.
-/
inductive HashInput (α Digest : Type) where
  | leaf (value : α)
  | node (left right : Digest)
deriving DecidableEq, Repr

/--
  A concrete hash collision for `H`: two distinct domain-separated inputs `x ≠ y`
  that hash to the same digest `H x = H y`.

  Note that `Collision H` lives in `Type` (not `Prop`), so our binding theorems
  are constructive algorithms that actually *output* the colliding pair `(x, y)`.
-/
structure Collision {α Digest : Type} (H : HashInput α Digest → Digest) where
  x : HashInput α Digest
  y : HashInput α Digest
  neq : x ≠ y
  eq_hash : H x = H y

/-- One step of a Merkle inclusion proof (top-down from root to leaf). -/
structure ProofStep (Digest : Type) where
  side : Side
  sibling : Digest
deriving DecidableEq, Repr

/-- A Merkle inclusion proof is a top-down list of `ProofStep`s. -/
abbrev Proof (Digest : Type) := List (ProofStep Digest)

/-- Extract the root-to-leaf `Path` encoded by an inclusion proof. -/
def Proof.path {Digest : Type} (π : Proof Digest) : Path :=
  π.map ProofStep.side

section MerkleScheme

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

/-! ### Correctness -/

/-- Every honestly generated proof records the exact path that was queried. -/
theorem prove_path (t : MerkleTree α) (p : Path) (π : Proof Digest)
    (hπ : prove H t p = some π) :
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

/-- Whenever `lookup t p = some v`, `prove` produces a valid inclusion proof for `(p, v)`. -/
theorem prove_correct (t : MerkleTree α) (p : Path) (v : α)
    (hlookup : lookup t p = some v) :
    ∃ π, prove H t p = some π ∧
         π.path = p ∧
         recomputeRoot H v π = root H t := by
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
              refine ⟨⟨.left, root H r⟩ :: π', ?_, ?_, ?_⟩
              · simp [prove, hprove']
              · simpa [Proof.path] using hpath'
              · simp [recomputeRoot, root, hroot']
          | right =>
              simp [lookup] at hlookup
              obtain ⟨π', hprove', hpath', hroot'⟩ := ihr rest hlookup
              refine ⟨⟨.right, root H l⟩ :: π', ?_, ?_, ?_⟩
              · simp [prove, hprove']
              · simpa [Proof.path] using hpath'
              · simp [recomputeRoot, root, hroot']

/-- Any proof produced by `prove` for a valid leaf passes `verify`. -/
theorem verify_prove [DecidableEq Digest] (t : MerkleTree α) (p : Path) (v : α) (π : Proof Digest)
    (hlookup : lookup t p = some v)
    (hprove : prove H t p = some π) :
    verify H (root H t) p v π = true := by
  obtain ⟨π', hprove', hpath', hroot'⟩ := prove_correct H t p v hlookup
  rw [hprove'] at hprove
  injection hprove with hEq
  subst hEq
  simp [verify, hpath', hroot']

/-! ### Security (Constructive Binding / Collision Extraction) -/

/--
  **Position binding (two-proof collision extractor):**
  Given two distinct leaves `v₁ ≠ v₂` and two inclusion proofs `π₁, π₂` for the
  *same path* (`π₁.path = π₂.path`) that recompute the *same root*
  (`recomputeRoot H v₁ π₁ = recomputeRoot H v₂ π₂`), explicitly extract a
  collision for `H`.
-/
def extractPositionCollision [DecidableEq Digest]
    (v₁ v₂ : α) (hne : v₁ ≠ v₂) :
    (π₁ π₂ : Proof Digest) →
    π₁.path = π₂.path →
    recomputeRoot H v₁ π₁ = recomputeRoot H v₂ π₂ →
    Collision H
  | [], [], _, hroot =>
      { x := .leaf v₁
        y := .leaf v₂
        neq := fun h => hne (HashInput.leaf.inj h)
        eq_hash := hroot }
  | ⟨.left, sib₁⟩ :: rest₁, ⟨.left, sib₂⟩ :: rest₂, hpath, hroot =>
      if hEq : recomputeRoot H v₁ rest₁ = recomputeRoot H v₂ rest₂ ∧ sib₁ = sib₂ then
        extractPositionCollision v₁ v₂ hne rest₁ rest₂
          (List.cons.inj hpath).2 hEq.1
      else
        { x := .node (recomputeRoot H v₁ rest₁) sib₁
          y := .node (recomputeRoot H v₂ rest₂) sib₂
          neq := fun h => hEq (HashInput.node.inj h)
          eq_hash := hroot }
  | ⟨.right, sib₁⟩ :: rest₁, ⟨.right, sib₂⟩ :: rest₂, hpath, hroot =>
      if hEq : sib₁ = sib₂ ∧ recomputeRoot H v₁ rest₁ = recomputeRoot H v₂ rest₂ then
        extractPositionCollision v₁ v₂ hne rest₁ rest₂
          (List.cons.inj hpath).2 hEq.2
      else
        { x := .node sib₁ (recomputeRoot H v₁ rest₁)
          y := .node sib₂ (recomputeRoot H v₂ rest₂)
          neq := fun h => hEq (HashInput.node.inj h)
          eq_hash := hroot }
  | [], _ :: _, hpath, _ => nomatch hpath
  | _ :: _, [], hpath, _ => nomatch hpath
  | ⟨.left, _⟩ :: _, ⟨.right, _⟩ :: _, hpath, _ => nomatch (List.cons.inj hpath).1
  | ⟨.right, _⟩ :: _, ⟨.left, _⟩ :: _, hpath, _ => nomatch (List.cons.inj hpath).1

/--
  **Position binding via Boolean `verify`:**
  If `verify` accepts two proofs `π₁, π₂` for distinct leaves `v₁ ≠ v₂` at the
  same position `p` under the same root `r`, we constructively extract a collision for `H`.
-/
def positionBinding [DecidableEq Digest]
    (r : Digest) (p : Path) (v₁ v₂ : α) (π₁ π₂ : Proof Digest)
    (hne : v₁ ≠ v₂)
    (hv₁ : verify H r p v₁ π₁ = true)
    (hv₂ : verify H r p v₂ π₂ = true) :
    Collision H := by
  simp only [verify, decide_eq_true_eq] at hv₁ hv₂
  exact extractPositionCollision H v₁ v₂ hne π₁ π₂ (hv₁.1.trans hv₂.1.symm) (hv₁.2.trans hv₂.2.symm)

/--
  **Tree binding (proof-against-tree collision extractor):**
  Given an honestly committed tree `t`, a leaf `v`, and a proof `π` that
  recomputes `root H t`, either `v` really is the leaf at `π.path` in `t`,
  or we constructively extract a collision for `H`.

  Notice that this theorem makes *no* assumption that `π` has the same depth as `t`:
  if `π` ends at a leaf while `t` is an internal node (or vice versa), domain
  separation (`HashInput.leaf ≠ HashInput.node`) yields a collision immediately!
-/
def extractTreeCollision [DecidableEq α] [DecidableEq Digest] :
    (t : MerkleTree α) → (v : α) → (π : Proof Digest) →
    recomputeRoot H v π = root H t →
    PSum (lookup t π.path = some v) (Collision H)
  | .leaf w, v, [], hroot =>
      if hEq : v = w then
        PSum.inl (by simp [lookup, Proof.path, hEq])
      else
        PSum.inr
          { x := .leaf v
            y := .leaf w
            neq := fun h => hEq (HashInput.leaf.inj h)
            eq_hash := hroot }
  | .leaf w, v, ⟨.left, sib⟩ :: rest, hroot =>
      PSum.inr
        { x := .node (recomputeRoot H v rest) sib
          y := .leaf w
          neq := fun h => nomatch h
          eq_hash := hroot }
  | .leaf w, v, ⟨.right, sib⟩ :: rest, hroot =>
      PSum.inr
        { x := .node sib (recomputeRoot H v rest)
          y := .leaf w
          neq := fun h => nomatch h
          eq_hash := hroot }
  | .node l r, v, [], hroot =>
      PSum.inr
        { x := .leaf v
          y := .node (root H l) (root H r)
          neq := fun h => nomatch h
          eq_hash := hroot }
  | .node l r, v, ⟨.left, sib⟩ :: rest, hroot =>
      if hEq : recomputeRoot H v rest = root H l ∧ sib = root H r then
        match extractTreeCollision l v rest hEq.1 with
        | PSum.inl hlookup => PSum.inl (by simpa [lookup, Proof.path] using hlookup)
        | PSum.inr col => PSum.inr col
      else
        PSum.inr
          { x := .node (recomputeRoot H v rest) sib
            y := .node (root H l) (root H r)
            neq := fun h => hEq (HashInput.node.inj h)
            eq_hash := hroot }
  | .node l r, v, ⟨.right, sib⟩ :: rest, hroot =>
      if hEq : sib = root H l ∧ recomputeRoot H v rest = root H r then
        match extractTreeCollision r v rest hEq.2 with
        | PSum.inl hlookup => PSum.inl (by simpa [lookup, Proof.path] using hlookup)
        | PSum.inr col => PSum.inr col
      else
        PSum.inr
          { x := .node sib (recomputeRoot H v rest)
            y := .node (root H l) (root H r)
            neq := fun h => hEq (HashInput.node.inj h)
            eq_hash := hroot }

/--
  **Whole-tree binding (commitment binding):**
  Given two distinct Merkle trees `t₁ ≠ t₂` with the same root digest
  `root H t₁ = root H t₂`, explicitly extract a collision for `H`.
-/
def extractTreeEqualityCollision [DecidableEq α] [DecidableEq Digest] :
    (t₁ t₂ : MerkleTree α) →
    t₁ ≠ t₂ →
    root H t₁ = root H t₂ →
    Collision H
  | .leaf v₁, .leaf v₂, hne, hroot =>
      { x := .leaf v₁
        y := .leaf v₂
        neq := fun h => hne (congrArg MerkleTree.leaf (HashInput.leaf.inj h))
        eq_hash := hroot }
  | .leaf v₁, .node l₂ r₂, _, hroot =>
      { x := .leaf v₁
        y := .node (root H l₂) (root H r₂)
        neq := fun h => nomatch h
        eq_hash := hroot }
  | .node l₁ r₁, .leaf v₂, _, hroot =>
      { x := .node (root H l₁) (root H r₁)
        y := .leaf v₂
        neq := fun h => nomatch h
        eq_hash := hroot }
  | .node l₁ r₁, .node l₂ r₂, hne, hroot =>
      if hDig : root H l₁ = root H l₂ ∧ root H r₁ = root H r₂ then
        if hLeft : l₁ = l₂ then
          have hRight : r₁ ≠ r₂ := fun hr => hne (by rw [hLeft, hr])
          extractTreeEqualityCollision r₁ r₂ hRight hDig.2
        else
          extractTreeEqualityCollision l₁ l₂ hLeft hDig.1
      else
        { x := .node (root H l₁) (root H r₁)
          y := .node (root H l₂) (root H r₂)
          neq := fun h => hDig (HashInput.node.inj h)
          eq_hash := hroot }

end MerkleScheme

/-! ### Executable sanity check: running our collision extractor on a toy hash -/

/-- A deliberately weak toy hash (mod 16) so we can watch the extractor find a real collision. -/
private def toyHash : HashInput Nat Nat → Nat
  | .leaf v => v % 16
  | .node l r => (3 * l + 7 * r + 1) % 16

private def treeA : MerkleTree Nat :=
  .node (.leaf 1) (.leaf 2)

private def treeB : MerkleTree Nat :=
  .node (.leaf 17) (.leaf 2)

private def demoCollision : Collision toyHash :=
  extractTreeEqualityCollision toyHash treeA treeB (by decide) (by decide)

#guard demoCollision.x = .leaf 1
#guard demoCollision.y = .leaf 17

end Merkle
