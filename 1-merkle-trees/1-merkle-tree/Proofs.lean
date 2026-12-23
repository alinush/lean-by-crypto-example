/-
  3. PROOFS (Untrusted — machine-checked by Lean's kernel)

  Proves that `Construction.merkleScheme` satisfies every property in
  `Spec.CorrectAndSecure`. You do not need to audit this file to trust the
  claims; audit `Spec.lean`, `Construction.lean` and `Audit.lean` instead.
-/

import Spec
import Construction

namespace Merkle.Proofs

open Merkle.Spec
open Merkle.Construction

section Correctness

variable {α Digest : Type}
variable (H : HashInput α Digest → Digest)

private theorem prove_correct_raw (t : MerkleTree α) (p : Path) (v : α)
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

private theorem prove_correct_impl [DecidableEq Digest]
    (t : MerkleTree α) (p : Path) (v : α)
    (hlookup : lookup t p = some v) :
    ∃ π, prove H t p = some π ∧ verify H (root H t) p v π = true := by
  obtain ⟨π, hprove, hpath, hroot⟩ := prove_correct_raw H t p v hlookup
  exact ⟨π, hprove, by simp [verify, hpath, hroot]⟩

private theorem verify_prove_impl [DecidableEq Digest]
    (t : MerkleTree α) (p : Path) (v : α) (π : Proof Digest)
    (hlookup : lookup t p = some v)
    (hprove : prove H t p = some π) :
    verify H (root H t) p v π = true := by
  obtain ⟨π', hprove', hverify'⟩ := prove_correct_impl H t p v hlookup
  rw [hprove'] at hprove
  injection hprove with hEq
  subst hEq
  exact hverify'

end Correctness

section Binding

variable {α Digest : Type}
variable (H : HashInput α Digest → Digest)

private def extractPositionCollision [DecidableEq Digest]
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

private def positionBinding_impl [DecidableEq Digest]
    (r : Digest) (p : Path) (v₁ v₂ : α) (π₁ π₂ : Proof Digest)
    (hne : v₁ ≠ v₂)
    (hv₁ : verify H r p v₁ π₁ = true)
    (hv₂ : verify H r p v₂ π₂ = true) :
    Collision H := by
  simp only [verify, decide_eq_true_eq] at hv₁ hv₂
  exact extractPositionCollision H v₁ v₂ hne π₁ π₂ (hv₁.1.trans hv₂.1.symm) (hv₁.2.trans hv₂.2.symm)

private def extractTreeCollision [DecidableEq α] [DecidableEq Digest] :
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

private def openingBinding_impl [DecidableEq α] [DecidableEq Digest]
    (t : MerkleTree α) (p : Path) (v : α) (π : Proof Digest)
    (hverify : verify H (root H t) p v π = true) :
    PSum (lookup t p = some v) (Collision H) := by
  simp only [verify, decide_eq_true_eq] at hverify
  rcases hverify with ⟨hpath, hroot⟩
  subst hpath
  exact extractTreeCollision H t v π hroot

private def commitmentBinding_impl [DecidableEq α] [DecidableEq Digest] :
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
          commitmentBinding_impl r₁ r₂ hRight hDig.2
        else
          commitmentBinding_impl l₁ l₂ hLeft hDig.1
      else
        { x := .node (root H l₁) (root H r₁)
          y := .node (root H l₂) (root H r₂)
          neq := fun h => hDig (HashInput.node.inj h)
          eq_hash := hroot }

end Binding

/-- Proof that `Construction.merkleScheme` satisfies `Spec.CorrectAndSecure`. -/
def merkleSecure {α Digest : Type} [DecidableEq Digest]
    (H : HashInput α Digest → Digest) :
    CorrectAndSecure H (merkleScheme H) where
  prove_correct := prove_correct_impl H
  verify_prove := verify_prove_impl H
  position_binding := positionBinding_impl H
  opening_binding := fun {_} => openingBinding_impl H
  commitment_binding := fun {_} => commitmentBinding_impl H

end Merkle.Proofs
