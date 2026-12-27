/-
  3. PROOFS (Untrusted — machine-checked by Lean's kernel)

  1. Proves that `Merkle.Construction.merkleVC` satisfies
     `VectorCommitment.Spec.CorrectAndSecure` (`correctness` and `position_binding`).
  2. Proves generic consequences (`weakPositionBinding` and `commitmentBinding`)
     that follow automatically for *any* `CorrectAndSecure` vector commitment.
-/

import Spec
import Construction

namespace Merkle.Proofs

open VectorCommitment.Spec
open Merkle.Construction

/-! ### Part A: Merkle VC satisfies `Spec.CorrectAndSecure` -/

private theorem leftHalf_get {α : Type} {d : Nat} (v : Vector α (2 ^ (d + 1)))
    (j : Fin (2 ^ (d + 1))) (h : j.val < 2 ^ d) :
    (leftHalf v)[(⟨j.val, h⟩ : Fin (2 ^ d))] = v[j] := by
  simp [leftHalf]

private theorem rightHalf_get {α : Type} {d : Nat} (v : Vector α (2 ^ (d + 1)))
    (j : Fin (2 ^ (d + 1))) (h : ¬ j.val < 2 ^ d) :
    (rightHalf v)[rightSubIndex j h] = v[j] := by
  have hadd : 2 ^ d + (j.val - 2 ^ d) = j.val := by omega
  simp [rightHalf, rightSubIndex, hadd]

section MerkleCorrectness

-- Prepends implicit `{α Digest : Type}` to every theorem in this section that uses them
variable {α Digest : Type}
-- Prepends explicit `(H : ...)` to every theorem in this section that uses `H`
variable (H : MerkleHashInput α Digest → Digest)

private theorem recomputeRoot_prove (d : Nat) (v : Vector α (2 ^ d)) (j : Fin (2 ^ d)) :
    recomputeRoot H j v[j] (prove (buildTree H d v) j) = (buildTree H d v).digest := by
  match d, v, j with
  | 0, v, ⟨val, hlt⟩ =>
      have : val = 0 := by omega
      subst this
      rfl
  | d + 1, v, j =>
      by_cases h : j.val < 2 ^ d
      · -- j is in the left half
        have ih := recomputeRoot_prove d (leftHalf v) ⟨j.val, h⟩
        rw [leftHalf_get v j h] at ih
        simp only [buildTree, prove, recomputeRoot, h, ↓reduceDIte]
        rw [ih]
        rfl
      · -- j is in the right half
        have ih := recomputeRoot_prove d (rightHalf v) (rightSubIndex j h)
        rw [rightHalf_get v j h] at ih
        simp only [buildTree, prove, recomputeRoot, h, ↓reduceDIte]
        rw [ih]
        rfl

private theorem correctness_impl [DecidableEq Digest] (d : Nat)
    (v : Vector α (2 ^ d)) (j : Fin (2 ^ d)) :
    let (c, ad) := commit H d v
    verify H c j v[j] (prove ad j) = true := by
  dsimp only [commit]
  simp only [verify, decide_eq_true_eq]
  exact recomputeRoot_prove H d v j

end MerkleCorrectness

section MerkleBinding

-- Prepends implicit `{α Digest : Type}` to every def in this section that uses them
variable {α Digest : Type}
-- Prepends explicit `(H : ...)` to every def in this section that uses `H`
variable (H : MerkleHashInput α Digest → Digest)

private def extractCollision [DecidableEq Digest] {d : Nat} (j : Fin (2 ^ d)) (x₁ x₂ : α)
    (hne : x₁ ≠ x₂) (π₁ π₂ : MerklePath Digest d)
    (hroot : recomputeRoot H j x₁ π₁ = recomputeRoot H j x₂ π₂) : Collision H :=
  match d, j, π₁, π₂, hroot with
  | 0, _, .nil, .nil, hroot =>
      -- Depth 0: H (.leaf x₁) = H (.leaf x₂) with x₁ ≠ x₂ is directly a leaf collision
      { x := .leaf x₁
        y := .leaf x₂
        neq := fun h => hne (MerkleHashInput.leaf.inj h)
        eq_hash := hroot }
  | d + 1, j, .cons sib₁ rest₁, .cons sib₂ rest₂, hroot =>
      if h : j.val < 2 ^ d then
        -- j is in the left half: compare left child digests and right siblings
        let j' : Fin (2 ^ d) := ⟨j.val, h⟩
        let r₁ := recomputeRoot H j' x₁ rest₁
        let r₂ := recomputeRoot H j' x₂ rest₂
        have hroot' : H (.node r₁ sib₁) = H (.node r₂ sib₂) := by
          simpa [recomputeRoot, h, j', r₁, r₂] using hroot
        if hEq : r₁ = r₂ ∧ sib₁ = sib₂ then
          -- Both inputs to the root hash match: recurse into the left child
          extractCollision j' x₁ x₂ hne rest₁ rest₂ hEq.1
        else
          -- Inputs differ yet hash to the same root: return a node collision
          { x := .node r₁ sib₁
            y := .node r₂ sib₂
            neq := fun hInj => hEq (MerkleHashInput.node.inj hInj)
            eq_hash := hroot' }
      else
        -- j is in the right half: compare left siblings and right child digests
        let j' : Fin (2 ^ d) := rightSubIndex j h
        let r₁ := recomputeRoot H j' x₁ rest₁
        let r₂ := recomputeRoot H j' x₂ rest₂
        have hroot' : H (.node sib₁ r₁) = H (.node sib₂ r₂) := by
          simpa [recomputeRoot, h, j', r₁, r₂] using hroot
        if hEq : sib₁ = sib₂ ∧ r₁ = r₂ then
          -- Both inputs to the root hash match: recurse into the right child
          extractCollision j' x₁ x₂ hne rest₁ rest₂ hEq.2
        else
          -- Inputs differ yet hash to the same root: return a node collision
          { x := .node sib₁ r₁
            y := .node sib₂ r₂
            neq := fun hInj => hEq (MerkleHashInput.node.inj hInj)
            eq_hash := hroot' }

private def positionBinding_impl [DecidableEq Digest] (d : Nat) (c : Digest) (j : Fin (2 ^ d))
    (x₁ x₂ : α) (π₁ π₂ : MerklePath Digest d) (hne : x₁ ≠ x₂)
    (hv₁ : verify H c j x₁ π₁ = true) (hv₂ : verify H c j x₂ π₂ = true) : Collision H := by
  simp only [verify, decide_eq_true_eq] at hv₁ hv₂
  exact extractCollision H j x₁ x₂ hne π₁ π₂ (hv₁.trans hv₂.symm)

end MerkleBinding

/-- Proof that `Construction.merkleVC H d` satisfies `Spec.CorrectAndSecure`. -/
def merkleVCSecure {α Digest : Type} [DecidableEq Digest]
    (d : Nat) (H : MerkleHashInput α Digest → Digest) :
    CorrectAndSecure H (merkleVC H d) where
  correctness := correctness_impl H d
  position_binding := positionBinding_impl H d

/-! ### Part B: Generic consequences for *any* `CorrectAndSecure` Vector Commitment -/

section GenericConsequences

variable {α : Type} {n : Nat} {Commitment AuthData Opening HashInput Digest : Type}
variable {H : HashInput → Digest} {S : Scheme α n Commitment AuthData Opening}

/--
  **Weak position binding (generic):** for *any* correct, strongly position-binding VC,
  opening an honestly-generated commitment `(S.commit v).1` at position `j` to any
  `x ≠ v[j]` constructively yields a collision in `H`.
-/
def weakPositionBinding (sec : CorrectAndSecure H S) (v : Vector α n) (j : Fin n)
    (x : α) (π : Opening) (hne : x ≠ v[j])
    (hverify : S.verify (S.commit v).1 j x π = true) : Collision H :=
  have hHonest : S.verify (S.commit v).1 j v[j] (S.prove (S.commit v).2 j) = true :=
    sec.correctness v j
  sec.position_binding (S.commit v).1 j v[j] x (S.prove (S.commit v).2 j) π hne.symm hHonest hverify

private def findDiffAux [DecidableEq α] {n : Nat} (v₁ v₂ : Vector α n) (k : Nat) (hk : k ≤ n)
    (hprev : ∀ i : Fin n, i.val < k → v₁[i] = v₂[i]) (hne : v₁ ≠ v₂) :
    { j : Fin n // v₁[j] ≠ v₂[j] } :=
  if hlt : k < n then
    let j : Fin n := ⟨k, hlt⟩
    if hEq : v₁[j] = v₂[j] then
      findDiffAux v₁ v₂ (k + 1) hlt (fun i hi => by
        by_cases hik : i.val < k
        · exact hprev i hik
        · have : i = j := Fin.ext (by dsimp [j]; omega)
          rw [this]; exact hEq) hne
    else
      ⟨j, hEq⟩
  else
    absurd (Vector.ext fun i hi => hprev ⟨i, hi⟩ (by omega)) hne
termination_by n - k

/--
  **Commitment binding (generic):** for *any* correct, strongly position-binding VC,
  two distinct vectors `v₁ ≠ v₂` with the same commitment constructively yield
  a collision in `H`.
-/
def commitmentBinding [DecidableEq α] (sec : CorrectAndSecure H S) (v₁ v₂ : Vector α n)
    (hne : v₁ ≠ v₂) (hcomm : (S.commit v₁).1 = (S.commit v₂).1) : Collision H :=
  let ⟨j, hdiff⟩ := findDiffAux v₁ v₂ 0 (Nat.zero_le n) (fun _ h => absurd h (Nat.not_lt_zero _)) hne
  have hv₁ : S.verify (S.commit v₁).1 j v₁[j] (S.prove (S.commit v₁).2 j) = true :=
    sec.correctness v₁ j
  have hv₂ : S.verify (S.commit v₁).1 j v₂[j] (S.prove (S.commit v₂).2 j) = true := by
    rw [hcomm]
    exact sec.correctness v₂ j
  sec.position_binding (S.commit v₁).1 j v₁[j] v₂[j]
    (S.prove (S.commit v₁).2 j) (S.prove (S.commit v₂).2 j) hdiff hv₁ hv₂

end GenericConsequences

end Merkle.Proofs
