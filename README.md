# lean-by-crypto-example

Companion Lean 4 formalizations for the blog series **"Learning Lean by formalizing cryptography"** on [alinush.github.io](https://alinush.github.io/).

## Setup

Install Lean 4 (`elan`, `lean`, and `lake`) on macOS or Linux:

```bash
./install-deps.sh
```

## Verifying examples

Run interactively (displays all blogs and examples in a hierarchy):

```bash
./verify-example.sh
```

Or specify a blog and example directly (by number or directory name):

```bash
./verify-example.sh 1 1
./verify-example.sh 1-merkle-trees 1-merkle-tree
./verify-example.sh 1-merkle-trees/1-merkle-tree
./verify-example.sh --all
```

## Layout

Examples are organized as `<blog-num>-<blog-title>/<example-num>-<example-title>/`.
Each example splits into four clean files:

- `Spec.lean` — Abstract primitive interface, correctness and security definitions (zero construction details, zero tactics).
- `Construction.lean` — Concrete cryptosystem implementing the interface from `Spec.lean` (zero tactics).
- `Proofs.lean` — Proofs that `Construction.lean` satisfies `Spec.lean` (machine-checked by Lean; no human audit required).
- `Audit.lean` — Type-checks that `Proofs` satisfies `Spec` for `Construction`, locks allowed axioms with `#guard_msgs` + `#print axioms` (rejecting `sorryAx` or custom axioms), and runs executable sanity checks.

Current examples:

- `1-merkle-trees/`
  - `1-merkle-tree/` — Vector commitment spec (`Spec.lean`) instantiated with a domain-separated binary Merkle tree (`Construction.lean`), correctness + constructive position-binding proofs (`Proofs.lean`), and axiom lock (`Audit.lean`)
