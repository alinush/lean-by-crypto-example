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
Each example separates the trusted specification from the proofs:

- `Spec.lean` — The audit surface: scheme types, algorithms and a `structure` contract stating every correctness and security claim (zero tactics).
- `Proofs.lean` — Helper lemmas and proofs inhabiting the contract (machine-checked by Lean; no human audit required).
- `Audit.lean` — Type-checks the contract implementation, locks the allowed axioms with `#guard_msgs` + `#print axioms` (rejecting `sorryAx` or custom axioms), and runs executable sanity checks.

Current examples:

- `1-merkle-trees/`
  - `1-merkle-tree/` — Domain-separated binary Merkle trees: correctness and constructive collision-extractor binding proofs
