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
./verify-example.sh 1-merkle-trees 2-binding
./verify-example.sh 1-merkle-trees/2-binding
./verify-example.sh --all
```

## Layout

Examples are organized as `<blog-num>-<blog-title>/<example-num>-<example-title>/`:

- `1-merkle-trees/`
  - `1-correctness/` — Binary Merkle trees, inclusion proofs, and proof of correctness
  - `2-binding/` — Domain-separated Merkle trees, correctness, and constructive collision-extractor binding proofs
