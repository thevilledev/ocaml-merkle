# 0.1.0 (2026-12-23)

Initial release of Merkle trees for Certificate Transparency and other
append-only logs.

- Build an in-memory log, compute roots for any prefix and generate
  inclusion and consistency proofs using RFC 6962 tree hashing.
- Verify proofs without storing the log using the RFC 9162 algorithms.
  Invalid proofs return `false`. Consistency proofs from an empty tree
  require `empty_root` as the old root, even when both trees are empty.
- Use `Merkle.SHA256` or supply another Digestif hash to `Merkle.Make`.
- Convert hashes to and from raw bytes and hexadecimal strings.
  `hash_of_hex` accepts exactly `2 * hash_size` digits in either case.
  `hash_to_hex` writes lowercase.

The test suite includes Certificate Transparency reference vectors and
comparisons with the Go implementation in `transparency-dev/merkle`.
It checks the empty-tree rule independently. The repository also includes
Lean proofs, TLA+ models and a conformance check against the OCaml library.

Requires OCaml 4.14 or later, Dune 3.14 or later and digestif 1.0.0 or later.
