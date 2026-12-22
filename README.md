# ocaml-merkle

[![CI](https://github.com/thevilledev/ocaml-merkle/actions/workflows/ci.yml/badge.svg)](https://github.com/thevilledev/ocaml-merkle/actions/workflows/ci.yml)

Use `merkle` to check whether a log contains an entry and whether a newer
tree extends an earlier one. Verify a proof without downloading the full
log. You can also build a log in memory and generate proofs for other clients.

## Install

From a checkout of this repository, run the following with OCaml 4.14 or later.

```sh
opam install .
```

Use `(libraries merkle)` in your Dune stanza.

## Generate and verify a proof

```ocaml
module M = Merkle.SHA256

let () =
  let log = M.Log.create () in
  let index = M.Log.append log "first entry" in
  ignore (M.Log.append log "second entry");
  let root = M.Log.root log in
  let size = M.Log.size log in
  let proof = M.Log.inclusion_proof log ~index ~size in
  let leaf = M.leaf_hash "first entry" in
  assert (M.verify_inclusion ~root ~size ~index ~leaf ~proof)
```

For an external log, authenticate its signed tree head before trusting the
root. Decode the root with `M.hash_of_hex` and each raw sibling hash with
`M.hash_of_raw`. To check that a log grew by appending entries, pass the
two sizes, roots and consistency proof to `M.verify_consistency`.

`Merkle.SHA256` uses the Certificate Transparency hash. For a different
digest, instantiate `Merkle.Make` with a Digestif module such as
`Digestif.SHA512`. The [formal verification notes](formal/README.md)
describe the Lean model, its assumptions and the TLA+ checks.

`Log` stores one hash per leaf and recomputes roots/proofs on demand
(O(n) time, O(log n) stack) — simple and predictable for logs up to
millions of entries: on the order of a second per root or proof at a
million leaves. Cached subtree hashing (compact ranges) is future work.

## Compatibility

Proofs are RFC 6962 proofs: sibling hashes, leaf-adjacent first, and a
consistency proof omits the old root when the old size is a power of
two. That is what CT logs, Trillian and Rekor serve, and what
`Log` produces.

[`compat/`](compat/README.md) checks this against
[transparency-dev/merkle](https://github.com/transparency-dev/merkle)
in CI. The Go implementation writes the roots of a 1500-leaf
log, several thousand proofs, and about 133 000 verification queries —
most of them deliberately wrong in size, index, length, order or
content — and this library must reproduce every root and proof byte
for byte. The tests compare verification results with Go and check the
empty-tree rule separately.

One difference is deliberate. Verifying consistency from the empty tree
(`old_size = 0`), the Go verifier ignores the old root; this library
requires it to be the empty tree's root, `H("")`.

The verifiers never raise: sizes or indices out of range and proofs of
the wrong length are simply `false`. `hash_of_hex` and `hash_of_raw`, on
the other hand, do raise `Invalid_argument` on anything but a
well-formed hash of the right length — `hash_of_hex` is stricter than
digestif's own parser, which pads short input and truncates long input.

Sizes and indices are OCaml `int`s, so trees beyond 2<sup>30</sup>
leaves need a 64-bit platform.

## References

- [RFC 6962](https://www.rfc-editor.org/rfc/rfc6962) — Certificate
  Transparency (tree definition, §2.1)
- [RFC 9162](https://www.rfc-editor.org/rfc/rfc9162) — CT v2
  (verification algorithms, §2.1.3.2 and §2.1.4.2)
- [transparency-dev/merkle](https://github.com/transparency-dev/merkle) —
  the Go reference this library is tested against

## License

MIT — see [LICENSE](LICENSE).
