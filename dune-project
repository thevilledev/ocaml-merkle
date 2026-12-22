(lang dune 3.14)
(name merkle)

(generate_opam_files true)

(source (github thevilledev/ocaml-merkle))
(license MIT)
(authors "Ville Vesilehto <ville@vesilehto.fi>")
(maintainers "Ville Vesilehto <ville@vesilehto.fi>")

(package
 (name merkle)
 (synopsis "Merkle inclusion and consistency proofs for transparency logs")
 (description
  "Build an append-only log and verify RFC 6962 inclusion and consistency proofs with the RFC 9162 algorithms. Use the built-in SHA-256 implementation or supply a Digestif hash.")
 (depends
  (ocaml (>= 4.14))
  (digestif (>= 1.0.0))
  (alcotest (and :with-test (>= 1.5.0)))
  (qcheck-core (and :with-test (>= 0.25)))
  (qcheck-alcotest (and :with-test (>= 0.25))))
 (tags (merkle "certificate transparency" rfc6962 rfc9162 "transparency log" "org:thevilledev")))
