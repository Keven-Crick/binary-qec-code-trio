# Binary QEC Code Trio

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25449811.svg)](https://doi.org/10.5281/zenodo.25449811)

Exact distance certificates and independent verifiers for three pure binary stabilizer
codes, with a short LaTeX preprint (`latex/main.pdf`).

**Priority is unassessed.** Comparisons use a dated 2026-12-19 snapshot of open-access
arXiv and Zenodo records and of Markus Grassl's codetables.de. Paywalled journals and
Yves Edel's tables were not exhaustively checked. No claim of an official table update
is made, and nothing has been submitted anywhere.

| Code | Pure | codetables.de bounds (2026-12-19) | Contribution type | How it is certified | Folder |
|---|---|---|---|---|---|
| `[[255, 233, 5]]_2` | yes | lower bound 4 | Original Discovery candidate | 22 checks over GF(2); exact radius-2 syndrome ball (292,231 distinct); every one of the 14,011,014,780 Paulis of weight 1-4 tested (none in the normalizer); weight-5 logical witness; planted-false and tamper controls | `codes/q255_233_5/` |
| `[[256, 232, 5]]_2` | yes | 4..6 | Formalization (existing instance, instance-specific certificate) | Pure-`Init` Lean 4.37.0, `Orbit.exactCertificate`, 33 public theorems on standard axioms | `codes/q256_232_5/` |
| `[[127, 101, 6]]_2` | yes | 5..8 | Rediscovery + Extension (mechanism of Lu et al., Thm 3.15) | Exact: 72,391 radius-2 syndromes distinct; 212,625 anchored weight-3 checks; full 4^13 dual enumeration with MacWilliams A_6 = 60,039; non-LC-CSS test; tamper controls | `codes/q127_101_6/` |

Compounding Leverage: the same GF(2) symplectic verifier pattern (syndrome ball plus
exhaustive low-weight check plus witness) is reused across codes, and the Lean
certificate replaces large collision tables with a checked order-85 transversal.

## v1.0.3 Independent MacWilliams & Stabilizer-Weight Addendum (`[[255, 233, 5]]_2`)

An independent clean-room C++20 re-verification (byte-identical on `x86_64` and `aarch64`, `-O3 == ASan+UBSan`) confirms exact `d = 5` by a third route — the exact `__int128` quantum MacWilliams transform of the full `2^22` stabilizer weight enumerator, giving `B_0..B_6 = [1, 0, 0, 0, 0, 511071, 62819250]` — and enumerates all `4,194,303` non-identity stabilizers via three agreeing routes (Gray code, `11+11` half-span, and `16,453` orbits under a verified order-255 block-cyclic Pauli-cycling automorphism; `spectrum_sha256 = 752bd20a…`):

- Every nontrivial stabilizer has even weight in `{164, 166, …, 216}` (`255` elements of weight `164` spanning rank `20`, `0` of weight `165`, and `1,020` of weight `166` completing rank `22`).
- By the vector-matroid greedy theorem, across **all** bases of `S` the globally optimal basis has `min_total_basis_weight = 3,612` (`20 x 164 + 2 x 166`) and `min_max_basis_weight = 166`. Thus `[[255, 233, 5]]_2` is explicitly a high-rate **dense** stabilizer code, not a sparse qLDPC code.

## Verify

```
python3 codes/q255_233_5/verify_255_233_5.py     # needs g++ or c++ (C++20); about 10 s
python3 codes/q127_101_6/verify_127_101_6.py     # Python standard library only; about 1 s
cd codes/q256_232_5 && lake build && lake env leanchecker --fresh Orbit && python3 validate.py
sha256sum --strict -c SHA256SUMS
```

## Honest verification boundaries

* `[[255, 233, 5]]_2`: the check is a finite computation over GF(2). Distance 5 means
  no nonzero normalizer element outside the stabilizer of weight at most 4 (exhaustive)
  and a weight-5 logical (witness re-checked in Python). The C++ and Python checkers
  were written independently of the search program that found the code.
* `[[256, 232, 5]]_2`: the Lean theorems certify the stated finite predicates. The
  translation from packed masks to Pauli operators is standard semantics documented in
  comments, not a formalized quantum-mechanical model.
* `[[127, 101, 6]]_2`: the distance proof uses a permutation symmetry (order-63 shift and
  scalar multiplication) that the verifier checks directly on the check matrix.
  The full dual enumeration and MacWilliams transform give an independent confirmation.
* Verification results were obtained on x86_64 and aarch64; none of this is a claim
  about the performance of any decoder.

## Credits and related work

* Calderbank, Rains, Shor and Sloane (1998), doi:10.1109/18.681315 (codes over GF(4)).
* Bierbrauer and Edel (2000), "Quantum twisted codes", J. Combin. Des. 8(3):174-188.
* Lu, Yang, Liu, Fu and Guo, arXiv:2607.12242v3: Theorem 3.15 is the mechanism credited
  for the one-coordinate Hermitian-hull extension used for `[[127, 101, 6]]_2`. It is
  related work only, not the construction, for `[[256, 232, 5]]_2`.
* Girard, arXiv:2611.08744v2, and Marchesi, doi:10.5281/zenodo.25215058: related work on
  improving code tables.
* de Moura and Ullrich (2021), The Lean 4 theorem prover, doi:10.1007/978-3-030-79876-5_37.
* Markus Grassl's codetables.de, consulted for the bounds above (2026-12-19 snapshot).

## Citation and license

Keven Crick, Independent Researcher, ORCID 0009-0005-1705-5205.
Cite via `CITATION.cff` (doi 10.5281/zenodo.25449811). Apache-2.0, see `LICENSE`.
