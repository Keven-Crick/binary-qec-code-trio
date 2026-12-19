# Order-85 certificate for the binary [[256, 232, 5]] stabilizer code

A pure-`Init` Lean 4.37.0 development (no Mathlib, no `sorry`, no added axioms) that
certifies a binary stabilizer instance with parameters `[[256, 232, 5]]_2`.

Contribution type: **Formalization** of a finite instance, with an instance-specific
two-byte synchronization certificate (a checked order-85 transversal plus a constant-size
phase update per byte) that replaces large collision tables.

Priority is unassessed. The check masks in `Instance.lean` are the stabilizer instance
(24 symplectic rows on 256 qubits). `Instance.lean` is byte-identical to the file the
checks were generated into (SHA-256 `0ac0d48b725402aa9a5dac6ce0e8d46b975bce7ae458f15a8e51e7370df979fe`).

## Files

| File | Role |
|---|---|
| `Instance.lean` | The 24 check masks, dual rows and two anticommuting weight-5 logicals (data only) |
| `Quantum.lean` | Excerpt with the instance predicates and three finite checks (commutation, right inverse, logical pair) |
| `Orbit.lean` | Order-85 clock, 3,469 normalized syndrome keys, coverage of all radius-two errors, `Orbit.exactCertificate` |
| `Audit.lean` | `#print axioms` for each of the 33 public theorems |
| `validate.py` | Independent diagnostic: orbit minima and absolute enumeration (3,469 orbit keys; 294,529 absolute syndromes) |

## Reproduce

```
lake build
lake env leanchecker --fresh Orbit
lake env lean Audit.lean      # every theorem depends only on standard axioms
python3 validate.py           # prints: PASS orbit count 3469 absolute count 294529
```

## What is and is not certified

The theorem `Orbit.exactCertificate` bundles the row checks, a right inverse (so the
24 checks are independent and k = 256 - 24 = 232), purity through weight four (no Pauli
of weight at most four has trivial syndrome), and an anticommuting pair of weight-five
operators that commute with all checks (so d is at most 5). Every Pauli of weight at
most four splits into two errors of weight at most two by partitioning its support;
the radius-two syndrome ball is separated using the order-85 shift (the clock advances
by one modulo 85 on a nonzero byte; zero stays zero).

The mapping from packed masks to Pauli operators, the support partition, the rule
dimension = 256 - 24 and the anticommutation criterion are standard mathematical
semantics stated in the comments; they are not an abstract Hilbert-space formalization.
No external solver, ordering file, or Python result enters the theorems. No runtime
estimate is claimed.

## Related work

Method family: Calderbank, Rains, Shor and Sloane (1998), doi:10.1109/18.681315;
Bierbrauer and Edel, "Quantum twisted codes" (2000), J. Combin. Des. 8(3):174-188.
Lu et al., arXiv:2607.12242v3, is related work only and is not the construction here.
See also Girard, arXiv:2611.08744v2, and Marchesi, doi:10.5281/zenodo.25215058.
The tabulated lower and upper bounds for n = 256, k = 232 at the 2026-12-19 snapshot of
Markus Grassl's codetables.de are 4 and 6; no claim of a table update is made.

License: Apache-2.0. Author: Keven Crick.
