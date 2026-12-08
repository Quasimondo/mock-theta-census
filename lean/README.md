# Lean formalisation (work in progress)

Lean 4 + Mathlib formalisation of the formal (algebraic) results of the project, which
include the algebraic part of the *exact layer*
(`docs/referee-questions-v1.md` §7, `docs/open-questions.md` "Formal verification"):
identities between formal power series, starting with Theorem 32 (addendum v42).
State integrals are out of scope. What can be formalised, and in which order: [`PLAN.md`](PLAN.md)
(data: [`classification.json`](classification.json)).

## Dependencies

- Mathlib (`v4.36.0`).
- [AxiomMath/RogersRamanujan](https://github.com/AxiomMath/RogersRamanujan)
  (arXiv:2607.01544), pinned to a commit in `lakefile.toml`: q-Pochhammer symbols,
  Gaussian binomials, the q-binomial theorem, Jacobi's triple product, Bailey's lemma and the
  Rogers–Ramanujan identities, over any strongly nonarchimedean complete ring (so in particular
  for formal power series). It pins the same Mathlib commit as this project; when updating
  Mathlib, update both together. It has no licence file at the pinned commit, so it is used as a
  dependency only and none of its code is copied here.

## Build

Requires [elan](https://github.com/leanprover/elan). From this folder:

```bash
lake exe cache get   # prebuilt Mathlib (~5 GB in .lake/)
lake build           # also compiles RogersRamanujan (~1 min, no prebuilt cache)
```

The toolchain and Mathlib version are pinned in `lean-toolchain` and `lake-manifest.json`.
