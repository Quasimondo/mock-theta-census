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

## Status of the formalisation (for the results viewer)

[`lean-status.json`](lean-status.json) lists every result of the addenda that has a Lean
formalisation, with its status as checked by Lean. It is generated, never edited by hand:

```bash
python3 lean/tools/lean_status.py          # from the repository root: build, check axioms, write
python3 lean/tools/lean_status.py --check  # exit 1 if the file is out of date
```

A Lean declaration is linked to a result by a tag on its own line in its docstring,
`[formalises: v42 Theorem 32]` for the whole statement or `[formalises: v42 Theorem 32 (a)]`
for a part (`vN` is the addendum that states the result). The status comes from
`#print axioms`, not from the tag: a declaration is `proved` only if Lean reports nothing
beyond `propext`, `Classical.choice`, `Quot.sound`; a `sorry` anywhere underneath makes it
`sorry`. Per result, `status` is `proved` (the whole statement), `partial` (some parts) or
`stated` (only statements with `sorry`). `id` is the id of the result in
`docs/results-graph.json`. A formal statement can differ in scope from the addendum (formal
power series instead of complex `|q| < 1`); `scope` and the Lean file say how.

## General-purpose code (candidates for upstreaming)

`MockTheta/ForMathlib/` holds code that does not depend on this project and is written in Mathlib
style, so that it can later be offered to Mathlib or to AxiomMath/RogersRamanujan:

- `ValuedNonarchimedean.lean`: every valued ring is a `NonarchimedeanRing` (missing in Mathlib at
  v4.36.0); a family of Laurent series tends to 0 when its orders tend to infinity; summability
  from a valuation bound.
- `GaussAlternating.lean`: Gauss's identity Σ_k [N;k]_q (−1)^k = (q;q²)_j (N = 2j), 0 (N odd),
  from the two Pascal rules, over any commutative ring.
- `ValuedStrong.lean`: every valued ring is a `StrongNonarchimedeanRing` (the class of
  AxiomMath/RogersRamanujan), so its q-series theorems (Euler, q-binomial, Jacobi triple product)
  apply in `LaurentSeries K`; `X` is topologically nilpotent there.
- `PowerSeriesHasSum.lean`: evaluation of a power series at a point where its terms tend to 0,
  as a `HasSum`, and its compatibility with `+`, `·` (Cauchy product, nonarchimedean),
  constants, `X` and `rescale`. Mathlib's `PowerSeries.eval₂` only covers topologically
  nilpotent points.
