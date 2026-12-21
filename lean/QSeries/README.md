# QSeries

General-purpose Lean 4 material extracted from the `MockTheta` formalisation of this repository,
cleaned up and documented so that it can be used on its own. None of it was available in Mathlib
or in [RogersRamanujan](https://github.com/AxiomMath/RogersRamanujan) (the q-series library we
build on) when it was written.

The library is meant to become a separate repository later; until then it lives here as its own
Lake library (`lean_lib QSeries` in `../lakefile.toml`). It imports only Mathlib and
RogersRamanujan, never `MockTheta`.

## Conventions

- Namespace `QSeries.<Area>`; file names in `UpperCamelCase` under `QSeries/<Area>/`.
- Finite and infinite q-Pochhammer symbols are RogersRamanujan's `qPochhammer a q n` and
  `qPochhammerInf a q` wherever they fit; a local definition (e.g. for analytic infinite products
  over `ℂ`) states its relation to them.
- Statements in the generality the proof allows (any commutative ring, any field, any normed
  field), with general names; no project prefixes, no fixed `Q = s²` or `q = 1/b`.
- Every file has a module docstring (what, sources, what is not covered); every public theorem a
  docstring with the mathematical statement and, for classical identities, a reference.
- No `sorry`, no `native_decide`, no warnings; axioms only `propext`, `Classical.choice`,
  `Quot.sound`; lines at most 100 characters.

## Contents

(filled in per area)

## Licence

MIT, as the rest of the repository (`../../LICENSE`).
