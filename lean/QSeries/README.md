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

### Irrationality exponents (`QSeries/Irrationality/`)

- `Basic.lean`: `ExponentLE ξ m` (`μ(ξ) ≤ m`), its link to Mathlib's `LiouvilleWith`, and the
  criterion `irrational_and_exponentLE_of_approx`: approximations `p_M, q_M` in a subring
  `𝒪 ⊆ ℂ` whose nonzero elements have norm `≥ 1` (`ℤ`, the Eisenstein integers, …) with
  `|q_M| ≤ e^{(α+o(1))a_M}`, `|q_Mξ − p_M| = e^{−(β+o(1))a_M}` give `ξ ∉ ℚ`, `μ(ξ) ≤ 1 + α/β`;
  `…_int` for `𝒪 = ℤ`.
- `Pade.lean`: the method of Padé-type approximants with a cancelled common divisor at `q = 1/b`,
  `|b| ≥ 2`: `irrational_and_exponentLE_of_pade` (over `𝒪`) and `…_pade_int` (over `ℤ`) give
  `μ ≤ 1 + (d₀ − c₀)/(e₀ − d₀ + c₀)` from degree, remainder and divisor growth rates
  `d₀M², e₀M², c₀M²`.
- `Eisenstein.lean`: `ℤ[ω]` as a `Subring ℂ` with `‖x‖ ≥ 1` on nonzero elements.

### Ball arithmetic (`QSeries/Ball/`)

- `Basic.lean`: complex balls with integer centre and radius at the fixed scale `2⁶⁴`, with
  `add`, `neg`, `mul`, `divInt`, `mulI`, conjugation, rationals, `π`, and the checks `absGe`,
  `absLe`; each operation has a membership lemma, so a `Bool` check evaluated by
  `decide +kernel` proves a numerical statement without `native_decide`.
- `Series.lean`: `e^z` (`expB`, `expB8`), the series `Σ z^{j+1}/(j+1)^e` with the geometric tail
  (`polylogSeries`: `Li₂`, `−log(1 − z)`), polynomials; two worked examples.

## Licence

MIT, as the rest of the repository (`../../LICENSE`).
