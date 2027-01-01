module

public import MockTheta.N71FDefs
public import MockTheta.N48T227
public import MockTheta.N60DArcs
import Mathlib.Tactic

/-!
# Notation for the coefficient asymptotics of v218 to v224 (files `N75B2*`)

The coefficients `c(n)` of `θ₄·𝒪` are `N55.n55_c`; the cut series
`C_{J(n)}(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J(n)} β_j𝔅^{½}_j(A₁, n)]`, `J(n) = ⌊√n/2⌋`, is
`N71.n71_f_C n`; `F₄(n)` and `w = √(Vn)/2` are `N44.n44_F4`, `N44.n44_wn` (as in Corollary 83,
`N44C83`, `N52CAC83`). Here:

* `n75_b2_J4 n = ⌊√n/8⌋`, and the series of the fourth roots of v219,
  `C⁽⁴⁾_J(n) = √π·Re{i^{−n}(1 − i)Σ_{j<J}[d⁺_j𝔅^{½}_j(iV/8, n) + d⁻_j𝔅^{½}_j(−iV/8, n)]}`
  (`n75_b2_C4`), with the coefficients `d^±_j` of Corollary 77 of v215 (`N48.n48_dp227`,
  `N48.n48_dm227`);
* `S₆(n) = 3^{−7/12}n^{−1/2}e^{x}cos(x + πn/3 + π/4)`, `x = √(Vn)/3` (`n75_b2_S6`, v221);
* `𝔄_Σ(n) = (1/2π)∫_{|θ−π|≤Σt}θ₄(q)𝒪(q)e^{nt−inθ}dθ`, `t = √V/(6√n)` (`n75_b2_A`, v221);
* the statements of Theorem 231 of v218, Theorem 232 of v219, Theorem 233 of v220 and of the case
  `J = 1` of Theorem 234 of v221, as propositions (`n75_b2_T231` etc.), and Ramanujan's identity
  (L1) for real sequences `V₁`, `p` (`n75_b2_L1`).

`V₁(n)` and `p(n)` (the coefficients of `v₁` and `P`) are not defined in Lean; as in Corollary 83
they are arbitrary real sequences tied to `c(n)` by (L1).
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.N60

/-- The cut `J₄(n) = ⌊√n/8⌋` of v219. -/
def n75_b2_J4 (n : ℕ) : ℕ := ⌊√(n : ℝ) / 8⌋₊

/-- The series of the fourth roots cut after `J` terms (v219):
`C⁽⁴⁾_J(n) = √π·Re{i^{−n}(1 − i)Σ_{j<J}[d⁺_j𝔅^{½}_j(iV/8, n) + d⁻_j𝔅^{½}_j(−iV/8, n)]}`. -/
def n75_b2_C4 (J n : ℕ) : ℝ :=
  √π * ((-I) ^ n * (1 - I) * ∑ j ∈ Finset.range J,
    (N48.n48_dp227 j * n60d_B (I * ((Vcl / 8 : ℝ) : ℂ)) n j +
      N48.n48_dm227 j * n60d_B (-(I * ((Vcl / 8 : ℝ) : ℂ))) n j)).re

/-- `x = √(Vn)/3`, the exponent of the level of the sixth roots (v221). -/
def n75_b2_x6 (n : ℕ) : ℝ := √(Vcl * n) / 3

/-- `S₆(n) = 3^{−7/12}n^{−1/2}e^{x}cos(x + πn/3 + π/4)` (v221). -/
def n75_b2_S6 (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (-(7 / 12 : ℝ)) / √(n : ℝ) * Real.exp (n75_b2_x6 n) *
    Real.cos (n75_b2_x6 n + π * n / 3 + π / 4)

/-- The radius `t = √V/(6√n) = (V/(36n))^{1/2}` of v220, v221. -/
def n75_b2_t6 (n : ℕ) : ℝ := √(Vcl / (36 * n))

/-- `𝔄_Σ(n) = (1/2π)∫_{|θ−π|≤Σt}θ₄(q)𝒪(q)q^{−n}dθ`, `q = e^{−t+iθ}`, `t = √V/(6√n)` (v221). -/
def n75_b2_A (S : ℝ) (n : ℕ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (π - S * n75_b2_t6 n)..(π + S * n75_b2_t6 n),
    n60d_F (n75_b2_t6 n) n θ

/-- Ramanujan's identity (L1) of v192: `c(n) = (−1)ⁿV₁(n) − 2p(n)`. -/
def n75_b2_L1 (V1 p : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n

/-- **Theorem 231** of v218: `c(n) = C_{J(n)}(n) + F₄(n) + O(n^{−1}e^{(√V/2)√n})`. -/
def n75_b2_T231 : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |N55.n55_c n - N71.n71_f_C n - N44.n44_F4 n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n))

/-- **Theorem 232** of v219: `c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`. -/
def n75_b2_T232 : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |N55.n55_c n - N71.n71_f_C n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ))

/-- **Theorem 233** of v220 (for a sequence `p`): `−2p(n) = C_J(n) + O(e^{0.4999√n})`. -/
def n75_b2_T233 (p : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (0.4999 * √(n : ℝ))

/-- **Theorem 234** of v221 with `J = 1` (for a sequence `p`): for `20 ≤ Σ ≤ 70`,
`−2p(n) = 𝔄_Σ(n) + S₆(n) + O(n^{−1}e^{√(Vn)/3})`. -/
def n75_b2_T234 (p : ℕ → ℝ) : Prop :=
  ∀ S : ℝ, 20 ≤ S → S ≤ 70 → ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ‖((-2 * p n : ℝ) : ℂ) - n75_b2_A S n - (n75_b2_S6 n : ℂ)‖ ≤
      K * ((n : ℝ)⁻¹ * Real.exp (n75_b2_x6 n))

end MockTheta.N75
