module

public import MockTheta.N33PropE
public import MockTheta.N43G
public import MockTheta.N43T
import Mathlib.Tactic

/-!
# v17 §1–§4: notation for the shift identity and the factorial bound

Notation of `docs/addendum-v17.md` §1 in the variable `x = b²` (`b = z9_b x`), `t = −2πix`,
`q = e^{−t}`, contour angle `δ` (the text: `δ = 10°`), `β = arg b = arg x/2`, `γ = β + δ`,
`α = β − δ`; the contour `Γ` is `s = r·e^{−iγ}`, `r ∈ ℝ`, and `w = i·t·s`.

* `n62_s_t x = t = −2πix`;
* `n62_s_Psi x y = 1/Φ_b(y)`, the continuation `N29.n29_Psi x (1/2)` (Faddeev's integral and the
  functional equation in the direction `i/b`);
* `n62_s_C0 x = C₀ = 2^{−1/2}·e^{π²/(12t) + t/24}`;
* `n62_s_H x s = H(s) = C₀·e^{ts²/2}·Ψ(bs)/(2·cosh πs)` (the `ψ₁*` integrand) and
  `n62_s_H0 x s = H(s)·e^{w}` (the `ψ₀*` integrand);
* `n62_s_gam x δ = γ = arg x/2 + δ`;
* `n62_s_tk n k = τ_{n,k} = [tᵏ]τₙ`, `n62_s_tk0 n k = [tᵏ]τ⁰ₙ` (Taylor coefficients of
  `N43.n43_tau n`, `N43.n43_tau0 n` at `t = 0`);
* `n62_s_a k = ãₖ = Σ_{n≥0} (−1)ⁿ·τ_{n,k}`, `n62_s_a0 k = Σ_{n≥0} (−1)ⁿ·[tᵏ]τ⁰ₙ`;
* `n62_s_nu = ν = ln 2 − L·c₁`, `c₁ = 1/25 = 0.04`;
* `n62_s_UB S δ C κ`: the uniform bound `|H(s)| ≤ C·e^{−κ|s|}` on the contour `Γ`, for all `x ∈ S`
  (v16 §4, v15 Lemma 3′).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 QSeries.Analytic

/-- `t = −2πix`. -/
def n62_s_t (x : ℂ) : ℂ := -2 * π * I * x

/-- `1/Φ_b(y)`: the continuation `Ψ = n29_Psi x (1/2)`. -/
def n62_s_Psi (x y : ℂ) : ℂ := n29_Psi x (1 / 2) y

/-- `C₀ = 2^{−1/2}·e^{π²/(12t) + t/24}`. -/
def n62_s_C0 (x : ℂ) : ℂ :=
  cexp (π ^ 2 / (12 * n62_s_t x) + n62_s_t x / 24) / ((√2 : ℝ) : ℂ)

/-- `H(s) = C₀·e^{ts²/2}·Ψ(bs)/(2·cosh πs)`. -/
def n62_s_H (x s : ℂ) : ℂ :=
  n62_s_C0 x * cexp (n62_s_t x * s ^ 2 / 2) * n62_s_Psi x (z9_b x * s) /
    (2 * Complex.cosh (π * s))

/-- The `ψ₀*` integrand `H(s)·e^{w}`, `w = i·t·s`. -/
def n62_s_H0 (x s : ℂ) : ℂ := n62_s_H x s * cexp (I * n62_s_t x * s)

/-- `γ = arg x/2 + δ`; the contour is `s = r·e^{−iγ}`. -/
def n62_s_gam (x : ℂ) (δ : ℝ) : ℝ := arg x / 2 + δ

/-- `τ_{n,k} = [tᵏ]τₙ`. -/
def n62_s_tk (n k : ℕ) : ℂ := iteratedDeriv k (n43_tau n) 0 / k.factorial

/-- `[tᵏ]τ⁰ₙ`. -/
def n62_s_tk0 (n k : ℕ) : ℂ := iteratedDeriv k (n43_tau0 n) 0 / k.factorial

/-- `ãₖ = Σ_{n≥0} (−1)ⁿ·τ_{n,k}`. -/
def n62_s_a (k : ℕ) : ℂ := ∑' n : ℕ, (-1) ^ n * n62_s_tk n k

/-- `ã⁰ₖ = Σ_{n≥0} (−1)ⁿ·[tᵏ]τ⁰ₙ`. -/
def n62_s_a0 (k : ℕ) : ℂ := ∑' n : ℕ, (-1) ^ n * n62_s_tk0 n k

/-- `ν = ln 2 − L·c₁`, `c₁ = 1/25` (Corollary G). -/
def n62_s_nu : ℝ := Real.log 2 - n43_L * (1 / 25)

/-- The uniform bound on the contour: `|H(r·e^{−iγ})| ≤ C·e^{−κ|r|}` for all `x ∈ S`, `r ∈ ℝ`. -/
def n62_s_UB (S : Set ℂ) (δ C κ : ℝ) : Prop :=
  ∀ x ∈ S, ∀ r : ℝ, ‖n62_s_H x (r * cexp (-(n62_s_gam x δ * I)))‖ ≤ C * Real.exp (-(κ * |r|))

end MockTheta.N62
