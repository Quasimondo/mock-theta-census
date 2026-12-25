module

public import MockTheta.N21Defs
public import MockTheta.N6C101
import Mathlib.Tactic

/-!
# v6, v10: the bilinear combinations `𝓑₁, …, 𝓑₄` and the constant `κ` (definitions)

Notation of v6 §1, §2 and of v12 (`MockTheta.N21Defs`): `Im x > 0`, `q = e(x)` (`qOf x`),
`p = e(−1/(2x))` (`n21_p x`), `q^α = qOf (α·x)`. As functions of a nome:

* `n24_N0 q = N₀(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(q; q)_{2n}`,
  `n24_N1 q = N₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(q; q)_{2n+1}`,
  `n24_X q = X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(q; q)_{2n}`,
  `n24_Y q = Y(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(q; q)_{2n+1}`;
* `n24_Ep p = E₊(p) = Σ_{m≥0} (−1)ᵐp^{m(m+1)/2}/(p²; p²)_m`,
  `n24_Em p = E₋(p) = Σ_{m≥0} (−1)ᵐp^{m(m+3)/2}/(p²; p²)_m`, and `n24_Epc`, `n24_Emc`: the
  partners `E₊′`, `E₋′`, the same sums without the sign (the exponents `m(m+1)/2`, `m(m+3)/2`
  are integers, so the division in `ℕ` is exact);
* `n24_B1 x, …, n24_B4 x`: the bilinear combinations of v6 §2,
  `𝓑₁ = N₀(q)E₊′(p) + i·q^{−1/4}Y(q)E₊(p)`, `𝓑₃ = N₀(q)E₋′(p) − i·q^{−1/4}Y(q)E₋(p)`,
  `𝓑₂ = X(q)E₊(p) + i·q^{1/4}N₁(q)E₊′(p)`, `𝓑₄ = X(q)E₋(p) − i·q^{1/4}N₁(q)E₋′(p)`;
* `n24_psi p = ψ(p) = Σ_{n≥0} p^{n(n+1)/2}`;
* `n24_kappa x = κ = θ₄(q)·(p; p²)_∞/(2i·q^{1/4}·(−q; q)_∞·ψ(p))` (v10 §1), with
  `θ₄(q) = 1 + 2Σ_{n≥1} (−1)ⁿq^{n²}` (`MockTheta.N6.n6_c101_theta4`).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N24

open MockTheta.N21 MockTheta.N6 QSeries.Modular

/-- `N₀(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(q; q)_{2n}` (v6 §1). -/
def n24_N0 (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / (q; q)_(2 * n)

/-- `N₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(q; q)_{2n+1}` (v6 §1). -/
def n24_N1 (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / (q; q)_(2 * n + 1)

/-- `X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(q; q)_{2n}` (v3 (III), v6 §1). -/
def n24_X (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2) / (q; q)_(2 * n)

/-- `Y(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(q; q)_{2n+1}` (v3 (IV), v6 §1). -/
def n24_Y (q : ℂ) : ℂ := ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / (q; q)_(2 * n + 1)

/-- `E₊(p) = Σ_{m≥0} (−1)ᵐp^{m(m+1)/2}/(p²; p²)_m` (v6 §1). -/
def n24_Ep (p : ℂ) : ℂ := ∑' m : ℕ, (-1) ^ m * p ^ (m * (m + 1) / 2) / (p ^ 2; p ^ 2)_m

/-- `E₋(p) = Σ_{m≥0} (−1)ᵐp^{m(m+3)/2}/(p²; p²)_m` (v6 §1). -/
def n24_Em (p : ℂ) : ℂ := ∑' m : ℕ, (-1) ^ m * p ^ (m * (m + 3) / 2) / (p ^ 2; p ^ 2)_m

/-- `E₊′(p) = Σ_{m≥0} p^{m(m+1)/2}/(p²; p²)_m`, the partner of `E₊` (v6 §1). -/
def n24_Epc (p : ℂ) : ℂ := ∑' m : ℕ, p ^ (m * (m + 1) / 2) / (p ^ 2; p ^ 2)_m

/-- `E₋′(p) = Σ_{m≥0} p^{m(m+3)/2}/(p²; p²)_m`, the partner of `E₋` (v6 §1). -/
def n24_Emc (p : ℂ) : ℂ := ∑' m : ℕ, p ^ (m * (m + 3) / 2) / (p ^ 2; p ^ 2)_m

/-- `𝓑₁ = N₀(q)·E₊′(p) + i·q^{−1/4}·Y(q)·E₊(p)` (v6 §2), `q = e(x)`, `p = e(−1/(2x))`. -/
def n24_B1 (x : ℂ) : ℂ :=
  n24_N0 (qOf x) * n24_Epc (n21_p x) + I * qOf (-x / 4) * n24_Y (qOf x) * n24_Ep (n21_p x)

/-- `𝓑₂ = X(q)·E₊(p) + i·q^{1/4}·N₁(q)·E₊′(p)` (v6 §2), `q = e(x)`, `p = e(−1/(2x))`. -/
def n24_B2 (x : ℂ) : ℂ :=
  n24_X (qOf x) * n24_Ep (n21_p x) + I * qOf (x / 4) * n24_N1 (qOf x) * n24_Epc (n21_p x)

/-- `𝓑₃ = N₀(q)·E₋′(p) − i·q^{−1/4}·Y(q)·E₋(p)` (v6 §2), `q = e(x)`, `p = e(−1/(2x))`. -/
def n24_B3 (x : ℂ) : ℂ :=
  n24_N0 (qOf x) * n24_Emc (n21_p x) - I * qOf (-x / 4) * n24_Y (qOf x) * n24_Em (n21_p x)

/-- `𝓑₄ = X(q)·E₋(p) − i·q^{1/4}·N₁(q)·E₋′(p)` (v6 §2), `q = e(x)`, `p = e(−1/(2x))`. -/
def n24_B4 (x : ℂ) : ℂ :=
  n24_X (qOf x) * n24_Em (n21_p x) - I * qOf (x / 4) * n24_N1 (qOf x) * n24_Emc (n21_p x)

/-- Ramanujan's `ψ(p) = Σ_{n≥0} p^{n(n+1)/2}`. -/
def n24_psi (p : ℂ) : ℂ := ∑' n : ℕ, p ^ (n * (n + 1) / 2)

/-- `κ = θ₄(q)·(p; p²)_∞/(2i·q^{1/4}·(−q; q)_∞·ψ(p))` (v10 §1), `q = e(x)`, `p = e(−1/(2x))`. -/
def n24_kappa (x : ℂ) : ℂ :=
  n6_c101_theta4 (qOf x) * (n21_p x; n21_p x ^ 2)_∞ /
    (2 * I * qOf (x / 4) * (-qOf x; qOf x)_∞ * n24_psi (n21_p x))

end MockTheta.N24
