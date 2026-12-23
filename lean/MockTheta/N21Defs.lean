module

public import MockTheta.Z9C120
public import QSeries.Modular.ThetaProduct
import Mathlib.Tactic

/-!
# v12, v18: the state integrals `I(u)`, the kernel integrals `J(u)` and the series of the
`z`-family (definitions)

Notation of v12/v18: `Im x > 0`, `b = x^{1/2}` (principal, `Z9.z9_b`), `q = e(x)` (`qOf x`),
`p = e(−1/(2x))` (`n21_p`), `q̃ = p² = e(−1/x)`; powers `q^α = qOf (α·x)`,
`p^α = qOf (α·(−1/x)/2)`. Faddeev's `Φ_b(y) = (−q^{1/2}e^{2πby}; q)_∞/(−p·e^{2πy/b}; p²)_∞` is
`Z9.z9_Phi x y`. For `0 < δ < π/2 − arg b` and `L = e^{−iδ}ℝ`:

* `n21_g x u y = g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y)`, `n21_w x y = e^{2πy/b}`;
* `n21_I x δ u = I(u) = ∫_L g_u(y) dy`, `n21_J x δ u = J(u) = ∫_L g_u(y)/(1 + e^{2πy/b}) dy`;
* `n21_Il x ν u`: the integral of `g_u` over the line `{i(Mb + ν/b) : M ∈ ℝ}`, in the direction
  `−ib` (that of `L`);
* `n21_F q z = Σ q^{n(n+1)/2}zⁿ(−q; q)_n` (`F(z)`, `Ψ(z)` of v12),
  `n21_Fc q v = Σ q^{n²+n}vⁿ/(−q; q)_n` (`F̌(v)`, `Ψ̌(v)`);
* `n21_W p T = 𝒲(T; p) = Σ (−T)^k p^{k²+k}(p; p²)_k`,
  `n21_G0 p T = 𝒢₀(T) = Σ T^{−k}p^{2k²+k}/(p; p²)_k`,
  `n21_G1 p T = 𝒢₁(T) = Σ T^{−k}p^{2k²+3k}/(p; p²)_{k+1}`;
* `n21_H x y = H(y; q) = Σ y^m q^{m²/4}/(q; q)_m` (`q^{m²/4} = e(m²x/4)`), its even and odd
  parts `n21_He`, `n21_Ho` in `y`, and
  `n21_D x u = D(u)`, the sum over `k, n ≥ 0` of
  `(−1)^{kn+n} e^{πiu(bk+n/b)} q^{k²/4} p^{n²/2+n}/((q; q)_k(p²; p²)_n)`;
* `n21_c x = 2^{−1/2}e^{−iπ/4}q^{−1/24}q̃^{1/24}`, `n21_P x = (−q; q)_∞/(b·q^{1/8}·(p; p²)_∞)`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular

/-- `p = e(−1/(2x)) = e^{−πi/x}`. -/
def n21_p (x : ℂ) : ℂ := qOf (-1 / x / 2)

/-- `g_u(y) = e^{−πiy² + 2πuy}/Φ_b(y)` (v12 §1). -/
def n21_g (x u y : ℂ) : ℂ := cexp (-(π * I * y ^ 2) + 2 * π * u * y) / z9_Phi x y

/-- `w = e^{2πy/b}`, the variable of the kernel `1/(1 + w)`. -/
def n21_w (x y : ℂ) : ℂ := cexp (2 * π * y / z9_b x)

/-- The state integral `I(u) = ∫_L g_u(y) dy`, `L = e^{−iδ}ℝ` (v12 §1). -/
def n21_I (x : ℂ) (δ : ℝ) (u : ℂ) : ℂ :=
  ∫ r : ℝ, n21_g x u (r * cexp (-(δ * I))) * cexp (-(δ * I))

/-- The kernel integral `J(u) = ∫_L g_u(y)/(1 + e^{2πy/b}) dy`, `L = e^{−iδ}ℝ` (v12 §1). -/
def n21_J (x : ℂ) (δ : ℝ) (u : ℂ) : ℂ :=
  ∫ r : ℝ, n21_g x u (r * cexp (-(δ * I))) / (1 + n21_w x (r * cexp (-(δ * I)))) *
    cexp (-(δ * I))

/-- The integral of `g_u` over the line `{i(Mb + ν/b) : M ∈ ℝ}`, in the direction `−ib` (from
the upper left to the lower right, as `L`). -/
def n21_Il (x : ℂ) (ν : ℝ) (u : ℂ) : ℂ :=
  -(I * z9_b x) * ∫ M : ℝ, n21_g x u (z9_pt x M ν)

/-- `F(z) = Σ_{n≥0} q^{n(n+1)/2}zⁿ(−q; q)_n` (`Ψ(z)` of v12, `F(z)` of v18). -/
def n21_F (q z : ℂ) : ℂ := ∑' n : ℕ, q ^ (n * (n + 1) / 2) * z ^ n * (-q; q)_n

/-- `F̌(v) = Σ_{n≥0} q^{n²+n}vⁿ/(−q; q)_n` (`Ψ̌(v)` of v12). -/
def n21_Fc (q v : ℂ) : ℂ := ∑' n : ℕ, q ^ (n ^ 2 + n) * v ^ n / (-q; q)_n

/-- `𝒲(T; p) = Σ_{k≥0} (−T)^k p^{k²+k}(p; p²)_k`. -/
def n21_W (p T : ℂ) : ℂ := ∑' k : ℕ, (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k

/-- `𝒢₀(T) = Σ_{k≥0} T^{−k}p^{2k²+k}/(p; p²)_k`. -/
def n21_G0 (p T : ℂ) : ℂ := ∑' k : ℕ, T⁻¹ ^ k * p ^ (2 * k ^ 2 + k) / (p; p ^ 2)_k

/-- `𝒢₁(T) = Σ_{k≥0} T^{−k}p^{2k²+3k}/(p; p²)_{k+1}`. -/
def n21_G1 (p T : ℂ) : ℂ :=
  ∑' k : ℕ, T⁻¹ ^ k * p ^ (2 * k ^ 2 + 3 * k) / (p; p ^ 2)_(k + 1)

/-- `H(y; q) = Σ_{m≥0} y^m q^{m²/4}/(q; q)_m` at `q = e(x)`, `q^{m²/4} = e(m²x/4)` (v6). -/
def n21_H (x y : ℂ) : ℂ := ∑' m : ℕ, y ^ m * qOf (m ^ 2 * x / 4) / (qOf x; qOf x)_m

/-- The even part `H_e(y; q) = (H(y; q) + H(−y; q))/2`. -/
def n21_He (x y : ℂ) : ℂ := (n21_H x y + n21_H x (-y)) / 2

/-- The odd part `H_o(y; q) = (H(y; q) − H(−y; q))/2`. -/
def n21_Ho (x y : ℂ) : ℂ := (n21_H x y - n21_H x (-y)) / 2

/-- The term `(k, n)` of `D(u)`. -/
def n21_Dterm (x u : ℂ) (k n : ℕ) : ℂ :=
  (-1) ^ (k * n + n) * cexp (π * I * u * (k * z9_b x + n / z9_b x)) *
    qOf (k ^ 2 * x / 4) * qOf ((n ^ 2 / 2 + n) * (-1 / x) / 2) /
    ((qOf x; qOf x)_k * (qOf (-1 / x); qOf (-1 / x))_n)

/-- `D(u) = Σ_{k,n≥0} (−1)^{kn+n}·e^{πiu(bk+n/b)}·q^{k²/4}·p^{n²/2+n}/((q; q)_k·(p²; p²)_n)`
(v12 §1), `q^{k²/4} = e(k²x/4)`, `p^{n²/2+n} = e(−(n²/2+n)/(2x))`. -/
def n21_D (x u : ℂ) : ℂ := ∑' kn : ℕ × ℕ, n21_Dterm x u kn.1 kn.2

/-- `c = 2^{−1/2}·e^{−iπ/4}·q^{−1/24}·q̃^{1/24}` (v12 §1). -/
def n21_c (x : ℂ) : ℂ :=
  cexp (-(π * I / 4)) / (√2 : ℝ) * qOf (-x / 24) * qOf (-1 / x / 24)

/-- `P = (−q; q)_∞/(b·q^{1/8}·(p; p²)_∞)` (the prefactor of v11, v12 §1). -/
def n21_P (x : ℂ) : ℂ :=
  (-qOf x; qOf x)_∞ / (z9_b x * qOf (x / 8) * (n21_p x; n21_p x ^ 2)_∞)

end MockTheta.N21
