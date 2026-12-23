module

public import MockTheta.N21Defs
public import MockTheta.N20Pair
public import QSeries.AppellLerch.Mordell
import Mathlib.Tactic

/-!
# The state integrals below the axis (v39, v55, v56, v57, v72): definitions

Notation of v55/v56: `Im x < 0`, `b = √x`, `Q = e^{−2πix}`, `P = e^{πi/x}`. Below the axis
Faddeev's `Φ_b` is given by its product at the modulus `1/x` (`Φ_b = Φ_{1/b}`):
`1/Φ_b(y) = (−Q^{1/2}e^{2πy/b}; Q)_∞/(−P·e^{2πby}; P²)_∞ = 1/Z9.z9_Phi x⁻¹ y`. In the variable
`s = y/b` the lines `b·(L* + iη)` of v55 §1 and v56 §1 (`L* = σ·ℝ`, `σ = −i/(2x)`) are the lines
`{i(M·b' + η/b') : M ∈ ℝ}`, `b' = 1/b = √(1/x)`, in the direction `−ib'` (`Z9.z9_pt x⁻¹ M η`).

* `n27_b x = b`, `n27_Q x = Q`, `n27_P x = P`, `n27_Qp x α = Q^α = e^{−2πiαx}`,
  `n27_Pp x α = P^α = e^{πiα/x}`;
* `n27_I x η v`: the state integral `I(v) = ∫ e^{−πiy²+2πvy}/Φ_b(y) dy` along `b·(L* + iη)`;
* `n27_J x ω η v`: the kernel integral `J(v; w̃) = ∫ e^{−πiy²+2πvy}/(Φ_b(y)(1 + e^{2πy/b}/w̃)) dy`
  along `b·(L* + iη)`, `w̃ = ω`;
* `n27_mu x c = μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds = ½·h(½ − c; −x)` (Mordell's
  integral, `QSeries.AppellLerch.mordellH`), `n27_gam x c = γ(c) = (ix)^{−1/2}e^{−πic²/x}`;
* `n27_c x j = c_j = Q^{j²/2}/(Q; Q)_j`, `n27_rho x ω k = ρ_k(w̃)`, `n27_rho2 x k = ρ″_k`;
* `n27_Kint x ω η c`, `n27_K2int x η c`: the integrals `𝒦_{w̃}(c)`, `𝒦″(c)` of v55 §2 along
  `L* + iη`;
* `n27_K x c₀ c`, `n27_K2 x c`: the sums of Mordell integrals of Lemma P10 (ii) of v55 (for
  `𝒦_{w̃}`, `w̃ = e^{2πic₀/x}`, as in the proof of Theorem 38 of v56) and for `𝒦″`;
* `n27_NQ`, `n27_Cof`, `n27_Eof`, `n27_Q0`, `n27_Q1`, `n27_rhat`: the series `N_Q`, `C[r]`,
  `E[r]`, `𝒬₀^{c₀}`, `𝒬₁` and the constant `r̂₀` of v55 §3, v56 §1; `n27_T38 x c₀ a₁`,
  `n27_T37I x a`: the braces of Theorem 38 (for `J`) and of Theorem 37 (for `I`);
* `n27_lin a b c d`: the linear map of `ℂ × ℂ` with the matrix `[a, b; c, d]`;
* `n27_N τ`, `n27_M τ`: the vector `N(τ)` and the matrix `M(τ)` of v39 §1 for `Im τ < 0`
  (the type `y = −q^{1/2}`, `w̃ = −1`, on the line `η = −¼`);
* `n27_R`, `n27_rhoP`, `n27_rhoM`: `R = e^{−πiτ}` and the multipliers `ρ₊`, `ρ₋` of v57;
* `n27_frN`, `n27_th`, `n27_psi`, `n27_S`, `n27_nvec`, `n27_q0vec`, `n27_q1vec`, `n27_cc`,
  `n27_CP`, `n27_Lam`, `n27_T40`: the series and the right side of Theorem 40 of v59;
* `n27_kapP`, `n27_kapM`: the multipliers `κ₊`, `κ₋` of v72;
* `n27_calN x`, `n27_calM x`, `n27_Psi x`: `𝒩`, `ℳ` and `Ψ = (Ψ₁°, Ψ₀°) = 𝒩 + ℳ·G(−P)` of
  v72 §1 for `Im x < 0` (the type `y = −q`, `w̃ = 1`, on the line `η = 0`).

By Lemma P58 of v88 the integrals along `b·(L* + iη)` are the continuations of the integrals
above the axis; the continuation across the axis is not formalised, and these lines are the
definition here (as in the statements of Theorems 37, 38 of v55, v56).
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N27

open MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.AppellLerch

/-- `b = √x` for `Im x < 0`, written as `1/√(1/x)`. -/
def n27_b (x : ℂ) : ℂ := (z9_b x⁻¹)⁻¹

/-- `Q^α = e^{−2πiαx}`. -/
def n27_Qp (x α : ℂ) : ℂ := cexp (-(2 * π * I * α * x))

/-- `P^α = e^{πiα/x}`. -/
def n27_Pp (x α : ℂ) : ℂ := cexp (π * I * α / x)

/-- `Q = e^{−2πix}`. -/
def n27_Q (x : ℂ) : ℂ := cexp (-(2 * π * I * x))

/-- `P = e^{πi/x}`. -/
def n27_P (x : ℂ) : ℂ := cexp (π * I / x)

/-- The state integral `I(v)` below the axis, along the line `b·(L* + iη)` of v55 §1. -/
def n27_I (x : ℂ) (η : ℝ) (v : ℂ) : ℂ := n21_Il x⁻¹ η v

/-- The kernel integral `J(v; w̃)` below the axis, with the kernel `1/(1 + e^{2πy/b}/w̃)`,
`w̃ = ω`, along the line `b·(L* + iη)` of v55 §1, v56 §1. -/
def n27_J (x ω : ℂ) (η : ℝ) (v : ℂ) : ℂ :=
  -(I * z9_b x⁻¹) * ∫ M : ℝ, n21_g x⁻¹ v (z9_pt x⁻¹ M η) /
    (1 + cexp (2 * π * z9_b x⁻¹ * z9_pt x⁻¹ M η) / ω)

/-- Mordell's integral `μ(c) = ∫_ℝ e^{−πixs²+2πcs}/(1 + e^{2πs}) ds = ½·h(½ − c; −x)` (v55 §1). -/
def n27_mu (x c : ℂ) : ℂ := 1 / 2 * mordellH (1 / 2 - c) (-x)

/-- `γ(c) = (ix)^{−1/2}·e^{−πic²/x}` (v55 §1). -/
def n27_gam (x c : ℂ) : ℂ := (I * x) ^ (-(1 / 2) : ℂ) * cexp (-(π * I * c ^ 2 / x))

/-- `c_j = Q^{j²/2}/(Q; Q)_j` (v55 §2). -/
def n27_c (x : ℂ) (j : ℕ) : ℂ := n27_Qp x (j ^ 2 / 2) / (n27_Q x; n27_Q x)_j

/-- `ρ_k(w̃) = (−1)^{k+1}·w̃·P^{k²+3k+1}/((P²; P²)_∞(P²; P²)_k(1 − w̃P^{2k+1}))` (v56 §1; `ρ_k` of
v55 at `w̃ = 1`). -/
def n27_rho (x ω : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ (k + 1) * ω * n27_P x ^ (k ^ 2 + 3 * k + 1) /
    ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k *
      (1 - ω * n27_P x ^ (2 * k + 1)))

/-- `ρ″_k = (−1)^k·P^{k²+k}/((P²; P²)_∞(P²; P²)_k)` (v55 §2). -/
def n27_rho2 (x : ℂ) (k : ℕ) : ℂ :=
  (-1) ^ k * n27_P x ^ (k ^ 2 + k) / ((n27_P x ^ 2; n27_P x ^ 2)_∞ * (n27_P x ^ 2; n27_P x ^ 2)_k)

/-- `𝒦_{w̃}(c) = ∫_{L*+iη} e^{−πixs²+2πcs}/((1 + w/w̃)·(−Pw; P²)_∞) ds`, `w = e^{2πs}`, `w̃ = ω`
(v55 §2, v56 §1). The line `L* + iη` is `s = i(M/x + η)`, `M ∈ ℝ`, run through with decreasing
`M` (`L* = σ·ℝ`, `σ = −i/(2x)`), so `ds = −(i/x)·dM`. -/
def n27_Kint (x ω : ℂ) (η : ℝ) (c : ℂ) : ℂ :=
  -(I / x) * ∫ M : ℝ, cexp (-(π * I * x * (I * (M / x + η)) ^ 2) + 2 * π * c * (I * (M / x + η))) /
    ((1 + cexp (2 * π * (I * (M / x + η))) / ω) *
      (-n27_P x * cexp (2 * π * (I * (M / x + η))); n27_P x ^ 2)_∞)

/-- `𝒦″(c) = ∫_{L*+iη} e^{−πixs²+2πcs}/(−Pw; P²)_∞ ds`, `w = e^{2πs}` (v55 §2), on the line
`s = i(M/x + η)` as in `n27_Kint`. -/
def n27_K2int (x : ℂ) (η : ℝ) (c : ℂ) : ℂ :=
  -(I / x) * ∫ M : ℝ, cexp (-(π * I * x * (I * (M / x + η)) ^ 2) + 2 * π * c * (I * (M / x + η))) /
    (-n27_P x * cexp (2 * π * (I * (M / x + η))); n27_P x ^ 2)_∞

/-- `𝒦_{w̃}(c)` as a sum of Mordell integrals (Lemma P10 (ii) of v55; proof of Theorem 38 of
v56), `w̃ = e^{2πic₀/x}`:
`e^{πic₀²/x+2πicc₀/x}·μ(c + c₀)/(Pw̃; P²)_∞ +
  Σ_k ρ_k(w̃)·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)`. -/
def n27_K (x c₀ c : ℂ) : ℂ :=
  cexp (π * I * c₀ ^ 2 / x + 2 * π * I * c * c₀ / x) * n27_mu x (c + c₀) /
      (n27_P x * cexp (2 * π * I * c₀ / x); n27_P x ^ 2)_∞ +
    ∑' k : ℕ, n27_rho x (cexp (2 * π * I * c₀ / x)) k * n27_Pp x ((k + 1 / 2) ^ 2) *
      cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)

/-- `𝒦″(c) = Σ_k ρ″_k·P^{(k+½)²}·e^{−2πic(k+½)/x}·μ(c − k − ½)` (Lemma P10 (ii) of v55). -/
def n27_K2 (x c : ℂ) : ℂ :=
  ∑' k : ℕ, n27_rho2 x k * n27_Pp x ((k + 1 / 2) ^ 2) *
    cexp (-(2 * π * I * c * (k + 1 / 2) / x)) * n27_mu x (c - k - 1 / 2)

/-- The linear map of `ℂ × ℂ` with the matrix `[a, b; c, d]`. -/
def n27_lin (a b c d : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (a, c) + (LinearMap.snd ℂ ℂ ℂ).smulRight (b, d)

@[simp] lemma n27_lin_apply (a b c d : ℂ) (v : ℂ × ℂ) :
    n27_lin a b c d v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := by
  ext <;> simp [n27_lin, mul_comm]

/-! ### The reduced forms of Theorems 37 (v55) and 38 (v56) -/

/-- `N_Q(v) = Σ_{j≥0} Q^{j²}·vʲ/(Q; Q)_j` (v55 §3). -/
def n27_NQ (x v : ℂ) : ℂ := ∑' j : ℕ, n27_Q x ^ (j ^ 2) * v ^ j / (n27_Q x; n27_Q x)_j

/-- `C[r](a) = Σ_{k≥0} (−1)ᵏ·r_k·P^{(k+½)²}·e^{−2πia(k+½)/x}` (v55 §3). -/
def n27_Cof (x : ℂ) (r : ℕ → ℂ) (a : ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * r k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a * (k + 1 / 2) / x))

/-- `E[r](a) = Σ_{k≥1} r_k·P^{(k+½)²}·e^{−2πia(k+½)/x}·Σ_{i=1}^{k} (−1)^{k−i}·γ(a − ½ − i)`
(v55 §3; the term `k = 0` is `0`, and `(−1)^{k−i} = (−1)^{k+i}`). -/
def n27_Eof (x : ℂ) (r : ℕ → ℂ) (a : ℂ) : ℂ :=
  ∑' k : ℕ, r k * n27_Pp x ((k + 1 / 2) ^ 2) * cexp (-(2 * π * I * a * (k + 1 / 2) / x)) *
    ∑ i ∈ Finset.Icc 1 k, (-1) ^ (k + i) * n27_gam x (a - 1 / 2 - i)

/-- `𝒬₀^{c₀}(a) = i·Q^{3/8}·e^{−πia}·Σ_{j>m≥0} c_j·e^{2πijc₀}·z^{−m}·Q^{(2jm+j−1−m−m²)/2}`,
`z = e^{2πia}` (v56 §1; `𝒬₀(a)` of v55 §3 at `c₀ = 0`). -/
def n27_Q0 (x c₀ a : ℂ) : ℂ :=
  I * n27_Qp x (3 / 8) * cexp (-(π * I * a)) *
    ∑' j : ℕ, ∑ m ∈ Finset.range j, n27_c x j * cexp (2 * π * I * j * c₀) *
      cexp (-(2 * π * I * a * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)

/-- `𝒬₁(a) = −Q^{3/8}·e^{−πia}·Σ_{j>m≥0} (−1)ʲ·c_j·(−z)^{−m}·Q^{(2jm+j−1−m−m²)/2}`,
`z = e^{2πia}` (v55 §3). -/
def n27_Q1 (x a : ℂ) : ℂ :=
  -(n27_Qp x (3 / 8) * cexp (-(π * I * a))) *
    ∑' j : ℕ, ∑ m ∈ Finset.range j, (-1) ^ j * n27_c x j * (-1) ^ m *
      cexp (-(2 * π * I * a * m)) * n27_Qp x ((2 * j * m + j - 1 - m - m ^ 2) / 2)

/-- `r̂₀ = e^{πic₀²/x+2πia₁c₀/x}/(Pw̃; P²)_∞`, `w̃ = e^{2πic₀/x}` (v56 §1; `r₀ = 1/(P; P²)_∞` of v55
at `c₀ = 0`). -/
def n27_rhat (x c₀ a₁ : ℂ) : ℂ :=
  cexp (π * I * c₀ ^ 2 / x + 2 * π * I * a₁ * c₀ / x) /
    (n27_P x * cexp (2 * π * I * c₀ / x); n27_P x ^ 2)_∞

/-- The braces of Theorem 38 of v56 (`J(a₁/b; w̃) = b·{…}`), `a = a₁ + c₀`, `z₁ = e^{2πia₁}`,
`w̃ = e^{2πic₀/x}`:
`N_Q(1/z₁)·[r̂₀·μ(a) + C_{w̃}(a₁)·μ(a₁ − ½) + E_{w̃}(a₁)] + r̂₀·𝒬₀^{c₀}(a) + C_{w̃}(a₁)·𝒬₁(a₁)`.
At `c₀ = 0` these are the braces of the formula for `J` of Theorem 37 of v55. -/
def n27_T38 (x c₀ a₁ : ℂ) : ℂ :=
  n27_NQ x (cexp (-(2 * π * I * a₁))) *
      (n27_rhat x c₀ a₁ * n27_mu x (a₁ + c₀) +
        n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ * n27_mu x (a₁ - 1 / 2) +
        n27_Eof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁) +
    n27_rhat x c₀ a₁ * n27_Q0 x c₀ (a₁ + c₀) +
    n27_Cof x (n27_rho x (cexp (2 * π * I * c₀ / x))) a₁ * n27_Q1 x a₁

/-- The braces of the formula for `I` of Theorem 37 of v55 (`I(a/b) = b·{…}`):
`N_Q(1/z)·[C″(a)·μ(a − ½) + E″(a)] + C″(a)·𝒬₁(a)`. -/
def n27_T37I (x a : ℂ) : ℂ :=
  n27_NQ x (cexp (-(2 * π * I * a))) *
      (n27_Cof x (n27_rho2 x) a * n27_mu x (a - 1 / 2) + n27_Eof x (n27_rho2 x) a) +
    n27_Cof x (n27_rho2 x) a * n27_Q1 x a

/-! ### The pair law of v39 (`y = −q^{1/2}`) -/

/-- `ν = (i/b)·q^{1/48}·p^{−1/24}` of v39 §1 below the axis: `q^{1/48} = e^{2πiτ/48}`,
`p^{−1/24} = e^{πi/(24τ)}`. -/
def n27_nu (τ : ℂ) : ℂ := I / n27_b τ * cexp (2 * π * I * τ / 48) * cexp (π * I / (24 * τ))

/-- `R = e^{−πiτ}` (v39 §1 below the axis). -/
def n27_R (τ : ℂ) : ℂ := cexp (-(π * I * τ))

/-- `ρ₊ = i·c·(R/P)^{1/6}`, `c = e^{πi/4}τ^{−1/2}`, `(R/P)^{1/6} = e^{−πi(τ+1/τ)/6}` (v57). -/
def n27_rhoP (τ : ℂ) : ℂ :=
  I * (cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ)) * cexp (-(π * I * (τ + 1 / τ) / 6))

/-- `ρ₋ = c·(R/P)^{1/6}` (v57, v59). -/
def n27_rhoM (τ : ℂ) : ℂ :=
  cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ) * cexp (-(π * I * (τ + 1 / τ) / 6))

/-- `N(τ) = ν·(J(a₁/b), J((a₁ + τ)/b))`, `a₁ = (1 + τ)/2`, `w̃ = −1` (v39 §1), `Im τ < 0`. -/
def n27_N (τ : ℂ) : ℂ × ℂ :=
  n27_nu τ • (n27_J τ (-1) (-(1 / 4)) ((1 + τ) / 2 / n27_b τ),
    n27_J τ (-1) (-(1 / 4)) (((1 + τ) / 2 + τ) / n27_b τ))

/-- `M(τ) = ν·[I((a₁−1)/b), −p·I(a₁/b); I((a₁+τ−1)/b), −p·I((a₁+τ)/b)]`, `a₁ = (1 + τ)/2`,
`p = e^{−πi/τ} = 1/P` (v39 §1), `Im τ < 0`. -/
def n27_M (τ : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  n27_lin (n27_nu τ * n27_I τ 0 (((1 + τ) / 2 - 1) / n27_b τ))
    (-(n27_nu τ * (n27_P τ)⁻¹ * n27_I τ 0 ((1 + τ) / 2 / n27_b τ)))
    (n27_nu τ * n27_I τ 0 (((1 + τ) / 2 + τ - 1) / n27_b τ))
    (-(n27_nu τ * (n27_P τ)⁻¹ * n27_I τ 0 (((1 + τ) / 2 + τ) / n27_b τ)))

/-! ### The series of Theorem 40 of v59 -/

/-- `𝔑(v) = Σ_j (−1)ʲ·t^{2j²}·vʲ/(t²; t²)_j` (v59, notation). -/
def n27_frN (t v : ℂ) : ℂ := ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2) * v ^ j / (t ^ 2; t ^ 2)_j

/-- `θ_j = Σ_{|n|≤j} t^{−n²}` (v59, notation). -/
def n27_th (t : ℂ) (j : ℕ) : ℂ := ∑ n ∈ Finset.Icc (-(j : ℤ)) j, (t ^ (n.natAbs ^ 2))⁻¹

/-- `ψ_{j−1} = Σ_{n=0}^{j−1} (−1)ⁿ·t^{−n(n+1)}` (v59, notation; `ψ₋₁ = 0`). So `ψ_j` is
`n27_psi t (j + 1)`. -/
def n27_psi (t : ℂ) (j : ℕ) : ℂ := ∑ n ∈ Finset.range j, (-1) ^ n * (t ^ (n * (n + 1)))⁻¹

/-- `S[g] = Σ_{k≥0} (−1)ᵏ·t^{2k²+3k+1}·g_k/((t²; t²)_k(1 + t^{2k+1}))` (v59, notation). -/
def n27_S (t : ℂ) (g : ℕ → ℂ) : ℂ :=
  ∑' k : ℕ, (-1) ^ k * t ^ (2 * k ^ 2 + 3 * k + 1) * g k /
    ((t ^ 2; t ^ 2)_k * (1 + t ^ (2 * k + 1)))

/-- `𝐧 = (𝔑(t), −t²·𝔑(t³))` (Theorem 40 of v59). -/
def n27_nvec (t : ℂ) : ℂ × ℂ := (n27_frN t t, -(t ^ 2 * n27_frN t (t ^ 3)))

/-- `𝐪₀ = (−Σ_j (−1)ʲt^{2j²+j}ψ_{j−1}/(t²; t²)_j, t²·Σ_j (−1)ʲt^{2j²+3j}ψ_j/(t²; t²)_j)`
(Theorem 40 of v59). -/
def n27_q0vec (t : ℂ) : ℂ × ℂ :=
  (-∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + j) * n27_psi t j / (t ^ 2; t ^ 2)_j,
    t ^ 2 * ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + 3 * j) * n27_psi t (j + 1) / (t ^ 2; t ^ 2)_j)

/-- `𝐪₁ = ½·(Σ_j (−1)ʲt^{2j²+j}(θ_j − 1)/(t²; t²)_j,
  −t²·Σ_j (−1)ʲt^{2j²+3j}(θ_{j+1} − 1)/(t²; t²)_j)`
(Theorem 40 of v59). -/
def n27_q1vec (t : ℂ) : ℂ × ℂ :=
  (1 / 2 * ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + j) * (n27_th t j - 1) / (t ^ 2; t ^ 2)_j,
    -(1 / 2 * (t ^ 2 * ∑' j : ℕ, (-1) ^ j * t ^ (2 * j ^ 2 + 3 * j) * (n27_th t (j + 1) - 1) /
      (t ^ 2; t ^ 2)_j)))

/-- `c(τ) = e^{πi/4}·τ^{−1/2}` (v57, v59), so `(iτ)^{−1/2} = −i·c` for `Im τ < 0`. -/
def n27_cc (τ : ℂ) : ℂ := cexp (π * I / 4) * τ ^ (-(1 / 2) : ℂ)

/-- `C(P) = −i·P^{−1/4}·S_P[1]/(P²; P²)_∞` (v59 §1). -/
def n27_CP (τ : ℂ) : ℂ :=
  -(I * n27_Pp τ (-(1 / 4)) * n27_S (n27_P τ) (fun _ ↦ 1)) / (n27_P τ ^ 2; n27_P τ ^ 2)_∞

/-- `Λ = −i·R^{1/4}·μ(½; τ)/(−P; P²)_∞ + ½·R^{1/4}P^{−1/4}·[S_P[1] − c·S_P[θ]]/(P²; P²)_∞`
(Theorem 40 of v59); `R^{1/4} = e^{−πiτ/4}`. -/
def n27_Lam (τ : ℂ) : ℂ :=
  -(I * cexp (-(π * I * τ / 4)) * n27_mu τ (1 / 2)) / (-n27_P τ; n27_P τ ^ 2)_∞ +
    1 / 2 * cexp (-(π * I * τ / 4)) * n27_Pp τ (-(1 / 4)) *
      (n27_S (n27_P τ) (fun _ ↦ 1) - n27_cc τ * n27_S (n27_P τ) (n27_th (n27_P τ))) /
      (n27_P τ ^ 2; n27_P τ ^ 2)_∞

/-- The right side of Theorem 40 of v59:
`ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)_∞ + i·R^{1/4}·C(P)·𝐪₁(R)}`. -/
def n27_T40 (τ : ℂ) : ℂ × ℂ :=
  (n27_nu τ * n27_b τ) • (n27_Lam τ • n27_nvec (n27_R τ) -
    (I / (-n27_P τ; n27_P τ ^ 2)_∞) • n27_q0vec (n27_R τ) +
    (I * cexp (-(π * I * τ / 4)) * n27_CP τ) • n27_q1vec (n27_R τ))

/-! ### The functions `Ψ` of v72 (`y = −q`) -/

/-- `P₀ = 2^{−1/2}·b^{−1}·Q^{1/6}·P^{1/24}` (v72 §1), `Im x < 0`. -/
def n27_P0 (x : ℂ) : ℂ := ((√2 : ℝ) : ℂ)⁻¹ / n27_b x * n27_Qp x (1 / 6) * n27_Pp x (1 / 24)

/-- `c_a = i·P₀·e^{−πia}` (v72 §1). -/
def n27_ca (x a : ℂ) : ℂ := I * n27_P0 x * cexp (-(π * I * a))

/-- `𝒩 = (c_a·J(a/b))_{a = ½, ½ + x}`, `w̃ = 1` (v72 §1), `Im x < 0`. -/
def n27_calN (x : ℂ) : ℂ × ℂ :=
  (n27_ca x (1 / 2) * n27_J x 1 0 (1 / 2 / n27_b x),
    n27_ca x (1 / 2 + x) * n27_J x 1 0 ((1 / 2 + x) / n27_b x))

/-- `ℳ = (−c_a·I((a−1)/b), c_a·P^{−1}·I(a/b))_{a = ½, ½ + x}` (v72 §1), `Im x < 0`. -/
def n27_calM (x : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  n27_lin (-(n27_ca x (1 / 2) * n27_I x 0 ((1 / 2 - 1) / n27_b x)))
    (n27_ca x (1 / 2) * (n27_P x)⁻¹ * n27_I x 0 (1 / 2 / n27_b x))
    (-(n27_ca x (1 / 2 + x) * n27_I x 0 ((1 / 2 + x - 1) / n27_b x)))
    (n27_ca x (1 / 2 + x) * (n27_P x)⁻¹ * n27_I x 0 ((1 / 2 + x) / n27_b x))

/-- `κ₊ = −(ix)^{−1/2}·Q^{5/24}·P^{−1/6}` (v72). -/
def n27_kapP (x : ℂ) : ℂ :=
  -((I * x) ^ (-(1 / 2) : ℂ) * n27_Qp x (5 / 24) * n27_Pp x (-(1 / 6)))

/-- `κ₋ = i·Q^{−1/4}·κ₊` (v72). -/
def n27_kapM (x : ℂ) : ℂ := I * n27_Qp x (-(1 / 4)) * n27_kapP x

/-- `Ψ = (Ψ₁, Ψ₀) = 𝒩 + ℳ·G(−P)` of v72 §1: the functions `Ψ₁°`, `Ψ₀°` of v77. -/
def n27_Psi (x : ℂ) : ℂ × ℂ := n27_calN x + n27_calM x (n20_G (-n27_P x))

end MockTheta.N27
