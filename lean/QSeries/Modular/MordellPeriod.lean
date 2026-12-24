module

public import QSeries.Modular.EichlerPeriod
public import QSeries.Analytic.LaplaceInvSqrt
public import QSeries.AppellLerch.MordellIntLimit
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Tactic

/-!
# A Mordell integral is a period integral

For real `c` let `ϑ_c(z) = Σ_{n≥0} (−1)ⁿ(n + ½)cos(2πc(n + ½))e^{πi(n+½)²z}` (`mordellTheta`).

* `mordellTheta_two_mul`, `hasSum_mordellDual`: on the imaginary axis (`θ(y) = ϑ_c(iy)`,
  `mordellThetaR`), from Mathlib's `jacobiTheta₂'_functional_equation`,
  `2θ(y) = y^{−3/2}·Σ_{m∈ℤ} (−1)^m γ_m e^{−πγ_m²/y}`, `γ_m = m + ½ − c`;
* `integral_mordellThetaR_mul_exp`: for `|c| < ½` and real `w ≠ 0`,
  `∫₀^∞ θ(y)e^{−πw²y} dy = ½·cosh(2πcw)/cosh(πw)` (termwise with
  `QSeries.Analytic.integral_rpow_exp_inv_add` and two geometric series);
* `norm_mordellThetaR_le`: `|θ(y)| ≤ K·e^{−πy/4}` for `y > 0`, `|c| < ½`;
* `mordell_eq_period`: **for `Im σ > 0` and `|c| < ½`,
  `∫_ℝ e^{πiσw²}·cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}·∫₀^{i∞} ϑ_c(z)(z + σ)^{−1/2} dz`**, the path
  `z = it` (Fubini with `∫_ℝ e^{πi(it+σ)w²} dw = e^{πi/4}(it + σ)^{−1/2}`,
  `integral_cexp_pi_I_mul_sq`);
* `integrableOn_mordell_period_scale`: the integrand `i(it + σ)^{−1/2}ϑ_c(ilt)` is integrable on
  `t > 0`; `summable_mordellTheta_term`: the series of `ϑ_c(z)` converges absolutely on `ℍ`;
* `mordellInt_eq_period`: for `|a| < 1`, `Re α > 0` the Mordell integral
  `L_a(α) = ∫₀^∞ e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1) du` (`QSeries.Analytic.mordellInt`) is
  `(2π/(3α))e^{−πi/4}·∫₀^{i∞} [ϑ_{(a+½)/3} + ϑ_{(a−½)/3}](z)(z + 2πi/(3α))^{−1/2} dz`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- `ϑ_c(z) = Σ_{n≥0} (−1)ⁿ(n + ½)cos(2πc(n + ½))e^{πi(n+½)²z}`. -/
def mordellTheta (c : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2) * (Real.cos (2 * π * c * (n + 1 / 2)) : ℂ) *
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)

/-- The terms of `θ(y) = ϑ_c(iy)`. -/
def mordellTermR (c y : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * ((n : ℝ) + 1 / 2) * Real.cos (2 * π * c * (n + 1 / 2)) *
    Real.exp (-(π * ((n : ℝ) + 1 / 2) ^ 2 * y))

/-- `θ(y) = ϑ_c(iy)` (real). -/
def mordellThetaR (c y : ℝ) : ℝ := ∑' n : ℕ, mordellTermR c y n

theorem mordellTheta_I_mul (c y : ℝ) : mordellTheta c (I * y) = mordellThetaR c y := by
  rw [mordellThetaR, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [mordellTermR]
  push_cast
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem abs_mordellTermR_le (c : ℝ) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    |mordellTermR c y n| ≤ ((n : ℝ) + 1) * Real.exp (-π * y * n) * Real.exp (-(π * y / 4)) := by
  rw [mordellTermR, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Real.abs_exp]
  have h1 : |(n : ℝ) + 1 / 2| ≤ n + 1 := by rw [abs_of_pos (by positivity)]; linarith
  have h2 := Real.abs_cos_le_one (2 * π * c * (n + 1 / 2))
  have h3 : Real.exp (-(π * ((n : ℝ) + 1 / 2) ^ 2 * y)) ≤
      Real.exp (-π * y * n) * Real.exp (-(π * y / 4)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ π * y * n ^ 2 := by positivity
    nlinarith
  calc |(n : ℝ) + 1 / 2| * |Real.cos (2 * π * c * (n + 1 / 2))| *
        Real.exp (-(π * ((n : ℝ) + 1 / 2) ^ 2 * y))
      ≤ (n + 1) * 1 * (Real.exp (-π * y * n) * Real.exp (-(π * y / 4))) := by
        gcongr
    _ = _ := by ring

theorem summable_bound_nat {r : ℝ} (hr : 0 < r) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (-r * n) := by
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hr
  have h0 := Real.summable_pow_mul_exp_neg_nat_mul 0 hr
  refine (h1.add h0).congr fun n ↦ ?_
  simp; ring

theorem summable_mordellTermR (c : ℝ) {y : ℝ} (hy : 0 < y) :
    Summable (mordellTermR c y) := by
  refine Summable.of_norm_bounded ((summable_bound_nat (r := π * y) (by positivity)).mul_right
    (Real.exp (-(π * y / 4)))) fun n ↦ ?_
  rw [Real.norm_eq_abs]
  convert abs_mordellTermR_le c hy.le n using 2
  ring_nf

/-! ## The full sum over `ℤ` and the theta function of Jacobi -/

/-- The terms `(−1)ⁿ(n + ½)e^{2πic(n+½)}e^{πi(n+½)²z}` of `2ϑ_c(z)` over `n ∈ ℤ`. -/
def mordellFull (c : ℝ) (z : ℂ) (n : ℤ) : ℂ :=
  cexp (π * I * n) * ((n : ℂ) + 1 / 2) * cexp (2 * π * I * c * ((n : ℂ) + 1 / 2)) *
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)

/-- `u = c + z/2 + ½`. -/
def mordellU (c : ℝ) (z : ℂ) : ℂ := c + z / 2 + 1 / 2

theorem hasSum_mordellFull (c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (mordellFull c z) (cexp (π * I * c + π * I * z / 4) *
      (jacobiTheta₂' (mordellU c z) z / (2 * π * I) + jacobiTheta₂ (mordellU c z) z / 2)) := by
  have h := (((hasSum_jacobiTheta₂'_term (mordellU c z) hz).div_const (2 * π * I)).add
    ((hasSum_jacobiTheta₂_term (mordellU c z) hz).div_const 2)).mul_left
    (cexp (π * I * c + π * I * z / 4))
  refine h.congr_fun fun n ↦ ?_
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  simp only [mordellFull, jacobiTheta₂'_term, jacobiTheta₂_term, mordellU]
  set E := cexp (2 * π * I * (n : ℂ) * (c + z / 2 + 1 / 2) + π * I * (n : ℂ) ^ 2 * z)
  rw [show 2 * π * I * (n : ℂ) * E / (2 * π * I) = n * E by field_simp,
    show cexp (π * I * c + π * I * z / 4) * (n * E + E / 2) =
      ((n : ℂ) + 1 / 2) * (cexp (π * I * c + π * I * z / 4) * E) by ring,
    ← Complex.exp_add]
  rw [show ∀ a b k : ℂ, cexp a * k * cexp b = k * cexp (a + b) from
    fun a b k ↦ by rw [Complex.exp_add]; ring]
  rw [mul_assoc, ← Complex.exp_add]
  refine congrArg (fun x ↦ ((n : ℂ) + 1 / 2) * cexp x) ?_
  ring

theorem mordellFull_pair (c : ℝ) (z : ℂ) (n : ℕ) :
    mordellFull c z n + mordellFull c z (-(n + 1)) =
      2 * ((-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2) * (Real.cos (2 * π * c * (n + 1 / 2)) : ℂ) *
        cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)) := by
  have e1 : cexp (π * I * ((n : ℤ) : ℂ)) = (-1) ^ n := by
    rw [show π * I * ((n : ℤ) : ℂ) = n * (π * I) by push_cast; ring, Complex.exp_nat_mul,
      Complex.exp_pi_mul_I]
  have e2 : cexp (π * I * ((-(n + 1) : ℤ) : ℂ)) = -(-1) ^ n := by
    rw [show π * I * ((-(n + 1) : ℤ) : ℂ) = -(n * (π * I)) - π * I by push_cast; ring,
      Complex.exp_sub, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rcases neg_one_pow_eq_or ℂ n with h | h <;> rw [h] <;> norm_num
  have ecos : ((Real.cos (2 * π * c * (n + 1 / 2)) : ℝ) : ℂ) =
      (cexp (2 * π * I * c * ((n : ℂ) + 1 / 2)) +
        cexp (2 * π * I * c * (-((n : ℂ) + 1 / 2)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    congr 2 <;> congr 1 <;> ring
  simp only [mordellFull]
  rw [e1, e2, ecos]
  push_cast
  rw [show ((-((n : ℂ) + 1) + 1 / 2) ^ 2) = ((n : ℂ) + 1 / 2) ^ 2 by ring,
    show 2 * π * I * c * (-((n : ℂ) + 1) + 1 / 2) = 2 * π * I * c * (-((n : ℂ) + 1 / 2)) by ring]
  ring

theorem mordellTheta_two_mul (c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (mordellFull c z) (2 * mordellTheta c z) := by
  have h := (hasSum_mordellFull c hz).nat_add_neg_add_one
  have hs : HasSum (fun n : ℕ ↦ 2 * ((-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2) *
      (Real.cos (2 * π * c * (n + 1 / 2)) : ℂ) * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z)))
      (cexp (π * I * c + π * I * z / 4) *
      (jacobiTheta₂' (mordellU c z) z / (2 * π * I) + jacobiTheta₂ (mordellU c z) z / 2)) :=
    h.congr_fun fun n ↦ by rw [← mordellFull_pair]
  have hs2 := hs.summable.div_const 2
  have e : mordellTheta c z = cexp (π * I * c + π * I * z / 4) *
      (jacobiTheta₂' (mordellU c z) z / (2 * π * I) + jacobiTheta₂ (mordellU c z) z / 2) / 2 := by
    rw [← hs.tsum_eq, mordellTheta, ← tsum_div_const]
    exact tsum_congr fun n ↦ by ring
  rw [e, mul_div_cancel₀ _ two_ne_zero]
  exact hasSum_mordellFull c hz

/-! ## The transformation on the imaginary axis -/

/-- `γ_m = m + ½ − c`. -/
def mordellGamma (c : ℝ) (m : ℤ) : ℝ := m + 1 / 2 - c

/-- The dual terms `(−1)^m γ_m y^{−3/2} e^{−πγ_m²/y}`. -/
def mordellDual (c y : ℝ) (m : ℤ) : ℝ :=
  (-1 : ℝ) ^ m * mordellGamma c m * y ^ (-(3 / 2) : ℝ) * Real.exp (-(π * mordellGamma c m ^ 2 / y))

theorem mordell_fe_exponent (c y : ℝ) (hy : 0 < y) (m : ℤ) :
    (π * I * c + π * I * (I * y) / 4) + (-π * I * ((c : ℂ) + I * y / 2 + 1 / 2) ^ 2 / (I * y)) +
      (2 * π * I * m * (((c : ℂ) + I * y / 2 + 1 / 2) / (I * y)) +
        π * I * (m : ℂ) ^ 2 * (-1 / (I * y))) =
    -(π * ((m : ℂ) - 1 / 2 - c) ^ 2 / y) + (m * (π * I) - π * I / 2) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp
  ring_nf

theorem rpow_neg_three_halves {y : ℝ} (hy : 0 < y) : y ^ (-(3 / 2) : ℝ) = 1 / (y * √y) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hy.le (by norm_num), Real.rpow_neg hy.le]
  norm_num

/-- The dual term as the term of the transformed theta series. -/
theorem mordell_dual_term (c : ℝ) {y : ℝ} (hy : 0 < y) (m : ℤ) :
    cexp (π * I * c + π * I * (I * y) / 4) *
        (1 / (-I * (I * y)) ^ (1 / 2 : ℂ) * cexp (-π * I * mordellU c (I * y) ^ 2 / (I * y))) *
      (jacobiTheta₂'_term m (mordellU c (I * y) / (I * y)) (-1 / (I * y)) / (2 * π * I * (I * y)) -
        mordellU c (I * y) * jacobiTheta₂_term m (mordellU c (I * y) / (I * y)) (-1 / (I * y)) /
          (I * y) +
        jacobiTheta₂_term m (mordellU c (I * y) / (I * y)) (-1 / (I * y)) / 2) =
    (mordellDual c y (m - 1) : ℂ) := by
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq : (-I * (I * y)) ^ (1 / 2 : ℂ) = ((√y : ℝ) : ℂ) := by
    rw [show -I * (I * (y : ℂ)) = (y : ℂ) by ring_nf; rw [I_sq]; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hy.le, Real.sqrt_eq_rpow]
  have hsy : ((√y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hy).ne'
  set J := cexp (2 * π * I * m * (mordellU c (I * y) / (I * y)) + π * I * (m : ℂ) ^ 2 *
    (-1 / (I * y)))
  have hJ : jacobiTheta₂_term m (mordellU c (I * y) / (I * y)) (-1 / (I * y)) = J := rfl
  simp only [jacobiTheta₂'_term, hJ, hsq]
  have hbr : 2 * π * I * m * J / (2 * π * I * (I * y)) - mordellU c (I * y) * J / (I * y) +
      J / 2 = J * (-I * (((m : ℂ) - 1 / 2 - c) / y)) := by
    simp only [mordellU]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hbr]
  have hexp : cexp (π * I * c + π * I * (I * y) / 4) *
      cexp (-π * I * mordellU c (I * y) ^ 2 / (I * y)) * J =
      cexp (-(π * ((m : ℂ) - 1 / 2 - c) ^ 2 / y)) * (-1 : ℂ) ^ m * (-I) := by
    simp only [J, mordellU]
    rw [← Complex.exp_add, ← Complex.exp_add, mordell_fe_exponent c y hy m, Complex.exp_add,
      Complex.exp_sub, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have : cexp (π * I / 2) = I := by
      rw [show π * I / 2 = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
      rw [← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [this]
    field_simp
    rw [show I ^ 2 = -1 from I_sq]
    ring
  have hm : ((-1 : ℝ) ^ (m - 1) : ℝ) = -(-1) ^ m := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  rw [mordellDual, mordellGamma, hm, rpow_neg_three_halves hy]
  push_cast
  rw [show ((m : ℂ) - 1 + 1 / 2 - c) = (m : ℂ) - 1 / 2 - c by ring]
  linear_combination (1 / ((√y : ℝ) : ℂ) * (-I * (((m : ℂ) - 1 / 2 - c) / y))) * hexp +
    (1 / ((√y : ℝ) : ℂ) * (((m : ℂ) - 1 / 2 - c) / y) *
      cexp (-(π * ((m : ℂ) - 1 / 2 - c) ^ 2 / y)) * (-1 : ℂ) ^ m) * I_sq

/-- **The transformation of `θ`**: `2θ(y) = Σ_{m∈ℤ} (−1)^m γ_m y^{−3/2} e^{−πγ_m²/y}` for `y > 0`,
`γ_m = m + ½ − c`. -/
theorem hasSum_mordellDual (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasSum (mordellDual c y) (2 * mordellThetaR c y) := by
  have hτ : 0 < (I * (y : ℂ)).im := by simp [hy]
  have hτ' : 0 < (-1 / (I * (y : ℂ))).im := im_neg_one_div_pos hτ
  have hτ0 : I * (y : ℂ) ≠ 0 := by
    have : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    exact mul_ne_zero I_ne_zero this
  have hV := (hasSum_mordellFull c hτ).unique (mordellTheta_two_mul c hτ)
  rw [← Complex.hasSum_ofReal]
  push_cast
  rw [← mordellTheta_I_mul, ← hV, jacobiTheta₂'_functional_equation (mordellU c (I * y)) (I * y),
    jacobiTheta₂_functional_equation (mordellU c (I * y)) (I * y)]
  set u := mordellU c (I * y)
  have A := hasSum_jacobiTheta₂'_term (u / (I * y)) hτ'
  have B := hasSum_jacobiTheta₂_term (u / (I * y)) hτ'
  have H := (((A.div_const (2 * π * I * (I * y))).sub ((B.mul_left u).div_const (I * y))).add
    (B.div_const 2)).mul_left (cexp (π * I * c + π * I * (I * y) / 4) *
      (1 / (-I * (I * y)) ^ (1 / 2 : ℂ) * cexp (-π * I * u ^ 2 / (I * y))))
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : cexp (π * I * c + π * I * (I * y) / 4) *
      (1 / (-I * (I * y)) ^ (1 / 2 : ℂ) * cexp (-π * I * u ^ 2 / (I * y)) / (I * y) *
        (jacobiTheta₂' (u / (I * y)) (-1 / (I * y)) -
          2 * π * I * u * jacobiTheta₂ (u / (I * y)) (-1 / (I * y))) / (2 * π * I) +
      1 / (-I * (I * y)) ^ (1 / 2 : ℂ) * cexp (-π * I * u ^ 2 / (I * y)) *
        jacobiTheta₂ (u / (I * y)) (-1 / (I * y)) / 2) =
      cexp (π * I * c + π * I * (I * y) / 4) *
        (1 / (-I * (I * y)) ^ (1 / 2 : ℂ) * cexp (-π * I * u ^ 2 / (I * y))) *
        (jacobiTheta₂' (u / (I * y)) (-1 / (I * y)) / (2 * π * I * (I * y)) -
          u * jacobiTheta₂ (u / (I * y)) (-1 / (I * y)) / (I * y) +
          jacobiTheta₂ (u / (I * y)) (-1 / (I * y)) / 2) := by
    field_simp
  rw [e]
  have H2 : HasSum (fun m : ℤ ↦ (mordellDual c y (m - 1) : ℂ)) _ :=
    H.congr_fun fun m ↦ (mordell_dual_term c hy m).symm
  exact (Equiv.subRight (1 : ℤ)).hasSum_iff.1 H2

/-! ## The Laplace transform of `θ` -/

variable {c : ℝ}

theorem mordellGamma_nat_pos (hc : |c| < 1 / 2) (n : ℕ) : 0 < mordellGamma c n := by
  rw [mordellGamma]; rw [abs_lt] at hc; have : (0 : ℝ) ≤ n := n.cast_nonneg; push_cast; linarith

theorem mordellGamma_neg_lt (hc : |c| < 1 / 2) (n : ℕ) : mordellGamma c (-(n + 1)) < 0 := by
  rw [mordellGamma]; rw [abs_lt] at hc; have : (0 : ℝ) ≤ n := n.cast_nonneg; push_cast; linarith

theorem mordellGamma_ne (hc : |c| < 1 / 2) (m : ℤ) : mordellGamma c m ≠ 0 := by
  rcases le_or_gt 0 m with h | h
  · lift m to ℕ using h; exact (mordellGamma_nat_pos hc m).ne'
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
    exact (mordellGamma_neg_lt hc n).ne

theorem abs_mordellGamma_ge (hc : |c| < 1 / 2) (m : ℤ) : |(m : ℝ)| - 1 ≤ |mordellGamma c m| := by
  rw [mordellGamma]; rw [abs_lt] at hc
  have := abs_sub_abs_le_abs_sub (m : ℝ) (-(1 / 2 - c))
  rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < 1 / 2 - c)] at this
  rw [show (m : ℝ) + 1 / 2 - c = m - -(1 / 2 - c) by ring]
  linarith

theorem mordellDual_mul_exp (c y w : ℝ) (m : ℤ) :
    mordellDual c y m * Real.exp (-(π * w ^ 2 * y)) = (-1 : ℝ) ^ m * mordellGamma c m *
      (y ^ (-(3 / 2) : ℝ) * Real.exp (-((π * mordellGamma c m ^ 2) / y) - (π * w ^ 2) * y)) := by
  rw [mordellDual, sub_eq_add_neg, Real.exp_add]; ring

theorem sqrt_pi_div_mordell (c : ℝ) (m : ℤ) :
    √(π / (π * mordellGamma c m ^ 2)) = 1 / |mordellGamma c m| := by
  rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq_eq_abs, Real.sqrt_one]

theorem sqrt_mordell_mul (c w : ℝ) (m : ℤ) :
    √(π * mordellGamma c m ^ 2 * (π * w ^ 2)) = π * |mordellGamma c m| * |w| := by
  rw [show π * mordellGamma c m ^ 2 * (π * w ^ 2) = (π * |mordellGamma c m| * |w|) ^ 2 by
    rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring]
  exact Real.sqrt_sq (by positivity)

theorem integrableOn_mordellDual_mul_exp (hc : |c| < 1 / 2) {w : ℝ} (hw : w ≠ 0) (m : ℤ) :
    IntegrableOn (fun y ↦ mordellDual c y m * Real.exp (-(π * w ^ 2 * y))) (Ioi 0) := by
  simp_rw [mordellDual_mul_exp]
  have hg := mordellGamma_ne hc m
  exact (QSeries.Analytic.integrableOn_rpow_exp_inv_add (by positivity) (by positivity)).const_mul _

theorem integral_mordellDual_mul_exp (hc : |c| < 1 / 2) {w : ℝ} (hw : w ≠ 0) (m : ℤ) :
    ∫ y in Ioi 0, mordellDual c y m * Real.exp (-(π * w ^ 2 * y)) =
      (-1 : ℝ) ^ m * (mordellGamma c m / |mordellGamma c m|) *
        Real.exp (-(2 * π * |mordellGamma c m| * |w|)) := by
  simp_rw [mordellDual_mul_exp]
  have hg := mordellGamma_ne hc m
  rw [integral_const_mul, QSeries.Analytic.integral_rpow_exp_inv_add (by positivity)
    (by positivity), sqrt_pi_div_mordell, sqrt_mordell_mul]
  ring_nf

theorem integral_norm_mordellDual_mul_exp (hc : |c| < 1 / 2) {w : ℝ} (hw : w ≠ 0) (m : ℤ) :
    ∫ y in Ioi 0, ‖mordellDual c y m * Real.exp (-(π * w ^ 2 * y))‖ =
      Real.exp (-(2 * π * |mordellGamma c m| * |w|)) := by
  have hg := mordellGamma_ne hc m
  have e : ∀ y ∈ Ioi (0 : ℝ), ‖mordellDual c y m * Real.exp (-(π * w ^ 2 * y))‖ =
      |mordellGamma c m| * (y ^ (-(3 / 2) : ℝ) *
        Real.exp (-((π * mordellGamma c m ^ 2) / y) - (π * w ^ 2) * y)) := by
    intro y hy
    rw [mordellDual_mul_exp, Real.norm_eq_abs, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
    congr 1
    exact abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (Real.exp_pos _).le)
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    QSeries.Analytic.integral_rpow_exp_inv_add (by positivity) (by positivity),
    sqrt_pi_div_mordell, sqrt_mordell_mul]
  field_simp

theorem summable_exp_mordell (hc : |c| < 1 / 2) {w : ℝ} (hw : w ≠ 0) :
    Summable fun m : ℤ ↦ Real.exp (-(2 * π * |mordellGamma c m| * |w|)) := by
  have ha : 0 < 2 * π * |w| := by positivity
  have hg : Summable fun n : ℕ ↦ Real.exp (2 * π * |w|) * Real.exp (-(2 * π * |w|)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      ((Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero)).mul_left _
  have hb : ∀ m : ℤ, Real.exp (-(2 * π * |mordellGamma c m| * |w|)) ≤
      Real.exp (2 * π * |w|) * Real.exp (-(2 * π * |w|)) ^ (m.natAbs) := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := abs_mordellGamma_ge hc m
    have h2 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h2]
    nlinarith [abs_nonneg w]
  refine Summable.of_nonneg_of_le (fun m ↦ (Real.exp_pos _).le) hb ?_
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hg
  · simpa using hg

theorem hasSum_alt_geometric {W : ℝ} (hW : 0 < W) (d : ℝ) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.exp (-(2 * π * (n + d) * W)))
      (Real.exp (-(2 * π * d * W)) / (1 + Real.exp (-(2 * π * W)))) := by
  have hr : |-Real.exp (-(2 * π * W))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_lt_exp.2 (by have := Real.pi_pos; nlinarith)).trans_eq Real.exp_zero
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left (Real.exp (-(2 * π * d * W)))
  rw [sub_neg_eq_add, ← div_eq_mul_inv] at h
  refine h.congr_fun fun n ↦ ?_
  have e : Real.exp (-(2 * π * (n + d) * W)) =
      Real.exp (-(2 * π * d * W)) * Real.exp (n * -(2 * π * W)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e, neg_pow (Real.exp (-(2 * π * W))), ← Real.exp_nat_mul]; ring

theorem cosh_ratio_eq (c w : ℝ) :
    Real.exp (-(2 * π * (1 / 2 - c) * |w|)) / (1 + Real.exp (-(2 * π * |w|))) +
      Real.exp (-(2 * π * (1 / 2 + c) * |w|)) / (1 + Real.exp (-(2 * π * |w|))) =
    Real.cosh (2 * π * c * w) / Real.cosh (π * w) := by
  rw [← Real.cosh_abs (2 * π * c * w), ← Real.cosh_abs (π * w)]
  simp only [abs_mul, abs_of_pos Real.pi_pos, abs_two]
  rw [Real.cosh_eq, Real.cosh_eq]
  set W := |w|
  have hP := Real.exp_pos (π * W)
  have hQ := Real.exp_pos (2 * π * c * W)
  have e1 : Real.exp (-(2 * π * (1 / 2 - c) * W)) =
      Real.exp (2 * π * c * W) / Real.exp (π * W) := by
    rw [← Real.exp_sub]; congr 1; ring
  have e2 : Real.exp (-(2 * π * (1 / 2 + c) * W)) =
      1 / (Real.exp (2 * π * c * W) * Real.exp (π * W)) := by
    rw [← Real.exp_add, one_div (Real.exp _), ← Real.exp_neg]; congr 1; ring
  have e3 : Real.exp (-(2 * π * W)) = 1 / Real.exp (π * W) ^ 2 := by
    rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg]; congr 1; push_cast; ring
  have e4 : Real.exp (-(2 * π * |c| * W)) = 1 / Real.exp (2 * π * |c| * W) := by
    rw [one_div (Real.exp _), ← Real.exp_neg]
  have e5 : Real.exp (-(π * W)) = 1 / Real.exp (π * W) := by
    rw [one_div (Real.exp _), ← Real.exp_neg]
  have e6 : Real.exp (2 * π * |c| * W) + 1 / Real.exp (2 * π * |c| * W) =
      Real.exp (2 * π * c * W) + 1 / Real.exp (2 * π * c * W) := by
    rcases abs_choice c with h | h
    · rw [h]
    · rw [h, show 2 * π * -c * W = -(2 * π * c * W) by ring, Real.exp_neg]; field_simp; ring
  rw [e1, e2, e3, e4, e5, e6]
  field_simp

/-- **The Laplace transform of `θ`**: for `|c| < ½` and real `w ≠ 0`,
`∫₀^∞ θ(y)e^{−πw²y} dy = ½·cosh(2πcw)/cosh(πw)`. -/
theorem integral_mordellThetaR_mul_exp (hc : |c| < 1 / 2) {w : ℝ} (hw : w ≠ 0) :
    ∫ y in Ioi 0, mordellThetaR c y * Real.exp (-(π * w ^ 2 * y)) =
      Real.cosh (2 * π * c * w) / Real.cosh (π * w) / 2 := by
  have e : ∀ y ∈ Ioi (0 : ℝ), mordellThetaR c y * Real.exp (-(π * w ^ 2 * y)) =
      ∑' m : ℤ, mordellDual c y m * Real.exp (-(π * w ^ 2 * y)) / 2 := by
    intro y hy
    rw [tsum_div_const, tsum_mul_right, (hasSum_mordellDual c hy).tsum_eq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    ← integral_tsum_of_summable_integral_norm
      (fun m ↦ (integrableOn_mordellDual_mul_exp hc hw m).div_const 2) ?_]
  · simp_rw [integral_div, integral_mordellDual_mul_exp hc hw]
    have hW : 0 < |w| := abs_pos.2 hw
    have h1 := (hasSum_alt_geometric hW (1 / 2 - c)).div_const 2
    have h2 := (hasSum_alt_geometric hW (1 / 2 + c)).div_const 2
    have H := HasSum.of_nat_of_neg_add_one (f := fun m : ℤ ↦ (-1 : ℝ) ^ m *
      (mordellGamma c m / |mordellGamma c m|) *
        Real.exp (-(2 * π * |mordellGamma c m| * |w|)) / 2) (h1.congr_fun fun n ↦ ?_)
      (h2.congr_fun fun n ↦ ?_)
    · rw [H.tsum_eq, ← add_div, cosh_ratio_eq c w]
    · have hg := mordellGamma_nat_pos hc n
      rw [abs_of_pos hg, div_self hg.ne', zpow_natCast, mordellGamma]
      push_cast; ring_nf
    · have hg := mordellGamma_neg_lt hc n
      rw [abs_of_neg hg, div_neg, div_self hg.ne, mordellGamma,
        show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast]
      push_cast
      rw [pow_succ]
      field_simp
      ring_nf
      rw [pow_mul]; norm_num
      exact neg_one_pow_eq_or ℝ n
  · simp_rw [norm_div, Real.norm_two]
    refine ((summable_exp_mordell hc hw).div_const 2).congr fun m ↦ ?_
    rw [integral_div, integral_norm_mordellDual_mul_exp hc hw]

/-! ## Bounds and measurability of `θ` -/

theorem rpow_mul_exp_inv_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (hy1 : y ≤ 1) :
    y ^ (-(3 / 2) : ℝ) * Real.exp (-(a / y)) ≤ 2 / a ^ 2 := by
  rw [rpow_neg_three_halves hy]
  have hx : 0 ≤ a / y := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have hE : Real.exp (-(a / y)) ≤ 2 * y ^ 2 / a ^ 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (2 * y ^ 2 / a ^ 2)⁻¹ = (a / y) ^ 2 / 2 := by field_simp
      _ ≤ _ := by nlinarith
  have hs : y ≤ √y := by
    have := Real.sqrt_le_sqrt (show y ^ 2 ≤ y by nlinarith)
    rwa [Real.sqrt_sq hy.le] at this
  have h1 : 1 / (y * √y) ≤ 1 / y ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity); nlinarith
  calc 1 / (y * √y) * Real.exp (-(a / y)) ≤ 1 / y ^ 2 * (2 * y ^ 2 / a ^ 2) := by
        gcongr
    _ = 2 / a ^ 2 := by field_simp

theorem summable_mordell_majorant (c : ℝ) (hc : |c| < 1 / 2) :
    Summable fun m : ℤ ↦ |mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2)) := by
  have h1 := summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) (T := 1 / 2) (by norm_num) 1
  have h0 := summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) (T := 1 / 2) (by norm_num) 0
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) (h1.add h0)
  rw [abs_lt] at hc
  have hd : |(1 / 2 - c : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hg : |mordellGamma c m| ≤ |(m : ℝ)| + 1 := by
    rw [mordellGamma, show (m : ℝ) + 1 / 2 - c = m + (1 / 2 - c) by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hq : -(π * mordellGamma c m ^ 2 / 2) ≤
      -π * (1 / 2 * (m : ℝ) ^ 2 - 2 * (1 / 2) * |(m : ℝ)|) := by
    have : (m : ℝ) ^ 2 - 2 * |(m : ℝ)| ≤ mordellGamma c m ^ 2 := by
      rw [mordellGamma, show (m : ℝ) + 1 / 2 - c = m + (1 / 2 - c) by ring]
      have h3 := abs_le.1 hd
      have h4 : -(|(m : ℝ)|) ≤ (m : ℝ) := neg_abs_le _
      have h5 : (m : ℝ) ≤ |(m : ℝ)| := le_abs_self _
      nlinarith [abs_nonneg (m : ℝ), sq_abs (m : ℝ)]
    have := Real.pi_pos
    nlinarith
  simp only [pow_one, pow_zero, one_mul]
  calc |mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2))
      ≤ (|(m : ℝ)| + 1) * Real.exp (-π * (1 / 2 * (m : ℝ) ^ 2 - 2 * (1 / 2) * |(m : ℝ)|)) := by
        gcongr
    _ = _ := by push_cast; ring

theorem abs_mordellDual_le (c : ℝ) (hc : |c| < 1 / 2) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1)
    (m : ℤ) : |mordellDual c y m| ≤ 2 / (π * (1 / 2 - |c|) ^ 2 / 2) ^ 2 *
      (|mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2))) := by
  set a := π * (1 / 2 - |c|) ^ 2 / 2
  have hc0 : 0 < 1 / 2 - |c| := by linarith
  have ha : 0 < a := by positivity
  have hg : (1 / 2 - |c|) ^ 2 ≤ mordellGamma c m ^ 2 := by
    rcases le_or_gt 0 m with h | h
    · lift m to ℕ using h
      have := mordellGamma_nat_pos hc m
      have : 1 / 2 - |c| ≤ mordellGamma c m := by
        rw [mordellGamma]; have := le_abs_self c; have : (0 : ℝ) ≤ m := m.cast_nonneg
        push_cast; linarith
      nlinarith
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n + 1) := ⟨(-m - 1).toNat, by omega⟩
      have : mordellGamma c (-(n + 1)) ≤ -(1 / 2 - |c|) := by
        rw [mordellGamma]; have := neg_abs_le c; have : (0 : ℝ) ≤ n := n.cast_nonneg
        push_cast; linarith
      nlinarith
  have hexp : Real.exp (-(π * mordellGamma c m ^ 2 / y)) ≤
      Real.exp (-(π * mordellGamma c m ^ 2 / 2)) * Real.exp (-(a / y)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : π * mordellGamma c m ^ 2 / 2 ≤ π * mordellGamma c m ^ 2 / (2 * y) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : a / y ≤ π * mordellGamma c m ^ 2 / (2 * y) := by
      rw [div_le_div_iff₀ hy (by positivity)]
      have := mul_le_mul_of_nonneg_left hg (show 0 ≤ π * y by positivity)
      simp only [a]; nlinarith
    have e : π * mordellGamma c m ^ 2 / y = π * mordellGamma c m ^ 2 / (2 * y) +
        π * mordellGamma c m ^ 2 / (2 * y) := by field_simp; ring
    rw [e]; linarith
  have hr := rpow_mul_exp_inv_le ha hy hy1
  have hp : 0 ≤ y ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hy.le _
  rw [mordellDual, abs_mul, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_nonneg hp, Real.abs_exp]
  calc |mordellGamma c m| * y ^ (-(3 / 2) : ℝ) * Real.exp (-(π * mordellGamma c m ^ 2 / y))
      ≤ |mordellGamma c m| * y ^ (-(3 / 2) : ℝ) *
        (Real.exp (-(π * mordellGamma c m ^ 2 / 2)) * Real.exp (-(a / y))) := by gcongr
    _ = |mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2)) *
        (y ^ (-(3 / 2) : ℝ) * Real.exp (-(a / y))) := by ring
    _ ≤ |mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2)) * (2 / a ^ 2) := by
        gcongr
    _ = _ := by ring

theorem abs_tsum_le_tsum_abs_nat {f : ℕ → ℝ} (h : Summable fun i ↦ |f i|) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using h)

theorem abs_tsum_le_tsum_abs_int {f : ℤ → ℝ} (h : Summable fun i ↦ |f i|) :
    |∑' i, f i| ≤ ∑' i, |f i| := by
  simpa [Real.norm_eq_abs] using
    norm_tsum_le_tsum_norm (f := f) (by simpa [Real.norm_eq_abs] using h)

/-- `|θ(y)| ≤ K·e^{−πy/4}` for `y > 0` and `|c| < ½`. -/
theorem norm_mordellThetaR_le (c : ℝ) (hc : |c| < 1 / 2) :
    ∃ K, ∀ y : ℝ, 0 < y → |mordellThetaR c y| ≤ K * Real.exp (-(π * y / 4)) := by
  set C₁ := ∑' m : ℤ, 2 / (π * (1 / 2 - |c|) ^ 2 / 2) ^ 2 *
    (|mordellGamma c m| * Real.exp (-(π * mordellGamma c m ^ 2 / 2)))
  have hS1 := (summable_mordell_majorant c hc).mul_left (2 / (π * (1 / 2 - |c|) ^ 2 / 2) ^ 2)
  have hS2 := summable_bound_nat (r := π) Real.pi_pos
  set C₂ := ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-π * n)
  refine ⟨C₁ / 2 * Real.exp (π / 4) + C₂, fun y hy ↦ ?_⟩
  have hC₁ : 0 ≤ C₁ := tsum_nonneg fun m ↦ by positivity
  have hC₂ : 0 ≤ C₂ := tsum_nonneg fun n ↦ by positivity
  rcases le_or_gt y 1 with hy1 | hy1
  · have hD := hasSum_mordellDual c hy
    have hb : |2 * mordellThetaR c y| ≤ C₁ := by
      rw [← hD.tsum_eq]
      have hS := hS1.of_nonneg_of_le (fun m ↦ abs_nonneg _) (abs_mordellDual_le c hc hy hy1)
      exact (abs_tsum_le_tsum_abs_int hS).trans
        (hS.tsum_le_tsum (abs_mordellDual_le c hc hy hy1) hS1)
    have h1 : |mordellThetaR c y| ≤ C₁ / 2 := by
      rw [abs_mul, abs_two] at hb; linarith
    have h2 : 1 ≤ Real.exp (π / 4) * Real.exp (-(π * y / 4)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    calc |mordellThetaR c y| ≤ C₁ / 2 * 1 := by linarith
      _ ≤ C₁ / 2 * (Real.exp (π / 4) * Real.exp (-(π * y / 4))) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hC₂ (Real.exp_pos (-(π * y / 4))).le]
  · have hs := summable_mordellTermR c hy
    have hb : ∀ n, |mordellTermR c y n| ≤ ((n : ℝ) + 1) * Real.exp (-π * n) *
        Real.exp (-(π * y / 4)) := by
      intro n
      refine (abs_mordellTermR_le c hy.le n).trans ?_
      gcongr
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      nlinarith [Real.pi_pos]
    have hS3 := hS2.mul_right (Real.exp (-(π * y / 4)))
    have hS4 := hS3.of_nonneg_of_le (fun n ↦ abs_nonneg _) hb
    calc |mordellThetaR c y| ≤ ∑' n, |mordellTermR c y n| := abs_tsum_le_tsum_abs_nat hS4
      _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-π * n) * Real.exp (-(π * y / 4)) :=
          hS4.tsum_le_tsum hb hS3
      _ = C₂ * Real.exp (-(π * y / 4)) := tsum_mul_right
      _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg (div_nonneg hC₁ zero_le_two) (Real.exp_pos (π / 4)).le)
            (Real.exp_pos (-(π * y / 4))).le]

theorem aestronglyMeasurable_mordellThetaR_scale (c : ℝ) {l : ℝ} (hl : 0 < l) :
    AEStronglyMeasurable (fun y ↦ mordellThetaR c (l * y)) (volume.restrict (Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun N y ↦ ∑ n ∈ Finset.range N, mordellTermR c (l * y) n) (fun N ↦ ?_) ?_
  · refine Continuous.aestronglyMeasurable ?_
    unfold mordellTermR; fun_prop
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      (summable_mordellTermR c (mul_pos hl hy)).hasSum.tendsto_sum_nat

theorem aestronglyMeasurable_mordellThetaR (c : ℝ) :
    AEStronglyMeasurable (mordellThetaR c) (volume.restrict (Ioi 0)) := by
  simpa using aestronglyMeasurable_mordellThetaR_scale c one_pos

/-! ## The Gaussian integral and Lemma P2 -/

theorem exp_pi_quarter_im : (cexp (π * I / 4)).im = √2 / 2 := by
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_im,
    Real.sin_pi_div_four]

/-- `∫_ℝ e^{πiζw²} dw = e^{πi/4}·ζ^{−1/2}` for `Im ζ > 0` (principal root). -/
theorem integral_cexp_pi_I_mul_sq {ζ : ℂ} (hζ : 0 < ζ.im) :
    ∫ w : ℝ, cexp (π * I * ζ * w ^ 2) = cexp (π * I / 4) * ζ ^ (-(1 / 2 : ℂ)) := by
  have hb : 0 < (-(π * I * ζ)).re := by
    simp only [neg_re, mul_re, ofReal_re, I_re, zero_mul, ofReal_im, I_im, mul_zero, sub_zero,
      zero_sub, neg_neg, mul_im, add_zero]
    positivity
  have h := integral_gaussian_complex hb
  have e : (fun w : ℝ ↦ cexp (π * I * ζ * w ^ 2)) = fun w : ℝ ↦ cexp (-(-(π * I * ζ)) * w ^ 2) := by
    funext w; ring_nf
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : (π : ℂ) / -(π * I * ζ) = I / ζ := by
    field_simp
    ring_nf
    rw [I_sq]
  rw [e, h, cpow_half_eq, cpow_neg_half_eq, hq]
  set s := Complex.sqrt ζ
  have hs1 : 0 < s.re := QSeries.Analytic.re_sqrt_pos (slitPlane_of_im_pos hζ)
  have hs2 : 0 < s.im := QSeries.Analytic.im_sqrt_pos hζ
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs1
  refine QSeries.Analytic.sqrt_eq_of_sq_of_re_pos ?_ ?_
  · rw [mul_pow, exp_pi_quarter_sq, inv_pow, QSeries.Analytic.sqrt_sq_self, div_eq_mul_inv]
  · have hn : 0 < normSq s := normSq_pos.2 hs0
    rw [mul_re, inv_re, inv_im, exp_pi_quarter_re, exp_pi_quarter_im]
    have h2 : (0 : ℝ) < √2 := by positivity
    have : √2 / 2 * (s.re / normSq s) - √2 / 2 * (-s.im / normSq s) =
        √2 / 2 * (s.re + s.im) / normSq s := by field_simp; ring
    rw [this]
    positivity

/-- **A Mordell integral is a period integral** (Lemma P2 of v51): for `Im σ > 0` and `|c| < ½`,
`∫_ℝ e^{πiσw²}·cosh(2πcw)/cosh(πw) dw = 2e^{−πi/4}·∫₀^{i∞} ϑ_c(z)(z + σ)^{−1/2} dz`, the path
`z = it`, `t > 0`, principal root. -/
theorem mordell_eq_period {σ : ℂ} (hσ : 0 < σ.im) {c : ℝ} (hc : |c| < 1 / 2) :
    ∫ w : ℝ, cexp (π * I * σ * w ^ 2) *
        ((Real.cosh (2 * π * c * w) / Real.cosh (π * w) : ℝ) : ℂ) =
      2 * cexp (-(π * I / 4)) *
        ∫ t in Ioi (0 : ℝ), I * (I * t + σ) ^ (-(1 / 2 : ℂ)) * mordellTheta c (I * t) := by
  obtain ⟨K, hK⟩ := norm_mordellThetaR_le c hc
  set F : ℝ → ℝ → ℂ := fun t w ↦
    2 * (mordellThetaR c t : ℂ) * cexp (π * I * (I * t + σ) * w ^ 2) with hF
  have hne : ∀ᵐ w : ℝ, w ≠ 0 := by
    rw [ae_iff]; simp
  have step1 : ∫ w : ℝ, cexp (π * I * σ * w ^ 2) *
      ((Real.cosh (2 * π * c * w) / Real.cosh (π * w) : ℝ) : ℂ) =
      ∫ w : ℝ, ∫ t in Ioi 0, F t w := by
    refine integral_congr_ae (hne.mono fun w hw ↦ ?_)
    beta_reduce
    have h := integral_mordellThetaR_mul_exp hc hw
    have hf : ((Real.cosh (2 * π * c * w) / Real.cosh (π * w) : ℝ) : ℂ) =
        2 * ((∫ y in Ioi 0, mordellThetaR c y * Real.exp (-(π * w ^ 2 * y)) : ℝ) : ℂ) := by
      rw [h]; push_cast; ring
    rw [hf, ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hF]
    push_cast
    rw [show cexp (π * I * σ * w ^ 2) * (2 * ((mordellThetaR c t : ℂ) *
        cexp (-(π * w ^ 2 * t)))) = 2 * (mordellThetaR c t : ℂ) *
        (cexp (π * I * σ * w ^ 2) * cexp (-(π * w ^ 2 * t))) by ring, ← Complex.exp_add]
    congr 2
    ring_nf
    rw [I_sq]
    ring
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (mordellThetaR c p.1 : ℂ))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aestronglyMeasurable_mordellThetaR c).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ cexp (π * I * (I * p.1 + σ) * p.2 ^ 2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        cexp (π * I * (I * p.1 + σ) * p.2 ^ 2)).aestronglyMeasurable
    exact (h1.const_mul 2).mul h2
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hg := Integrable.mul_prod
      (((exp_neg_integrableOn_Ioi 0 (b := π / 4) (by positivity))).const_mul (2 * K))
      (integrable_exp_neg_mul_sq (b := π * σ.im) (by positivity))
    refine hg.mono' hmeas ?_
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := (volume : Measure ℝ))).ae (ae_restrict_mem measurableSet_Ioi)
    refine hfst.mono fun p hp ↦ ?_
    have ht : 0 < p.1 := hp
    simp only [Function.uncurry, hF]
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs, Complex.norm_two]
    have hre : (π * I * (I * (p.1 : ℂ) + σ) * (p.2 : ℂ) ^ 2).re =
        -(π * (p.1 + σ.im) * p.2 ^ 2) := by
      have e : (π * I * (I * (p.1 : ℂ) + σ) * (p.2 : ℂ) ^ 2) =
          ((-(π * p.1 * p.2 ^ 2) : ℝ) : ℂ) + (π * p.2 ^ 2 : ℝ) * I * σ := by
        push_cast; ring_nf; rw [I_sq]; ring
      rw [e]
      simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      ring
    rw [hre]
    have h1 := hK p.1 ht
    have h2 : Real.exp (-(π * (p.1 + σ.im) * p.2 ^ 2)) ≤ Real.exp (-(π * σ.im) * p.2 ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ π * p.1 * p.2 ^ 2 := by positivity
      nlinarith
    have h3 : Real.exp (-(π * p.1 / 4)) = Real.exp (-(π / 4) * p.1) := by congr 1; ring
    rw [h3] at h1
    calc 2 * |mordellThetaR c p.1| * Real.exp (-(π * (p.1 + σ.im) * p.2 ^ 2))
        ≤ 2 * (K * Real.exp (-(π / 4) * p.1)) * Real.exp (-(π * σ.im) * p.2 ^ 2) := by
          have hK0 : 0 ≤ K * Real.exp (-(π / 4) * p.1) := (abs_nonneg _).trans h1
          exact mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by linarith)
      _ = _ := by ring
  have step3 : ∫ t in Ioi 0, ∫ w : ℝ, F t w = ∫ t in Ioi 0, 2 * (mordellThetaR c t : ℂ) *
      (cexp (π * I / 4) * (I * t + σ) ^ (-(1 / 2 : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [hF]
    rw [integral_const_mul, integral_cexp_pi_I_mul_sq (by simp; linarith)]
  rw [step1, ← integral_integral_swap hint, step3, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hI : cexp (-(π * I / 4)) * I = cexp (π * I / 4) := by
    linear_combination (-cexp (-(π * I / 4))) * exp_pi_quarter_sq +
      cexp (π * I / 4) * exp_pi_quarter_mul_neg
  rw [mordellTheta_I_mul]
  linear_combination (-2 * (I * t + σ) ^ (-(1 / 2 : ℂ)) * (mordellThetaR c t : ℂ)) * hI

/-! ## Consequences: summability, integrability and the Mordell integrals `L_a(α)` -/

theorem summable_mordellTheta_term (c : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Summable fun n : ℕ ↦ (-1 : ℂ) ^ n * ((n : ℂ) + 1 / 2) *
      (Real.cos (2 * π * c * (n + 1 / 2)) : ℂ) * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z) := by
  refine Summable.of_norm_bounded (summable_bound_nat (r := π * z.im) (by positivity)) fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_exp, norm_real, Real.norm_eq_abs]
  have h1 : ‖(n : ℂ) + 1 / 2‖ ≤ n + 1 := by
    rw [show (n : ℂ) + 1 / 2 = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  have h2 := Real.abs_cos_le_one (2 * π * c * (n + 1 / 2))
  have hre : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * z).re = -(π * ((n : ℝ) + 1 / 2) ^ 2 * z.im) := by
    rw [show π * I * ((n : ℂ) + 1 / 2) ^ 2 * z = ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * (I * z) by
      push_cast; ring, re_ofReal_mul]
    simp
  rw [hre]
  have h3 : Real.exp (-(π * ((n : ℝ) + 1 / 2) ^ 2 * z.im)) ≤ Real.exp (-(π * z.im) * n) := by
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ π * z.im * n ^ 2 := by positivity
    nlinarith [Real.pi_pos]
  calc ‖(n : ℂ) + 1 / 2‖ * |Real.cos (2 * π * c * (n + 1 / 2))| *
        Real.exp (-(π * ((n : ℝ) + 1 / 2) ^ 2 * z.im))
      ≤ (n + 1) * 1 * Real.exp (-(π * z.im) * n) := by gcongr
    _ = _ := by ring

theorem norm_cpow_neg_half_le {t : ℝ} (ht : 0 ≤ t) {σ : ℂ} (hσ : 0 < σ.im) :
    ‖I * (I * t + σ) ^ (-(1 / 2 : ℂ))‖ ≤ σ.im ^ (-(1 / 2 : ℝ)) := by
  rw [norm_mul, norm_I, one_mul, norm_cpow_neg_half]
  refine Real.rpow_le_rpow_of_nonpos hσ ?_ (by norm_num)
  calc σ.im ≤ t + σ.im := by linarith
    _ = |(I * (t : ℂ) + σ).im| := by simp [abs_of_pos (show 0 < t + σ.im by linarith)]
    _ ≤ ‖I * (t : ℂ) + σ‖ := abs_im_le_norm _

/-- The integrand of the period integral of `ϑ_c` is integrable on the path, also after the
scaling `t ↦ lt` inside `ϑ_c`. -/
theorem integrableOn_mordell_period_scale {σ : ℂ} (hσ : 0 < σ.im) {c : ℝ} (hc : |c| < 1 / 2)
    {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun t : ℝ ↦ I * (I * t + σ) ^ (-(1 / 2 : ℂ)) * mordellTheta c (I * (l * t)))
      (Ioi 0) := by
  obtain ⟨K, hK⟩ := norm_mordellThetaR_le c hc
  have hg := ((exp_neg_integrableOn_Ioi 0 (b := π * l / 4) (by positivity))).const_mul
    (σ.im ^ (-(1 / 2 : ℝ)) * K)
  have e : (fun t : ℝ ↦ mordellTheta c (I * (l * t))) =
      fun t : ℝ ↦ ((mordellThetaR c (l * t) : ℝ) : ℂ) := by
    funext t; rw [← mordellTheta_I_mul]; push_cast; rfl
  refine hg.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.cpow_const (by fun_prop) fun t ht ↦ ?_
      exact slitPlane_of_im_pos (by have : (0 : ℝ) < t := ht; simp; linarith)
    · rw [e]
      exact Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_mordellThetaR_scale c hl)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, congrFun e t, norm_real, Real.norm_eq_abs]
    have h1 := norm_cpow_neg_half_le ht'.le hσ
    have h2 := hK (l * t) (mul_pos hl ht')
    have h3 : Real.exp (-(π * (l * t) / 4)) = Real.exp (-(π * l / 4) * t) := by congr 1; ring
    rw [h3] at h2
    calc ‖I * (I * (t : ℂ) + σ) ^ (-(1 / 2 : ℂ))‖ * |mordellThetaR c (l * t)|
        ≤ σ.im ^ (-(1 / 2 : ℝ)) * (K * Real.exp (-(π * l / 4) * t)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by ring

/-- The integrand of the period integral of `ϑ_c` is integrable on the path. -/
theorem integrableOn_mordell_period {σ : ℂ} (hσ : 0 < σ.im) {c : ℝ} (hc : |c| < 1 / 2) :
    IntegrableOn (fun t : ℝ ↦ I * (I * t + σ) ^ (-(1 / 2 : ℂ)) * mordellTheta c (I * t))
      (Ioi 0) := by
  simpa using integrableOn_mordell_period_scale hσ hc one_pos

/-- `(r·u)^{−1/2} = r^{−1/2}·u^{−1/2}` for real `r > 0`. -/
theorem cpow_neg_half_ofReal_mul {r : ℝ} (hr : 0 < r) (u : ℂ) :
    ((r : ℂ) * u) ^ (-(1 / 2 : ℂ)) = ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * u ^ (-(1 / 2 : ℂ)) := by
  rw [mul_cpow (by rw [arg_ofReal_of_nonneg hr.le, zero_add]; exact arg_mem_Ioc u),
    show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ofReal_cpow hr.le]

theorem integral_even_eq {f : ℝ → ℂ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) :
    ∫ x, f x = 2 * ∫ x in Ioi 0, f x := by
  calc ∫ x, f x = (∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn
          hf.integrableOn, Iic_union_Ioi, Measure.restrict_univ]
    _ = 2 * ∫ x in Ioi 0, f x := by
        rw [two_mul]
        congr 1
        rw [← neg_zero, ← integral_comp_neg_Iic, neg_zero]
        exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ (he x).symm

theorem integrable_gauss_cosh_ratio {σ : ℂ} (hσ : 0 < σ.im) {c : ℝ} (hc : |c| < 1 / 2) :
    Integrable fun w : ℝ ↦ cexp (π * I * σ * w ^ 2) *
      ((Real.cosh (2 * π * c * w) / Real.cosh (π * w) : ℝ) : ℂ) := by
  have hb : |2 * π * c| < π := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  refine (QSeries.Analytic.integrable_cosh_mul_div_cosh_mul Real.pi_pos hb).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop)
      (Complex.continuous_ofReal.comp (Continuous.div (by fun_prop) (by fun_prop)
        fun w ↦ (Real.cosh_pos _).ne')))
  · refine Eventually.of_forall fun w ↦ ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (π * I * σ * (w : ℂ) ^ 2).re = -(π * σ.im * w ^ 2) := by
      rw [show π * I * σ * (w : ℂ) ^ 2 = ((π * w ^ 2 : ℝ) : ℂ) * (I * σ) by push_cast; ring,
        re_ofReal_mul]
      simp; ring
    rw [hre, abs_of_pos (by positivity)]
    have : Real.exp (-(π * σ.im * w ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ π * σ.im * w ^ 2 := by positivity
      linarith
    calc Real.exp (-(π * σ.im * w ^ 2)) * (Real.cosh (2 * π * c * w) / Real.cosh (π * w))
        ≤ 1 * (Real.cosh (2 * π * c * w) / Real.cosh (π * w)) := by gcongr
      _ = _ := by rw [one_mul]

/-- **The Mordell integrals `L_a(α)` as period integrals** (§2 of v51): for `|a| < 1` and
`Re α > 0`, with `σ = 2πi/(3α)`, `c₁ = (a + ½)/3`, `c₂ = (a − ½)/3`,
`L_a(α) = (2π/(3α))·e^{−πi/4}·∫₀^{i∞} [ϑ_{c₁} + ϑ_{c₂}](z)·(z + σ)^{−1/2} dz`. -/
theorem mordellInt_eq_period {a : ℝ} (ha : |a| < 1) {α : ℂ} (hα : 0 < α.re) :
    QSeries.Analytic.mordellInt a α = 2 * π / (3 * α) * cexp (-(π * I / 4)) *
      ∫ t in Ioi (0 : ℝ), I * (I * t + 2 * π * I / (3 * α)) ^ (-(1 / 2 : ℂ)) *
        (mordellTheta ((a + 1 / 2) / 3) (I * t) + mordellTheta ((a - 1 / 2) / 3) (I * t)) := by
  set σ : ℂ := 2 * π * I / (3 * α) with hσdef
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hσ : 0 < σ.im := by
    rw [hσdef, div_eq_mul_inv, show 2 * π * I * (3 * α)⁻¹ = ((2 * π / 3 : ℝ) : ℂ) * (I * α⁻¹) by
      push_cast; field_simp, im_ofReal_mul]
    simp only [mul_im, I_re, inv_re, zero_mul, I_im, one_mul, zero_add]
    have : 0 < α.re / normSq α := div_pos hα (normSq_pos.2 hα0)
    positivity
  rw [abs_lt] at ha
  have hc1 : |(a + 1 / 2) / 3| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
  have hc2 : |(a - 1 / 2) / 3| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
  have h := QSeries.AppellLerch.mul_mordellInt_eq (abs_le.2 ⟨ha.1.le, ha.2.le⟩) hα
  set b : ℝ := 2 * π / 3 with hb
  have hb0 : 0 < b := by positivity
  set g : ℝ → ℂ := fun w ↦ cexp (π * I * σ * w ^ 2) *
    ((Real.cosh (2 * π * ((a + 1 / 2) / 3) * w) / Real.cosh (π * w) : ℝ) : ℂ) +
    cexp (π * I * σ * w ^ 2) *
    ((Real.cosh (2 * π * ((a - 1 / 2) / 3) * w) / Real.cosh (π * w) : ℝ) : ℂ) with hg
  have hsub : ∫ y in Ioi (0 : ℝ), cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) *
      (QSeries.AppellLerch.mordellKerR a y : ℂ) = b * ∫ w in Ioi (0 : ℝ), g w := by
    have hc := integral_comp_mul_left_Ioi' (fun y : ℝ ↦ cexp (-(3 * (y : ℂ) ^ 2 / (2 * α))) *
      (QSeries.AppellLerch.mordellKerR a y : ℂ)) 0 hb0
    rw [mul_zero] at hc
    rw [← hc, Complex.real_smul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    have a1 : (a + 1 / 2) * (b * w) = 2 * π * ((a + 1 / 2) / 3) * w := by rw [hb]; ring
    have a2 : (a - 1 / 2) * (b * w) = 2 * π * ((a - 1 / 2) / 3) * w := by rw [hb]; ring
    have a3 : 3 / 2 * (b * w) = π * w := by rw [hb]; ring
    simp only [hg, QSeries.AppellLerch.mordellKerR]
    rw [a1, a2, a3, ← mul_add]
    congr 1
    · congr 1
      rw [hσdef, hb]; push_cast; field_simp; ring_nf; rw [I_sq]; ring
    · push_cast; ring
  have hi1 := integrable_gauss_cosh_ratio hσ hc1
  have hi2 := integrable_gauss_cosh_ratio hσ hc2
  have heven : ∫ w : ℝ, g w = 2 * ∫ w in Ioi (0 : ℝ), g w := by
    refine integral_even_eq (hi1.add hi2) fun w ↦ ?_
    have e : ∀ k : ℝ, Real.cosh (k * -w) = Real.cosh (k * w) := fun k ↦ by
      rw [mul_neg, Real.cosh_neg]
    simp only [hg]
    rw [show ((-w : ℝ) : ℂ) ^ 2 = (w : ℂ) ^ 2 by push_cast; ring, e, e, e]
  have hsplit : ∫ w : ℝ, g w = 2 * cexp (-(π * I / 4)) *
      ∫ t in Ioi (0 : ℝ), I * (I * t + σ) ^ (-(1 / 2 : ℂ)) *
        (mordellTheta ((a + 1 / 2) / 3) (I * t) + mordellTheta ((a - 1 / 2) / 3) (I * t)) := by
    rw [integral_add hi1 hi2, mordell_eq_period hσ hc1, mordell_eq_period hσ hc2]
    simp_rw [mul_add]
    rw [integral_add (integrableOn_mordell_period hσ hc1) (integrableOn_mordell_period hσ hc2)]
    ring
  have hfin : α * QSeries.Analytic.mordellInt a α = b * cexp (-(π * I / 4)) *
      ∫ t in Ioi (0 : ℝ), I * (I * t + σ) ^ (-(1 / 2 : ℂ)) *
        (mordellTheta ((a + 1 / 2) / 3) (I * t) + mordellTheta ((a - 1 / 2) / 3) (I * t)) := by
    rw [h, hsub]
    have e2 : ∫ w in Ioi (0 : ℝ), g w = (∫ w : ℝ, g w) / 2 := by rw [heven]; ring
    rw [e2, hsplit]; ring
  rw [hb] at hfin
  have e : QSeries.Analytic.mordellInt a α = (α * QSeries.Analytic.mordellInt a α) / α := by
    field_simp
  rw [e, hfin]
  push_cast
  field_simp

end QSeries.Modular

end
