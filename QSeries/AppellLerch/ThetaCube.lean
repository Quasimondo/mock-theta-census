module

public import QSeries.AppellLerch.Theta
public import QSeries.Analytic.EulerSwap
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# The theta function `j(z; q³)` at `z = q, q²` and Mathlib's `jacobiTheta₂`

* `qPochhammerInf_split_cube`: `(a; q)_∞ = (a; q³)_∞ (aq; q³)_∞ (aq²; q³)_∞`;
* `jTheta_cube_self`, `jTheta_cube_sq`: `j(q; q³) = j(q²; q³) = (q; q)_∞` (Euler's pentagonal
  number theorem as a product identity; with `hasSum_jTheta` it is the series
  `Σ_n (−1)ⁿ q^{n(3n ∓ 1)/2} = (q; q)_∞` over `ℂ`);
* `jacobiTheta₂_eq_jTheta`: `jacobiTheta₂ z τ = j(−e^{2πiz}e^{πiτ}; e^{2πiτ})` for `Im τ > 0`.
-/

@[expose] public section

open Filter Topology Finset QSeries.Identities QSeries.Analytic QTheory
open scoped QTheory Real

noncomputable section

namespace QSeries.AppellLerch

section field

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- `(a; q)_{3n} = (a; q³)_n (aq; q³)_n (aq²; q³)_n`. -/
theorem qPochhammer_three_mul (a q : 𝕜) (n : ℕ) :
    (a; q)_(3 * n) = (a; q ^ 3)_n * (a * q; q ^ 3)_n * (a * q ^ 2; q ^ 3)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [show 3 * (n + 1) = 3 * n + 1 + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ',
      qPochhammer_succ', ih, qPochhammer_succ', qPochhammer_succ', qPochhammer_succ']
    ring

omit [CompleteSpace 𝕜] in
lemma norm_cube_lt_one {q : 𝕜} (hq : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- `(a; q)_∞ = (a; q³)_∞ (aq; q³)_∞ (aq²; q³)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_split_cube (a : 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) :
    (a; q)_∞ = (a; q ^ 3)_∞ * (a * q; q ^ 3)_∞ * (a * q ^ 2; q ^ 3)_∞ := by
  have hq3 := norm_cube_lt_one hq
  have h1 := (tendsto_qPochhammer_qPochhammerInf a hq).comp
    (tendsto_id.const_mul_atTop' (by norm_num : 0 < 3))
  have h2 := ((tendsto_qPochhammer_qPochhammerInf a hq3).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q) hq3)).mul
    (tendsto_qPochhammer_qPochhammerInf (a * q ^ 2) hq3)
  refine tendsto_nhds_unique h1 (h2.congr fun n ↦ ?_)
  simp [qPochhammer_three_mul]

/-- `j(q; q³) = (q; q)_∞`. -/
theorem jTheta_cube_self {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jTheta (q ^ 3) q = (q; q)_∞ := by
  rw [jTheta, qPochhammerInf_split_cube q hq, show q ^ 3 / q = q * q by field_simp,
    show q * q ^ 2 = q ^ 3 by ring]

/-- `j(q²; q³) = (q; q)_∞`. -/
theorem jTheta_cube_sq {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    jTheta (q ^ 3) (q ^ 2) = (q; q)_∞ := by
  rw [jTheta, qPochhammerInf_split_cube q hq, show q ^ 3 / q ^ 2 = q by field_simp,
    show q * q ^ 2 = q ^ 3 by ring, show q * q = q ^ 2 by ring]
  ring

end field

open Complex in
/-- `jacobiTheta₂ z τ = j(−e^{2πiz}e^{πiτ}; e^{2πiτ})` for `Im τ > 0`. -/
theorem jacobiTheta₂_eq_jTheta (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ =
      jTheta (cexp (2 * π * I * τ)) (-(cexp (2 * π * I * z) * cexp (π * I * τ))) := by
  have hq0 : cexp (2 * π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hq1 : ‖cexp (2 * π * I * τ)‖ < 1 := by
    have e : (2 * π * I * τ).re = -(2 * π * τ.im) := by simp [mul_assoc]
    rw [Complex.norm_exp, e, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have hw : -(cexp (2 * π * I * z) * cexp (π * I * τ)) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
  refine ((hasSum_jacobiTheta₂_term z hτ).unique ?_)
  convert hasSum_jTheta hq0 hq1 hw using 1
  funext n
  have h1 : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have h2 : ((zChoose2 n : ℤ) : ℂ) * 2 = n * (n - 1) := by exact_mod_cast zChoose2_mul_two n
  rw [jacobiTheta₂_term, neg_eq_neg_one_mul (cexp (2 * π * I * z) * cexp (π * I * τ)), mul_zpow,
    mul_zpow, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  calc cexp (2 * π * I * n * z + π * I * n ^ 2 * τ)
      = cexp ((zChoose2 n : ℤ) * (2 * π * I * τ) + (n * (2 * π * I * z) + n * (π * I * τ))) := by
        congr 1
        linear_combination (-(π * I * τ)) * h2
    _ = ((-1) ^ n * (-1) ^ n) * (cexp ((zChoose2 n : ℤ) * (2 * π * I * τ)) *
          (cexp (n * (2 * π * I * z)) * cexp (n * (π * I * τ)))) := by
        rw [h1, one_mul, Complex.exp_add, Complex.exp_add]
    _ = _ := by ring

end QSeries.AppellLerch
