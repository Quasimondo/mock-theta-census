module

public import QSeries.ClassNumber.Beta
public import QSeries.HolProj.BetaIntegral
public import QSeries.IndefTwo.Factor
import Mathlib.Tactic

/-!
# Zagier's `β` in closed form, and the completed function `φ` of the unary series `U₂`

For `t ≥ 0`, `β(t) = ∫₁^∞ w^{−3/2}e^{−tw} dw` (`QSeries.ClassNumber.betaZ`,
`QSeries.HolProj.betaInt`) is

  `β(t) = 2e^{−t} − 2√(πt)·(1 − E(√(t/π)))` (`betaZ_eq_erfE`, `betaInt_eq_erfE`),

with Zwegers' `E(x) = erf(√π x)` (`QSeries.Indefinite.erfE`), i.e. `β(t) = 2e^{−t} −
2√(πt)·erfc(√t)`. Proof: `w ↦ −2e^{−tw}/√w − 2√(πt)·E(√(t/π)√w)` is a primitive of the
integrand (`hasDerivAt_betaPrimitiveE`).

Consequently the completed function `φ(x) = −Nx(E(−√(2Nv)x) + sgn x) + √(2Nv)/(2πv)·e^{−2πNvx²}`
of the unary series `U₂` of `QSeries.IndefTwo.Factor` (the completion of `−N|x|`) is

  `φ(x) = √(2Nv)/(4πv)·β(2πNvx²)` (`phiU_eq_betaZ`);

for `N = 2`: `φ(x) = 8·β(4πvx²)/(16π√v)` (`phiU_two_eq_betaZ`), the summand of the non-holomorphic
part of Zagier's weight-`3/2` Eisenstein series.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Filter Topology
open QSeries.Indefinite

namespace QSeries.ClassNumber

/-- `betaInt` and `betaZ` are the same function. -/
lemma betaInt_eq_betaZ (t : ℝ) : QSeries.HolProj.betaInt t = betaZ t := by
  simp only [QSeries.HolProj.betaInt, betaZ, betaIntegrand]
  congr 1; funext w; congr 2; norm_num

lemma rpow_neg_three_halves {w : ℝ} (hw : 0 < w) : w ^ (-(3 : ℝ) / 2) = 1 / (w * √w) := by
  rw [show -(3 : ℝ) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hw.le,
    Real.rpow_add hw, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]

/-- A primitive of `w^{−3/2}e^{−tw}` on `w > 0`, for `t ≥ 0`. -/
lemma hasDerivAt_betaPrimitiveE {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) :
    HasDerivAt (fun u : ℝ ↦ -2 * (rexp (-(t * u)) / √u) -
      2 * √(π * t) * erfE (√(t / π) * √u)) (betaIntegrand t w) w := by
  have hsw : 0 < √w := Real.sqrt_pos.2 hw
  have hs : HasDerivAt (fun u : ℝ ↦ √u) (1 / (2 * √w)) w := by
    simpa using (Real.hasDerivAt_sqrt hw.ne')
  have he : HasDerivAt (fun u : ℝ ↦ rexp (-(t * u))) (rexp (-(t * w)) * (-t)) w := by
    have := ((hasDerivAt_id w).const_mul t).neg.exp
    simpa using this
  have h1 := (he.div hs hsw.ne').const_mul (-2)
  have h2 := ((hasDerivAt_erfE (√(t / π) * √w)).comp w (hs.const_mul (√(t / π)))).const_mul
    (2 * √(π * t))
  convert h1.sub h2 using 1
  case e'_8 => funext u; simp
  change w ^ (-(3 : ℝ) / 2) * rexp (-(t * w)) = _
  rw [rpow_neg_three_halves hw]
  have hst : √(π * t) * √(t / π) = t := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show π * t * (t / π) = t ^ 2 by field_simp]
    exact Real.sqrt_sq ht
  have hex : rexp (-π * (√(t / π) * √w) ^ 2) = rexp (-(t * w)) := by
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hw.le]
    field_simp
  rw [hex]
  have hww : √w ^ 2 = w := Real.sq_sqrt hw.le
  generalize rexp (-(t * w)) = E
  generalize √(π * t) = p at hst ⊢
  generalize √(t / π) = s at hst ⊢
  generalize √w = r at hww hsw ⊢
  subst hww hst
  field_simp
  ring

/-- **`β` in closed form**: `β(t) = 2e^{−t} − 2√(πt)·(1 − E(√(t/π)))` for `t ≥ 0`, i.e.
`β(t) = 2e^{−t} − 2√(πt)·erfc(√t)`. -/
theorem betaZ_eq_erfE {t : ℝ} (ht : 0 ≤ t) :
    betaZ t = 2 * rexp (-t) - 2 * √(π * t) * (1 - erfE (√(t / π))) := by
  rw [betaZ, integral_Ioi_of_hasDerivAt_of_tendsto (m := -2 * √(π * t))
    (hasDerivAt_betaPrimitiveE ht one_pos).continuousAt.continuousWithinAt
    (fun w hw ↦ hasDerivAt_betaPrimitiveE ht (lt_trans one_pos hw)) (integrableOn_betaZ ht)]
  · simp only [mul_one, Real.sqrt_one, div_one]
    ring
  · have h0 : Tendsto (fun u : ℝ ↦ rexp (-(t * u)) / √u) atTop (𝓝 0) := by
      have hi : Tendsto (fun u : ℝ ↦ 1 / √u) atTop (𝓝 0) := by
        refine (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).congr fun u ↦ ?_
        simp
      refine squeeze_zero' (Eventually.of_forall fun u ↦ ?_) ?_ hi
      · by_cases hu : 0 ≤ u
        · positivity
        · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hu), div_zero]
      · filter_upwards [eventually_gt_atTop 0] with u hu
        have : rexp (-(t * u)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        exact div_le_div_of_nonneg_right this (Real.sqrt_nonneg u)
    have h1 : Tendsto (fun u : ℝ ↦ √(π * t) * erfE (√(t / π) * √u)) atTop (𝓝 (√(π * t))) := by
      rcases ht.lt_or_eq with htp | rfl
      · have hk : 0 < √(t / π) := Real.sqrt_pos.2 (by positivity)
        simpa using (tendsto_erfE_atTop.comp
          (tendsto_sqrt_atTop.const_mul_atTop hk)).const_mul (√(π * t))
      · simp
    have := (h0.const_mul (-2)).sub (h1.const_mul 2)
    convert this using 2
    · ring
    · ring

/-- `β` in closed form, for `QSeries.HolProj.betaInt`. -/
theorem betaInt_eq_erfE {t : ℝ} (ht : 0 ≤ t) :
    QSeries.HolProj.betaInt t = 2 * rexp (-t) - 2 * √(π * t) * (1 - erfE (√(t / π))) := by
  rw [betaInt_eq_betaZ, betaZ_eq_erfE ht]

/-- **The completed function of `U₂` is a multiple of `β`**:
`φ(x) = √(2Nv)/(4πv)·β(2πNvx²)` for `N, v > 0`. -/
theorem phiU_eq_betaZ {N v : ℝ} (hN : 0 < N) (hv : 0 < v) (x : ℝ) :
    QSeries.IndefTwo.phiU N v x = √(2 * N * v) / (4 * π * v) * betaZ (2 * π * N * v * x ^ 2) := by
  have hk : 0 < √(2 * N * v) := Real.sqrt_pos.2 (by positivity)
  rw [betaZ_eq_erfE (by positivity), QSeries.IndefTwo.phiU, QSeries.IndefTwo.erfU, erfE_neg]
  have hs : √(2 * π * N * v * x ^ 2 / π) = √(2 * N * v) * |x| := by
    rw [show 2 * π * N * v * x ^ 2 / π = (2 * N * v) * x ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  have hp : √(π * (2 * π * N * v * x ^ 2)) = π * (√(2 * N * v) * |x|) := by
    rw [show π * (2 * π * N * v * x ^ 2) = (π * (√(2 * N * v) * |x|)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring]
    exact Real.sqrt_sq (by positivity)
  have he : rexp (-(2 * π * N * v * x ^ 2)) = rexp (-2 * π * N * v * x ^ 2) := by
    congr 1; ring
  rw [hs, hp, he]
  have hkk : √(2 * N * v) ^ 2 = 2 * N * v := Real.sq_sqrt (by positivity)
  have key : ∀ y : ℝ, √(2 * N * v) / (4 * π * v) * (2 * (π * (√(2 * N * v) * y))) = N * y := by
    intro y
    rw [show √(2 * N * v) / (4 * π * v) * (2 * (π * (√(2 * N * v) * y))) =
      √(2 * N * v) ^ 2 * y / (2 * v) by field_simp; ring, hkk]
    field_simp
  have e2 : ∀ y E : ℝ, √(2 * N * v) / (4 * π * v) * (2 * rexp (-2 * π * N * v * x ^ 2) -
      2 * (π * (√(2 * N * v) * y)) * (1 - E)) = √(2 * N * v) / (2 * π * v) *
      rexp (-2 * π * N * v * x ^ 2) - (√(2 * N * v) / (4 * π * v) *
        (2 * (π * (√(2 * N * v) * y)))) * (1 - E) := by
    intro y E; field_simp; ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, e2, key, mul_neg (√(2 * N * v)) x, erfE_neg]
    ring
  · simp only [Real.sign_zero, abs_zero, mul_zero, sub_zero, zero_mul]
    field_simp
    ring
  · rw [Real.sign_of_pos hx, abs_of_pos hx, e2, key]
    ring

/-- For `N = 2`: `φ(x) = 8·β(4πvx²)/(16π√v)`. -/
theorem phiU_two_eq_betaZ {v : ℝ} (hv : 0 < v) (x : ℝ) :
    QSeries.IndefTwo.phiU 2 v x = 8 * (betaZ (4 * π * x ^ 2 * v) / (16 * π * √v)) := by
  rw [phiU_eq_betaZ two_pos hv]
  have h4 : √(2 * 2 * v) = 2 * √v := by
    rw [show 2 * 2 * v = 2 ^ 2 * v by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq two_pos.le]
  have hsv : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hsv0 : 0 < √v := Real.sqrt_pos.2 hv
  have hc : 2 * √v / (4 * π * v) = 8 / (16 * π * √v) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (32 * π) * hsv
  rw [h4, show 2 * π * 2 * v * x ^ 2 = 4 * π * x ^ 2 * v by ring, hc]
  ring

end QSeries.ClassNumber
