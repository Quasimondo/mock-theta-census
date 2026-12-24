module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Zwegers' error function `E`

Zwegers (thesis, §2.1) uses `E(z) = 2∫₀^z e^{−πu²} du`, i.e. `E(x) = erf(√π x)`. The error
function is not in Mathlib; here `E` is defined on `ℝ` directly by the integral, and

* `erfE_neg`: `E` is odd;
* `hasDerivAt_erfE`: `E′(x) = 2e^{−πx²}`; `erfE_strictMono`;
* `tendsto_erfE_atTop`, `tendsto_erfE_atBot`: `E(x) → ±1` as `x → ±∞`;
* `abs_erfE_sub_sign_le`: `|E(x) − sgn x| ≤ e^{−πx²}` for all `x`; `abs_erfE_le_one`.
-/

@[expose] public section

noncomputable section

open Real Filter Topology MeasureTheory

namespace QSeries.Indefinite

/-- Zwegers' error function `E(x) = 2∫₀^x e^{−πu²} du`. -/
def erfE (x : ℝ) : ℝ := 2 * ∫ u in (0 : ℝ)..x, rexp (-π * u ^ 2)

lemma continuous_gaussPi : Continuous fun u : ℝ ↦ rexp (-π * u ^ 2) := by fun_prop

@[simp] lemma erfE_zero : erfE 0 = 0 := by simp [erfE]

lemma erfE_neg (x : ℝ) : erfE (-x) = -erfE x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) (fun u : ℝ ↦ rexp (-π * u ^ 2))
  simp only [neg_sq, neg_zero] at h
  rw [erfE, erfE, intervalIntegral.integral_symm (-x) 0, ← h]
  ring

lemma hasDerivAt_erfE (x : ℝ) : HasDerivAt erfE (2 * rexp (-π * x ^ 2)) x :=
  ((continuous_gaussPi.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul 2

lemma erfE_strictMono : StrictMono erfE :=
  strictMono_of_hasDerivAt_pos hasDerivAt_erfE fun x ↦ by positivity

lemma tendsto_erfE_atTop : Tendsto erfE atTop (𝓝 1) := by
  have hi : IntegrableOn (fun u : ℝ ↦ rexp (-π * u ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq pi_pos).integrableOn
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul 2
  rw [integral_gaussian_Ioi, div_self pi_ne_zero, sqrt_one, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    at h
  exact h

lemma tendsto_erfE_atBot : Tendsto erfE atBot (𝓝 (-1)) := by
  have h := tendsto_erfE_atTop.neg.comp tendsto_neg_atBot_atTop
  refine h.congr fun x ↦ ?_
  simp [erfE_neg]

lemma erfE_le_one (x : ℝ) : erfE x ≤ 1 :=
  erfE_strictMono.monotone.ge_of_tendsto tendsto_erfE_atTop x

lemma erfE_lt_one (x : ℝ) : erfE x < 1 :=
  (erfE_strictMono (lt_add_one x)).trans_le (erfE_le_one _)

lemma neg_one_lt_erfE (x : ℝ) : -1 < erfE x := by
  have := erfE_lt_one (-x); rw [erfE_neg] at this; linarith

lemma abs_erfE_le_one (x : ℝ) : |erfE x| ≤ 1 :=
  abs_le.2 ⟨(neg_one_lt_erfE x).le, erfE_le_one x⟩

/-- `E(T) − E(x) ≤ e^{−πx²}` for `0 ≤ x ≤ T`. -/
lemma erfE_sub_le {x T : ℝ} (hx : 0 ≤ x) (hT : x ≤ T) :
    erfE T - erfE x ≤ rexp (-π * x ^ 2) := by
  have hi := fun a b ↦ continuous_gaussPi.intervalIntegrable (μ := volume) a b
  have e1 : erfE T - erfE x = 2 * ∫ s in (0 : ℝ)..(T - x), rexp (-π * (x + s) ^ 2) := by
    rw [intervalIntegral.integral_comp_add_left (fun u ↦ rexp (-π * u ^ 2)) x, erfE, erfE,
      add_zero, add_sub_cancel, ← mul_sub, intervalIntegral.integral_interval_sub_left (hi _ _)
      (hi _ _)]
  have e2 : ∫ s in (0 : ℝ)..(T - x), rexp (-π * (x + s) ^ 2) ≤
      ∫ s in (0 : ℝ)..(T - x), rexp (-π * x ^ 2) * rexp (-π * s ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_gaussPi.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul continuous_gaussPi).intervalIntegrable _ _) fun s hs ↦ ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : 0 ≤ x * s := mul_nonneg hx hs.1
    nlinarith [pi_pos]
  rw [intervalIntegral.integral_const_mul] at e2
  have e3 := erfE_le_one (T - x)
  rw [erfE] at e3
  have := exp_pos (-π * x ^ 2)
  nlinarith

/-- `1 − E(x) ≤ e^{−πx²}` for `x ≥ 0`. -/
lemma one_sub_erfE_le {x : ℝ} (hx : 0 ≤ x) : 1 - erfE x ≤ rexp (-π * x ^ 2) := by
  refine le_of_tendsto (tendsto_erfE_atTop.sub_const (erfE x)) ?_
  filter_upwards [eventually_ge_atTop x] with T hT using erfE_sub_le hx hT

/-- `|E(x) − sgn x| ≤ e^{−πx²}` for all real `x`. -/
theorem abs_erfE_sub_sign_le (x : ℝ) : |erfE x - Real.sign x| ≤ rexp (-π * x ^ 2) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Real.sign_of_neg h]
    have := one_sub_erfE_le (neg_nonneg.2 h.le)
    rw [erfE_neg, neg_sq] at this
    rw [abs_of_nonneg (by linarith [neg_one_lt_erfE x])]
    linarith
  · subst h; simp [Real.sign_zero]
  · rw [Real.sign_of_pos h, abs_of_nonpos (by linarith [erfE_le_one x])]
    linarith [one_sub_erfE_le h.le]

end QSeries.Indefinite
