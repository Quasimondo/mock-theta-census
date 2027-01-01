module

public import MockTheta.N21Defs
public import QSeries.Modular.RogersRamanujanTheta
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# v24, Proposition M, Step 4: the `η`-identity and the prefactor `P`

For `Im x > 0`, `q = e(x)`, `p = e(−1/(2x))`:

* `n21_m_euler_prod` (Euler): `(−q; q)_∞·(q; q²)_∞ = 1`;
* `n21_m_odd_prod_eta`: `(q; q²)_∞·η(2x) = e(x/24)·η(x)`;
* `n21_m_eta`: `(q; q²)_∞·(p; p²)_∞ = √2·q^{1/24}·p^{1/24}`, from `η(−1/τ) = (−iτ)^{1/2}η(τ)`
  at `τ = x` and `τ = 2x`;
* `n21_m_P`: `P = 2^{−1/2}·q^{−1/6}·p^{−1/24}/b`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular QSeries.Analytic

/-- **Euler**: `(−q; q)_∞·(q; q²)_∞ = 1`. -/
lemma n21_m_euler_prod {q : ℂ} (hq : ‖q‖ < 1) : (-q; q)_∞ * (q; q ^ 2)_∞ = 1 := by
  have h1 := qPochhammerInf_mul_neg_sq q hq
  have h2 := qPochhammerInf_split_sq q hq
  rw [h2, ← sq] at h1
  have h3 : (q ^ 2; q ^ 2)_∞ ≠ 0 := qPochhammerInf_self_ne_zero (norm_sq_lt_one hq)
  exact mul_right_cancel₀ h3 (by linear_combination h1)

/-- `(q; q²)_∞·η(2w) = e(w/24)·η(w)`, `q = e(w)`. -/
lemma n21_m_odd_prod_eta {w : ℂ} (hw : 0 < w.im) :
    (qOf w; qOf w ^ 2)_∞ * ModularForm.eta (2 * w) = qOf (w / 24) * ModularForm.eta w := by
  have hq := norm_qOf_lt_one hw
  have h2w : 0 < (2 * w).im := by rw [show (2 * w).im = 2 * w.im by simp]; positivity
  have hs := qPochhammerInf_split_sq (qOf w) hq
  have e2 : qOf (2 * w) = qOf w ^ 2 := by rw [qOf_pow]; norm_num
  have e3 : cexp (2 * π * I * (2 * w) / 24) = qOf (w / 24) * cexp (2 * π * I * w / 24) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  rw [eta_eq_qPochhammerInf h2w, eta_eq_qPochhammerInf hw, e2, hs, ← sq, e3]
  ring

lemma n21_m_sqrt_two_mul {x : ℂ} :
    (-I * (2 * x)) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) * (-I * x) ^ (1 / 2 : ℂ) := by
  have h2 : ((2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
  rw [show -I * (2 * x) = ((2 : ℝ) : ℂ) * (-I * x) by push_cast; ring, Complex.mul_cpow, h2]
  rw [Complex.arg_ofReal_of_nonneg (by norm_num), zero_add]
  exact Complex.arg_mem_Ioc _

/-- **The `η`-identity** of v24 (Step 4): `(q; q²)_∞·(p; p²)_∞ = √2·q^{1/24}·p^{1/24}`. -/
theorem n21_m_eta {x : ℂ} (hx : 0 < x.im) :
    (qOf x; qOf x ^ 2)_∞ * (n21_p x; n21_p x ^ 2)_∞ =
      ((√2 : ℝ) : ℂ) * qOf (x / 24) * qOf (-1 / (48 * x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have h2x : 0 < (2 * x).im := by rw [show (2 * x).im = 2 * x.im by simp]; positivity
  have hx' := im_neg_one_div_pos hx
  have hw : 0 < (-1 / x / 2).im := by rw [Complex.div_ofNat_im]; positivity
  have h1 := n21_m_odd_prod_eta hx
  have h2 := n21_m_odd_prod_eta hw
  have ea : ModularForm.eta (-1 / x / 2) =
      ((√2 : ℝ) : ℂ) * (-I * x) ^ (1 / 2 : ℂ) * ModularForm.eta (2 * x) := by
    rw [show -1 / x / 2 = -1 / (2 * x) by field_simp, eta_neg_inv h2x, n21_m_sqrt_two_mul]
  rw [show 2 * (-1 / x / 2) = -1 / x by field_simp, eta_neg_inv hx, ea,
    show -1 / x / 2 / 24 = -1 / (48 * x) by field_simp; norm_num] at h2
  have hη1 := ModularForm.eta_ne_zero hx
  have hη2 := ModularForm.eta_ne_zero h2x
  have hs : (-I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    have h := ModularForm.eta_ne_zero hx'
    rw [eta_neg_inv hx] at h
    exact left_ne_zero_of_mul h
  rw [n21_p]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hs hη1) hη2) ?_
  linear_combination ((qOf (-1 / x / 2); qOf (-1 / x / 2) ^ 2)_∞ * (-I * x) ^ (1 / 2 : ℂ) *
    ModularForm.eta x) * h1 + (qOf (x / 24) * ModularForm.eta x) * h2

/-- **The prefactor** `P = 2^{−1/2}·q^{−1/6}·p^{−1/24}/b` (v24 §2). -/
theorem n21_m_P {x : ℂ} (hx : 0 < x.im) :
    n21_P x = qOf (-x / 6) * qOf (1 / (48 * x)) / (((√2 : ℝ) : ℂ) * z9_b x) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hη := n21_m_eta hx
  have hE := n21_m_euler_prod (norm_qOf_lt_one hx)
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hPP : (qOf x; qOf x ^ 2)_∞ * (n21_p x; n21_p x ^ 2)_∞ ≠ 0 := by
    rw [hη]; exact mul_ne_zero (mul_ne_zero h2 (qOf_ne_zero _)) (qOf_ne_zero _)
  have hP := left_ne_zero_of_mul hPP
  have hPp := right_ne_zero_of_mul hPP
  have k1 : qOf (-x / 6) * qOf (x / 8) * qOf (x / 24) = 1 := by
    rw [← qOf_add, ← qOf_add, qOf, ← Complex.exp_zero]; congr 1; ring
  have k2 : qOf (1 / (48 * x)) * qOf (-1 / (48 * x)) = 1 := by
    rw [← qOf_add, qOf, ← Complex.exp_zero]; congr 1; ring
  rw [n21_P]
  rcases eq_or_ne (z9_b x) 0 with hb | hb
  · simp [hb]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hb (qOf_ne_zero _)) hPp) (mul_ne_zero h2 hb)]
  refine mul_right_cancel₀ hP ?_
  linear_combination (((√2 : ℝ) : ℂ) * z9_b x) * hE -
    (qOf (-x / 6) * qOf (1 / (48 * x)) * z9_b x * qOf (x / 8)) * hη -
    ((√2 : ℝ) : ℂ) * z9_b x * qOf (1 / (48 * x)) * qOf (-1 / (48 * x)) * k1 -
    ((√2 : ℝ) : ℂ) * z9_b x * k2

end MockTheta.N21
