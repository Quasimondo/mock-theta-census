module

public import QSeries.Modular.EtaDual
public import QSeries.Modular.EtaTransform
public import QSeries.Modular.OddCuspDescent
public import QSeries.AppellLerch.JacobiQuartic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Tactic

/-!
# Weber's functions `𝔣`, `𝔣₁`, `𝔣₂`

For `Im u > 0` and `r = e^{πiu}` (so `r² = e(u)`, `e(z) = e^{2πiz}` is `qOf`):

`𝔣(u) = r^{−1/24}(−r; r²)_∞`,  `𝔣₁(u) = r^{−1/24}(r; r²)_∞`,  `𝔣₂(u) = √2·r^{1/12}(−r²; r²)_∞`

(`weberF`, `weberF1`, `weberF2`; fractional powers of `r` are written with `qOf`). We prove

* `weberF_eq_eta`, `weberF1_eq_eta`, `weberF2_eq_eta`: `𝔣(u) = e^{−πi/24}η((u+1)/2)/η(u)`,
  `𝔣₁(u) = η(u/2)/η(u)`, `𝔣₂(u) = √2·η(2u)/η(u)` (Mathlib's `ModularForm.eta`);
* `weberF_mul_weberF1_mul_weberF2`: `𝔣·𝔣₁·𝔣₂ = √2` (Euler);
* `weberF_pow_eight`: `𝔣⁸ = 𝔣₁⁸ + 𝔣₂⁸` (Jacobi's quartic identity,
  `QSeries.AppellLerch.qPochhammerInf_quartic`), and `weberF1_sub_weberF2_sq`:
  `(𝔣₁⁸ − 𝔣₂⁸)² = 𝔣¹⁶ − 64/𝔣⁸`;
* `weberF_add_one`, `weberF1_add_one`, `weberF2_add_one`: under `u → u + 1`,
  `𝔣 → e^{−πi/24}𝔣₁`, `𝔣₁ → e^{−πi/24}𝔣`, `𝔣₂ → e^{πi/12}𝔣₂`;
* `weberF_neg_inv`, `weberF1_neg_inv`, `weberF2_neg_inv`: under `u → −1/u`, `𝔣 → 𝔣`,
  `𝔣₁ ↔ 𝔣₂` (from the law of `η`, `qPochhammerInf_neg_self_dual`);
* `eta_add_one`: `η(u + 1) = e^{πi/12}η(u)`; `jacobiTheta_eq_eta_mul_weberF_sq`: `θ₃ = η𝔣²`;
* `weberF_cusp_one`, `weberF1_cusp_one`, `weberF2_cusp_one`, `eta_cusp_one`: at the cusp `1`,
  `u = 1 − 1/w`: `𝔣(u) = e^{−πi/24}𝔣₂(w)`, `𝔣₁(u) = e^{−πi/24}𝔣(w)`, `𝔣₂(u) = e^{πi/12}𝔣₁(w)`,
  `η(u) = e^{πi/12}(−iw)^{1/2}η(w)`.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic QSeries.AppellLerch

/-- Weber's `𝔣(u) = r^{−1/24}(−r; r²)_∞`, `r = e^{πiu}`. -/
def weberF (u : ℂ) : ℂ := qOf (-u / 48) * (-qOf (u / 2); qOf u)_∞

/-- Weber's `𝔣₁(u) = r^{−1/24}(r; r²)_∞`, `r = e^{πiu}`. -/
def weberF1 (u : ℂ) : ℂ := qOf (-u / 48) * (qOf (u / 2); qOf u)_∞

/-- Weber's `𝔣₂(u) = √2·r^{1/12}(−r²; r²)_∞`, `r = e^{πiu}`. -/
def weberF2 (u : ℂ) : ℂ := (√2 : ℝ) * qOf (u / 24) * (-qOf u; qOf u)_∞

/-- `e(u/2)² = e(u)`. -/
lemma qOf_half_sq (u : ℂ) : qOf (u / 2) ^ 2 = qOf u := by
  rw [qOf_pow]; congr 1; push_cast; ring

/-- `Im(u/2) > 0` for `Im u > 0`. -/
lemma im_half_pos {u : ℂ} (hu : 0 < u.im) : 0 < (u / 2).im := by
  rw [show u / 2 = u * ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  linarith

/-- `e(1/2) = −1`. -/
lemma qOf_one_half : qOf (1 / 2) = -1 := by
  rw [qOf, show 2 * (π : ℂ) * I * (1 / 2) = π * I by ring, Complex.exp_pi_mul_I]

/-- `e(u + 1) = e(u)`. -/
lemma qOf_add_one_eq (u : ℂ) : qOf (u + 1) = qOf u := by
  rw [qOf_add, show qOf 1 = 1 by rw [qOf, mul_one, Complex.exp_two_pi_mul_I], mul_one]

/-- `(√2)² = 2` in `ℂ`. -/
lemma sqrt_two_sq : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `𝔣·𝔣₁·𝔣₂ = √2`. -/
theorem weberF_mul_weberF1_mul_weberF2 {u : ℂ} (hu : 0 < u.im) :
    weberF u * weberF1 u * weberF2 u = (√2 : ℝ) := by
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have hq := QSeries.Analytic.norm_sq_lt_one hr
  have h1 := qPochhammerInf_mul_neg hq (qOf (u / 2))
  have h2 := qPochhammerInf_neg_mul_odd hq
  have e : qOf (-u / 48) * qOf (-u / 48) * qOf (u / 24) = 1 := by
    rw [← qOf_add, ← qOf_add, show -u / 48 + -u / 48 + u / 24 = 0 by ring, qOf, mul_zero,
      Complex.exp_zero]
  rw [weberF, weberF1, weberF2, ← qOf_half_sq u]
  linear_combination ((√2 : ℝ) : ℂ) * (-qOf (u / 2) ^ 2; qOf (u / 2) ^ 2)_∞ *
    ((qOf (u / 2); qOf (u / 2) ^ 2)_∞ * (-qOf (u / 2); qOf (u / 2) ^ 2)_∞) * e +
    ((√2 : ℝ) : ℂ) * (-qOf (u / 2) ^ 2; qOf (u / 2) ^ 2)_∞ * h1 + ((√2 : ℝ) : ℂ) * h2

/-- `𝔣(u) ≠ 0`. -/
theorem weberF_ne_zero {u : ℂ} (hu : 0 < u.im) : weberF u ≠ 0 := fun h ↦ by
  have := weberF_mul_weberF1_mul_weberF2 hu
  rw [h, zero_mul, zero_mul] at this
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq
  rw [← this] at h2
  norm_num at h2

/-- `𝔣₁(u) ≠ 0`. -/
theorem weberF1_ne_zero {u : ℂ} (hu : 0 < u.im) : weberF1 u ≠ 0 := fun h ↦ by
  have := weberF_mul_weberF1_mul_weberF2 hu
  rw [h, mul_zero, zero_mul] at this
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq
  rw [← this] at h2
  norm_num at h2

/-- `𝔣₂(u) ≠ 0`. -/
theorem weberF2_ne_zero {u : ℂ} (hu : 0 < u.im) : weberF2 u ≠ 0 := fun h ↦ by
  have := weberF_mul_weberF1_mul_weberF2 hu
  rw [h, mul_zero] at this
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := sqrt_two_sq
  rw [← this] at h2
  norm_num at h2

/-- `𝔣⁸ = 𝔣₁⁸ + 𝔣₂⁸`. -/
theorem weberF_pow_eight {u : ℂ} (hu : 0 < u.im) :
    weberF u ^ 8 = weberF1 u ^ 8 + weberF2 u ^ 8 := by
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have h := qPochhammerInf_quartic (qOf_ne_zero (u / 2)) hr
  have e1 : qOf (u / 24) ^ 8 = qOf (-u / 48) ^ 8 * qOf (u / 2) := by
    rw [qOf_pow, qOf_pow, ← qOf_add]; congr 1; push_cast; ring
  have e2 : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  rw [weberF, weberF1, weberF2, ← qOf_half_sq u, mul_pow, mul_pow, mul_pow, mul_pow, e1, e2]
  linear_combination qOf (-u / 48) ^ 8 * h

/-- `(𝔣₁⁸ − 𝔣₂⁸)² = 𝔣¹⁶ − 64/𝔣⁸`. -/
theorem weberF1_sub_weberF2_sq {u : ℂ} (hu : 0 < u.im) :
    (weberF1 u ^ 8 - weberF2 u ^ 8) ^ 2 = weberF u ^ 16 - 64 / weberF u ^ 8 := by
  have h0 := weberF_ne_zero hu
  have h1 := weberF_pow_eight hu
  have h2 := weberF_mul_weberF1_mul_weberF2 hu
  have h3 : (weberF u * weberF1 u * weberF2 u) ^ 8 = 16 := by
    rw [h2, show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  rw [eq_sub_iff_add_eq]
  field_simp
  linear_combination (-(weberF u ^ 8 * (weberF u ^ 8 + weberF1 u ^ 8 + weberF2 u ^ 8))) * h1 -
    4 * h3

/-! ### `u → u + 1` -/

/-- `𝔣(u + 1) = e^{−πi/24}·𝔣₁(u)`. -/
theorem weberF_add_one (u : ℂ) : weberF (u + 1) = cexp (-(π * I / 24)) * weberF1 u := by
  have e1 : qOf ((u + 1) / 2) = -qOf (u / 2) := by
    rw [show (u + 1) / 2 = u / 2 + 1 / 2 by ring, qOf_add, qOf_one_half]; ring
  have e2 : qOf (-(u + 1) / 48) = cexp (-(π * I / 24)) * qOf (-u / 48) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; ring
  rw [weberF, weberF1, e1, e2, qOf_add_one_eq, neg_neg]; ring

/-- `𝔣₁(u + 1) = e^{−πi/24}·𝔣(u)`. -/
theorem weberF1_add_one (u : ℂ) : weberF1 (u + 1) = cexp (-(π * I / 24)) * weberF u := by
  have e1 : qOf ((u + 1) / 2) = -qOf (u / 2) := by
    rw [show (u + 1) / 2 = u / 2 + 1 / 2 by ring, qOf_add, qOf_one_half]; ring
  have e2 : qOf (-(u + 1) / 48) = cexp (-(π * I / 24)) * qOf (-u / 48) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; ring
  rw [weberF, weberF1, e1, e2, qOf_add_one_eq]; ring

/-- `𝔣₂(u + 1) = e^{πi/12}·𝔣₂(u)`. -/
theorem weberF2_add_one (u : ℂ) : weberF2 (u + 1) = cexp (π * I / 12) * weberF2 u := by
  have e2 : qOf ((u + 1) / 24) = cexp (π * I / 12) * qOf (u / 24) := by
    rw [qOf, qOf, ← Complex.exp_add]; congr 1; ring
  rw [weberF2, weberF2, e2, qOf_add_one_eq]; ring

/-- `η(u + 1) = e^{πi/12}·η(u)`. -/
theorem eta_add_one {u : ℂ} (hu : 0 < u.im) :
    ModularForm.eta (u + 1) = cexp (π * I / 12) * ModularForm.eta u := by
  have hu1 : 0 < (u + 1).im := by simpa using hu
  rw [eta_eq_qPochhammerInf hu1, eta_eq_qPochhammerInf hu, qOf_add_one_eq, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; ring

/-! ### The quotients of `η` -/

/-- `𝔣₁(u) = η(u/2)/η(u)`. -/
theorem weberF1_eq_eta {u : ℂ} (hu : 0 < u.im) :
    weberF1 u = ModularForm.eta (u / 2) / ModularForm.eta u := by
  have hu2 := im_half_pos hu
  have hr := norm_qOf_lt_one hu2
  have hJ := QSeries.Analytic.qPochhammerInf_self_ne_zero (norm_qOf_lt_one hu)
  have h := qPochhammerInf_split_sq (qOf (u / 2)) hr
  rw [← sq, qOf_half_sq] at h
  have e : cexp (2 * π * I * (u / 2) / 24) = qOf (-u / 48) * cexp (2 * π * I * u / 24) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  rw [eta_eq_qPochhammerInf hu2, eta_eq_qPochhammerInf hu, h, e, weberF1,
    eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) hJ)]
  ring

/-- `𝔣₂(u) = √2·η(2u)/η(u)`. -/
theorem weberF2_eq_eta {u : ℂ} (hu : 0 < u.im) :
    weberF2 u = (√2 : ℝ) * ModularForm.eta (2 * u) / ModularForm.eta u := by
  have hu2 : 0 < (2 * u).im := by simpa using hu
  have hq := norm_qOf_lt_one hu
  have hJ := QSeries.Analytic.qPochhammerInf_self_ne_zero hq
  have h := qPochhammerInf_mul_neg_sq (qOf u) hq
  have eq2 : qOf (2 * u) = qOf u ^ 2 := by rw [qOf_pow]; norm_num
  have e : cexp (2 * π * I * (2 * u) / 24) = qOf (u / 24) * cexp (2 * π * I * u / 24) := by
    rw [qOf, ← Complex.exp_add]; congr 1; ring
  rw [eta_eq_qPochhammerInf hu2, eta_eq_qPochhammerInf hu, eq2, ← h, e, weberF2,
    eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) hJ)]
  ring

/-- `𝔣(u) = e^{−πi/24}·η((u + 1)/2)/η(u)`. -/
theorem weberF_eq_eta {u : ℂ} (hu : 0 < u.im) :
    weberF u = cexp (-(π * I / 24)) * ModularForm.eta ((u + 1) / 2) / ModularForm.eta u := by
  have hu1 : 0 < (u + 1).im := by simpa using hu
  have h1 := weberF1_eq_eta hu1
  have h2 := eta_add_one hu
  rw [weberF1_add_one, h2] at h1
  have hη := ModularForm.eta_ne_zero (show u ∈ UpperHalfPlane.upperHalfPlaneSet from hu)
  have hc : cexp (-(π * I / 24)) * cexp (-(π * I / 24)) * cexp (π * I / 12) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have hc1 : cexp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
  have hc2 : cexp (-(π * I / 24)) ≠ 0 := Complex.exp_ne_zero _
  rw [eq_div_iff hη]
  rw [eq_div_iff (mul_ne_zero hc1 hη)] at h1
  apply mul_left_cancel₀ (mul_ne_zero hc2 hc1)
  linear_combination h1 - ModularForm.eta ((u + 1) / 2) * hc

/-- `θ₃ = η·𝔣²`, with `θ₃(u) = Σ_{n∈ℤ} e^{πin²u}` (Mathlib's `jacobiTheta`). -/
theorem jacobiTheta_eq_eta_mul_weberF_sq {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta u = ModularForm.eta u * weberF u ^ 2 := by
  have hr0 := qOf_ne_zero (u / 2)
  have hr := norm_qOf_lt_one (im_half_pos hu)
  have h := (hasSum_phi hr0 hr).tsum_eq
  rw [jTheta_sq_neg hr0, qOf_half_sq] at h
  have e : ∀ n : ℤ, qOf (u / 2) ^ n.natAbs ^ 2 = cexp (π * I * (n : ℂ) ^ 2 * u) := fun n ↦ by
    rw [qOf, ← Complex.exp_nat_mul]
    congr 1
    have : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
      rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [this]; ring
  have e1 : cexp (2 * π * I * u / 24) * qOf (-u / 48) ^ 2 = 1 := by
    rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  rw [jacobiTheta, ← tsum_congr e, h, eta_eq_qPochhammerInf hu, weberF]
  linear_combination (-((-qOf (u / 2); qOf u)_∞ ^ 2 * (qOf u; qOf u)_∞)) * e1

/-! ### `u → −1/u` -/

/-- `𝔣₁(−1/u) = 𝔣₂(u)`. -/
theorem weberF1_neg_inv {u : ℂ} (hu : 0 < u.im) : weberF1 (-1 / u) = weberF2 u := by
  have h := qPochhammerInf_neg_self_dual hu
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have e1 : qOf (-(-1 / u) / 48) = qOf (1 / u / 48) := by congr 1; ring
  have e2 : qOf (u / 24) * qOf (-u / 24) = 1 := by
    rw [← qOf_add, show u / 24 + -u / 24 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  rw [weberF1, weberF2, h, e1, ← qOf_half_sq (-1 / u)]
  generalize (qOf (-1 / u / 2); qOf (-1 / u / 2) ^ 2)_∞ = P
  generalize qOf (1 / u / 48) = d
  generalize qOf (u / 24) = a at e2 ⊢
  generalize qOf (-u / 24) = a' at e2 ⊢
  field_simp
  linear_combination (-(d * P)) * e2

/-- `𝔣₂(−1/u) = 𝔣₁(u)`. -/
theorem weberF2_neg_inv {u : ℂ} (hu : 0 < u.im) : weberF2 (-1 / u) = weberF1 u := by
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, zero_im] at hu; exact lt_irrefl _ hu
  have h := weberF1_neg_inv (im_neg_inv_pos hu)
  rw [show -1 / (-1 / u) = u by field_simp] at h
  exact h.symm

/-- `𝔣(−1/u) = 𝔣(u)`. -/
theorem weberF_neg_inv {u : ℂ} (hu : 0 < u.im) : weberF (-1 / u) = weberF u := by
  have hu' := im_neg_inv_pos hu
  have h1 := weberF_mul_weberF1_mul_weberF2 hu
  have h2 := weberF_mul_weberF1_mul_weberF2 hu'
  rw [weberF1_neg_inv hu, weberF2_neg_inv hu] at h2
  apply mul_right_cancel₀ (mul_ne_zero (weberF1_ne_zero hu) (weberF2_ne_zero hu))
  linear_combination h2 - h1

/-! ### The cusp `1`: `u = 1 − 1/w` -/

/-- `𝔣(1 − 1/w) = e^{−πi/24}·𝔣₂(w)`. -/
theorem weberF_cusp_one {w : ℂ} (hw : 0 < w.im) :
    weberF (1 - 1 / w) = cexp (-(π * I / 24)) * weberF2 w := by
  rw [show 1 - 1 / w = -1 / w + 1 by ring, weberF_add_one, weberF1_neg_inv hw]

/-- `𝔣₁(1 − 1/w) = e^{−πi/24}·𝔣(w)`. -/
theorem weberF1_cusp_one {w : ℂ} (hw : 0 < w.im) :
    weberF1 (1 - 1 / w) = cexp (-(π * I / 24)) * weberF w := by
  rw [show 1 - 1 / w = -1 / w + 1 by ring, weberF1_add_one, weberF_neg_inv hw]

/-- `𝔣₂(1 − 1/w) = e^{πi/12}·𝔣₁(w)`. -/
theorem weberF2_cusp_one {w : ℂ} (hw : 0 < w.im) :
    weberF2 (1 - 1 / w) = cexp (π * I / 12) * weberF1 w := by
  rw [show 1 - 1 / w = -1 / w + 1 by ring, weberF2_add_one, weberF2_neg_inv hw]

/-- `η(1 − 1/w) = e^{πi/12}·(−iw)^{1/2}·η(w)`. -/
theorem eta_cusp_one {w : ℂ} (hw : 0 < w.im) :
    ModularForm.eta (1 - 1 / w) =
      cexp (π * I / 12) * ((-I * w) ^ (1 / 2 : ℂ) * ModularForm.eta w) := by
  rw [show 1 - 1 / w = -1 / w + 1 by ring, eta_add_one (im_neg_inv_pos hw), eta_neg_inv hw]

end QSeries.Modular
