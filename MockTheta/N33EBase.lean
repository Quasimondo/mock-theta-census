module

public import MockTheta.N29PropE
public import QSeries.Analytic.GaussLine
public import QSeries.Analytic.QPochhammerExpLower
import Mathlib.Tactic

/-!
# Lemma E of v30 off the real axis: bounds for the product formula on the line `e^{−iδ}ℝ`

For `Im X > 0`, `b = √X`, `0 < δ < π/2 − arg b` and `y = s·e^{−iδ}`:

* for `s ≤ 0` both exponentials `e^{2πby}`, `e^{2πy/b}` have modulus `≤ 1`, so
  `N(y) = (−q^{1/2}e^{2πby}; q)_∞` and `D(y) = (−p·e^{2πy/b}; p²)_∞` are bounded above and below
  by constants depending only on `|q|`, `|p|` (`n33_N_bounds`, `n33_D_bounds`);
* `n33_A X δ r`: `D(y)/N(y)` for `r ≤ 0` and `N(−y)/(K₀e^{πiy²}D(−y))` for `r > 0`, which is
  `1/Φ_b(y)` by the inversion relation wherever `N(y) ≠ 0` (`n33_g_ae`), holomorphic in `X` for
  fixed `r` and bounded on the line, locally uniformly in `X` (`n33_A_local`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N29

/-! ### Square roots on the slit plane -/

lemma n33_b_inv {x : ℂ} (hx : x ∈ slitPlane) : z9_b x⁻¹ = (z9_b x)⁻¹ :=
  inv_cpow x _ (slitPlane_arg_ne_pi hx)

lemma n33_b_ne {x : ℂ} (hx : x ∈ slitPlane) : z9_b x ≠ 0 :=
  MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)

lemma n33_b_sq {x : ℂ} (hx : x ∈ slitPlane) : z9_b x ^ 2 = x :=
  MockTheta.Z7.z7_sqrt_sq (slitPlane_ne_zero hx)

lemma n33_b_re_pos {x : ℂ} (hx : x ∈ slitPlane) : 0 < (z9_b x).re := by
  have hx0 := slitPlane_ne_zero hx
  rw [z9_b, Complex.sqrt, cpow_def_of_ne_zero hx0, exp_re]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  have h1 := neg_pi_lt_arg x
  have h4 : arg x < π := lt_of_le_of_ne (arg_le_pi x) (slitPlane_arg_ne_pi hx)
  have : (log x * 2⁻¹).im = arg x / 2 := by simp [log_im]; ring
  rw [this]; constructor <;> linarith

lemma n33_b_slit {x : ℂ} (hx : x ∈ slitPlane) : z9_b x ∈ slitPlane := Or.inl (n33_b_re_pos hx)

lemma n33_abs_arg_b {x : ℂ} (hx : x ∈ slitPlane) : |arg (z9_b x)| < π / 2 :=
  abs_arg_lt_pi_div_two_iff.2 (Or.inl (n33_b_re_pos hx))

lemma n33_differentiableAt_b {x : ℂ} (hx : x ∈ slitPlane) : DifferentiableAt ℂ z9_b x :=
  differentiableAt_sqrt hx

lemma n33_continuousAt_arg_b {x : ℂ} (hx : x ∈ slitPlane) :
    ContinuousAt (fun x' ↦ arg (z9_b x')) x :=
  (continuousAt_arg (n33_b_slit hx)).comp (n33_differentiableAt_b hx).continuousAt

lemma n33_upper_slit {x : ℂ} (hx : 0 < x.im) : x ∈ slitPlane := Or.inr hx.ne'

lemma n33_lower_slit {x : ℂ} (hx : x.im < 0) : x ∈ slitPlane := Or.inr hx.ne

lemma n33_arg_b_inv {x : ℂ} (hx : x ∈ slitPlane) : arg (z9_b x⁻¹) = -arg (z9_b x) := by
  rw [n33_b_inv hx, arg_inv, if_neg (slitPlane_arg_ne_pi (n33_b_slit hx))]

lemma n33_arg_b_lower {x : ℂ} (hx : x.im < 0) : arg (z9_b x⁻¹) = |arg (z9_b x)| := by
  have hX : 0 < (x⁻¹).im := n29_im_inv_pos hx
  have h := z9_arg_b hX
  rw [n33_arg_b_inv (n33_lower_slit hx)] at h ⊢
  rw [abs_of_neg (by linarith)]

lemma n33_arg_b_upper {x : ℂ} (hx : 0 < x.im) : arg (z9_b x) = |arg (z9_b x)| :=
  (abs_of_pos (z9_arg_b hx).1).symm

/-! ### The direction `e^{−iδ}` against `b` -/

/-- For `b ≠ 0` and `0 < δ < π/2 − |arg b|`: `Re(b·e^{−iδ}) > 0` and `Re(e^{−iδ}/b) > 0`. -/
lemma n33_dir_pos {b : ℂ} (hb : b ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg b|) :
    0 < (b * cexp (-(δ * I))).re ∧ 0 < (cexp (-(δ * I)) / b).re := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hcos : Real.cos (arg b) = b.re / ‖b‖ := cos_arg hb
  have hsin : Real.sin (arg b) = b.im / ‖b‖ := sin_arg b
  obtain ⟨ha1, ha2⟩ := abs_lt.1 (show |arg b| < π / 2 - δ by linarith)
  have h1 : 0 < Real.cos (δ + arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : 0 < Real.cos (δ - arg b) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rw [Real.cos_add, hcos, hsin] at h1
  rw [Real.cos_sub, hcos, hsin] at h2
  have k1 : 0 < Real.cos δ * b.re - Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) - Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re - Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h1; exact (div_pos_iff_of_pos_right hb0).1 h1
  have k2 : 0 < Real.cos δ * b.re + Real.sin δ * b.im := by
    have : Real.cos δ * (b.re / ‖b‖) + Real.sin δ * (b.im / ‖b‖) =
      (Real.cos δ * b.re + Real.sin δ * b.im) / ‖b‖ := by ring
    rw [this] at h2; exact (div_pos_iff_of_pos_right hb0).1 h2
  have he : cexp (-(δ * I)) = (Real.cos δ : ℂ) - Real.sin δ * I := by
    rw [show -((δ : ℂ) * I) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hns : 0 < normSq b := normSq_pos.2 hb
  constructor
  · rw [he]; simp only [mul_re, sub_re, sub_im, ofReal_re, ofReal_im, mul_im, I_re, I_im]
    nlinarith
  · rw [he, div_re]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    have : (Real.cos δ - (Real.sin δ * 0 - 0 * 1)) * b.re / normSq b +
        (0 - (Real.sin δ * 1 + 0 * 0)) * b.im / normSq b =
        (Real.cos δ * b.re - Real.sin δ * b.im) / normSq b := by ring
    rw [this]; exact div_pos k1 hns

/-! ### Moduli of the arguments of the products on the half line `s ≤ 0` -/

lemma n33_norm_aN_le {X : ℂ} (hX : 0 < X.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ} (hs : s ≤ 0) :
    ‖z9_aN X (s * cexp (-(δ * I)))‖ ≤ Real.exp (-(π * X.im)) := by
  have hb := z9_b_ne_zero hX
  have hd := (n33_dir_pos hb hδ (by rwa [← n33_arg_b_upper hX])).1
  rw [z9_aN, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp]
  have e1 : (π * I * X).re = -(π * X.im) := by simp [mul_re]
  have e2 : (2 * π * z9_b X * (s * cexp (-(δ * I)))).re =
      2 * π * s * (z9_b X * cexp (-(δ * I))).re := by
    rw [show 2 * π * z9_b X * (s * cexp (-(δ * I))) =
      ((2 * π * s : ℝ) : ℂ) * (z9_b X * cexp (-(δ * I))) by push_cast; ring, re_ofReal_mul]
  rw [e1, e2, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : 2 * π * s * (z9_b X * cexp (-(δ * I))).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hd.le
  linarith

lemma n33_norm_aD_le {X : ℂ} (hX : 0 < X.im) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg (z9_b X)) {s : ℝ} (hs : s ≤ 0) :
    ‖z9_aD X (s * cexp (-(δ * I)))‖ ≤ Real.exp (-(z9_lam X / 2)) := by
  have hb := z9_b_ne_zero hX
  have hd := (n33_dir_pos hb hδ (by rwa [← n33_arg_b_upper hX])).2
  rw [z9_aD, norm_mul, norm_neg, Complex.norm_exp, Complex.norm_exp]
  have e1 : (-(π * I / X)).re = -(z9_lam X / 2) := by
    rw [z9_lam, neg_re, div_re]; simp [mul_re, mul_im]; ring
  have e2 : (2 * π * (s * cexp (-(δ * I))) / z9_b X).re =
      2 * π * s * (cexp (-(δ * I)) / z9_b X).re := by
    rw [show 2 * π * (s * cexp (-(δ * I))) / z9_b X =
      ((2 * π * s : ℝ) : ℂ) * (cexp (-(δ * I)) / z9_b X) by push_cast; ring, re_ofReal_mul]
  rw [e1, e2, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have : 2 * π * s * (cexp (-(δ * I)) / z9_b X).re ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [Real.pi_pos]) hd.le
  linarith

end MockTheta.N33
