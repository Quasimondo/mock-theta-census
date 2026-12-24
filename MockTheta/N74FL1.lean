module

public import MockTheta.N74FV
import Mathlib.Tactic

/-!
# v118 Theorem 122: the condition (L1) on the contour

Notation of `MockTheta.N74FV`. For `x = |x|(a + ib)` with `0 < b ≤ a/2` (`0 < arg x ≤ arctan ½`),
`ζ = b + ia` is `|t|/t` (`t = −2πix`), and `Re(Zζ) = cos ε·(−Im Z + τ·Re Z)`, `τ = tan ε`.
The contour of Laplace's method (a variant of Step 3 of the text): the line `w* + s`, `s ≤ 2`,
followed by the ray `w* + 2 + (s − 2)(a + ib)`, `s ≥ 2` (the direction of `x`), on which `V₊` is
used.

* `n74_f_V1_line`: on the line, `V′(w* + r) = log(cosh(r/2) + i√3·sinh(r/2))`;
* `n74_f_L1_line`: `Re((V(w* + r) − V(w*))ζ) ≤ −min(r², |r|)/22` for `r ≤ 2`;
* `n74_f_L1_ray`: `Re((V₊(w* + 2 + u(a + ib)) − V(w*))ζ) ≤ −(2 + u)/22` for `u ≥ 0`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N47 MockTheta.N49 QSeries.Analytic

/-- Comparison of increments by derivatives. -/
lemma n74_f_sub_le_of_deriv {φ ψ φ' ψ' : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hφ : ∀ s ∈ Icc p q, HasDerivAt φ (φ' s) s) (hψ : ∀ s ∈ Icc p q, HasDerivAt ψ (ψ' s) s)
    (h : ∀ s ∈ Ioo p q, φ' s ≤ ψ' s) : φ q - φ p ≤ ψ q - ψ p := by
  have hd : ∀ s ∈ Icc p q, HasDerivAt (fun s ↦ φ s - ψ s) (φ' s - ψ' s) s :=
    fun s hs ↦ (hφ s hs).sub (hψ s hs)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc p q) (f := fun s ↦ φ s - ψ s)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hd s (Ioo_subset_Icc_self hs)).deriv]; linarith [h s hs])
  have := ha ⟨le_refl p, hpq⟩ ⟨hpq, le_refl q⟩ hpq
  simp only at this
  linarith

/-! ### `V′` on the line `Im w = 2π/3` -/

/-- `z(r) = cosh(r/2) + i√3·sinh(r/2)`. -/
def n74_f_z (r : ℝ) : ℂ := (Real.cosh (r / 2) : ℂ) + (√3 * Real.sinh (r / 2) : ℝ) * I

lemma n74_f_z_re (r : ℝ) : (n74_f_z r).re = Real.cosh (r / 2) := by
  simp only [n74_f_z, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero]

lemma n74_f_z_im (r : ℝ) : (n74_f_z r).im = √3 * Real.sinh (r / 2) := by
  simp only [n74_f_z, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one,
    zero_add, add_zero]

lemma n74_f_z_norm_sq (r : ℝ) : ‖n74_f_z r‖ ^ 2 = 1 + 4 * Real.sinh (r / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, n74_f_z_re, n74_f_z_im]
  have h := Real.cosh_sq (r / 2)
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma n74_f_z_norm (r : ℝ) : ‖n74_f_z r‖ = √(1 + 4 * Real.sinh (r / 2) ^ 2) := by
  rw [← n74_f_z_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma n74_f_one_le_z_norm (r : ℝ) : 1 ≤ ‖n74_f_z r‖ := by
  rw [n74_f_z_norm]
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinh (r / 2))])

lemma n74_f_exp_V1_line (r : ℝ) : cexp (n74_f_V1 (n74_f_ws + r)) = n74_f_z r := by
  set w := n74_f_ws + r
  have hw : |w.im| < π := by
    simp only [w, add_im, ofReal_im, add_zero, n74_f_ws_im]
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hne : 1 + cexp w ≠ 0 := slitPlane_ne_zero (one_add_exp_mem_slitPlane hw)
  rw [n74_f_V1, Complex.exp_add, Complex.exp_log hne, mul_add, mul_one, ← Complex.exp_add,
    show -(w / 2) + w = w / 2 by ring]
  have e1 : w / 2 = (r / 2 : ℝ) + (π / 3 : ℝ) * I := by
    simp only [w, n74_f_ws]; push_cast; ring
  have e2 : -(w / 2) = (-(r / 2) : ℝ) + (-(π / 3) : ℝ) * I := by
    rw [e1]; push_cast; ring
  rw [e2, e1, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three, n74_f_z, Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

/-- `V′(w* + r) = log(cosh(r/2) + i√3·sinh(r/2))`. -/
lemma n74_f_V1_line (r : ℝ) : n74_f_V1 (n74_f_ws + r) = Complex.log (n74_f_z r) := by
  have hz0 : n74_f_z r ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    rw [n74_f_z_re, zero_re] at this; linarith [Real.cosh_pos (r / 2)]
  have h := n74_f_exp_V1_line r
  rw [← Complex.exp_log hz0, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨n, hn⟩ := h
  have him := congrArg Complex.im hn
  have hpi := Real.pi_pos
  simp only [n74_f_V1, add_im, neg_im, div_ofNat_im, log_im, ofReal_im, add_zero,
    n74_f_ws_im, mul_im, intCast_re, intCast_im, zero_mul, mul_re, ofReal_re, I_re, I_im,
    re_ofNat, im_ofNat, mul_zero, sub_zero, mul_one] at him
  have h1 := Complex.neg_pi_lt_arg (1 + cexp (n74_f_ws + r))
  have h2 := Complex.arg_le_pi (1 + cexp (n74_f_ws + r))
  have h3 := Complex.abs_arg_lt_pi_div_two_iff.2
    (Or.inl (show 0 < (n74_f_z r).re by rw [n74_f_z_re]; exact Real.cosh_pos _))
  rw [abs_lt] at h3
  have hn0 : n = 0 := by
    have a1 : (n : ℝ) * (2 * π) < 2 * π := by nlinarith
    have a2 : -(2 * π) < (n : ℝ) * (2 * π) := by nlinarith
    have b1 : (n : ℝ) < 1 := by nlinarith
    have b2 : -1 < (n : ℝ) := by nlinarith
    have : n < 1 := by exact_mod_cast b1
    have : -1 < n := by exact_mod_cast b2
    omega
  rw [hn, hn0]; simp

/-! ### Bounds for `log z` -/

lemma n74_f_two_log_le (s : ℝ) (hs : 1 ≤ s) : 2 * Real.log s ≤ s - 1 / s := by
  have key := n74_f_sub_le_of_deriv (p := 1) (q := s) hs
    (φ := fun y ↦ 2 * Real.log y - (y - 1 / y)) (ψ := fun _ ↦ 0) (ψ' := fun _ ↦ 0)
    (φ' := fun y ↦ -(1 - 1 / y) ^ 2) (fun y hy ↦ ?_) (fun _ _ ↦ hasDerivAt_const _ _) ?_
  · simp only [Real.log_one, div_one, sub_self, mul_zero, sub_zero] at key
    linarith
  · have hy0 : y ≠ 0 := by linarith [hy.1]
    have := ((Real.hasDerivAt_log hy0).const_mul 2).sub ((hasDerivAt_id y).sub
      ((hasDerivAt_inv hy0).const_mul 1))
    convert this using 1
    · funext z; simp only [one_mul, one_div, Pi.sub_apply, id]
    · field_simp; ring
  · intro y _; nlinarith [sq_nonneg (1 - 1 / y)]

lemma n74_f_z_ne (r : ℝ) : n74_f_z r ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  rw [n74_f_z_re, zero_re] at this; linarith [Real.cosh_pos (r / 2)]

lemma n74_f_re_V1_line (r : ℝ) :
    (n74_f_V1 (n74_f_ws + r)).re = Real.log ‖n74_f_z r‖ := by
  rw [n74_f_V1_line, Complex.log_re]

lemma n74_f_re_V1_nonneg (r : ℝ) : 0 ≤ (n74_f_V1 (n74_f_ws + r)).re := by
  rw [n74_f_re_V1_line]; exact Real.log_nonneg (n74_f_one_le_z_norm r)

lemma n74_f_re_V1_le (r : ℝ) :
    (n74_f_V1 (n74_f_ws + r)).re ≤ 2 * Real.sinh (r / 2) ^ 2 / ‖n74_f_z r‖ := by
  rw [n74_f_re_V1_line]
  have h1 := n74_f_one_le_z_norm r
  have h := n74_f_two_log_le _ h1
  have hsq := n74_f_z_norm_sq r
  have e : ‖n74_f_z r‖ - 1 / ‖n74_f_z r‖ = 4 * Real.sinh (r / 2) ^ 2 / ‖n74_f_z r‖ := by
    field_simp; linarith
  rw [e] at h
  have : 2 * Real.sinh (r / 2) ^ 2 / ‖n74_f_z r‖ =
      (4 * Real.sinh (r / 2) ^ 2 / ‖n74_f_z r‖) / 2 := by
    ring
  linarith

lemma n74_f_im_V1_ge {r : ℝ} (hr : 0 ≤ r) :
    √3 * Real.sinh (r / 2) / ‖n74_f_z r‖ ≤ (n74_f_V1 (n74_f_ws + r)).im := by
  rw [n74_f_V1_line, Complex.log_im, ← n74_f_z_im, ← Complex.sin_arg]
  refine Real.sin_le (Complex.arg_nonneg_iff.2 ?_)
  rw [n74_f_z_im]
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.sinh_nonneg_iff.2 (by linarith))

lemma n74_f_im_V1_le {r : ℝ} (hr : r ≤ 0) :
    (n74_f_V1 (n74_f_ws + r)).im ≤ √3 * Real.sinh (r / 2) / ‖n74_f_z r‖ := by
  rw [n74_f_V1_line, Complex.log_im, ← n74_f_z_im, ← Complex.sin_arg]
  rcases le_or_gt (arg (n74_f_z r)) 0 with h | h
  · rcases h.lt_or_eq with h | h
    · exact (Real.lt_sin h).le
    · rw [h, Real.sin_zero]
  · exfalso
    have h3 := Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (show 0 < (n74_f_z r).re by rw [n74_f_z_re]; exact Real.cosh_pos _))
    rw [abs_lt] at h3
    have hs := Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])
    rw [Complex.sin_arg, n74_f_z_im] at hs
    have : Real.sinh (r / 2) ≤ 0 := Real.sinh_nonpos_iff.2 (by linarith)
    have : √3 * Real.sinh (r / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) this
    have : √3 * Real.sinh (r / 2) / ‖n74_f_z r‖ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg this (norm_nonneg _)
    linarith

/-! ### The height on the line -/

/-- `φ(r) = Re((V(w* + r) − V(w*))·ζ)`, `ζ = b + ia`. -/
def n74_f_phiL (a b r : ℝ) : ℝ :=
  ((n74_f_V (n74_f_ws + r) - n74_f_V n74_f_ws) * ((b : ℂ) + a * I)).re

lemma n74_f_strip_line (r : ℂ) (hr : r.im = 0) : |(n74_f_ws + r).im| < π := by
  rw [add_im, hr, add_zero, n74_f_ws_im, abs_of_pos (by positivity)]; linarith [Real.pi_pos]

lemma n74_f_hasDerivAt_phiL (a b r : ℝ) :
    HasDerivAt (n74_f_phiL a b)
      (b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im) r := by
  have h := ((n74_f_hasDerivAt_V (n74_f_strip_line r (ofReal_im r))).comp (r : ℂ)
    ((hasDerivAt_id (r : ℂ)).const_add n74_f_ws)).sub_const (n74_f_V n74_f_ws)
    |>.mul_const ((b : ℂ) + a * I)
  have h2 := h.real_of_complex
  refine HasDerivAt.congr_deriv (f := n74_f_phiL a b) h2 ?_
  simp only [mul_one, mul_re, add_re, ofReal_re, mul_im, I_re, I_im, ofReal_im, add_im]
  ring

lemma n74_f_sqrt3 : 1.732 ≤ √3 ∧ √3 ≤ 1.7321 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma n74_f_sinh_one_le : Real.sinh 1 ≤ 1.1753 := by
  rw [Real.sinh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have h3 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [h3]
  have : (2.7182818283 : ℝ)⁻¹ ≥ (Real.exp 1)⁻¹ := by
    rw [ge_iff_le]; exact inv_anti₀ (by norm_num) h2.le
  have : (0.3678 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; linarith
  linarith

/-- On `r ≤ 0`: `φ′(r) ≥ ½·min(|r|, 1)`. -/
lemma n74_f_dphiL_left {a b r : ℝ} (ha : 0.89 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    min (-r) 1 / 2 ≤
      b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im := by
  have h1 := n74_f_re_V1_nonneg r
  have h2 := n74_f_im_V1_le hr
  set u := -Real.sinh (r / 2) with hu
  have hu0 : -r / 2 ≤ u := by
    have := Real.self_le_sinh_iff.2 (show 0 ≤ -(r / 2) by linarith)
    rw [Real.sinh_neg] at this; rw [hu]; linarith
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  set m := min (-r) 1 / 2
  have hm1 : m ≤ u := by have := min_le_left (-r) 1; simp only [m]; linarith
  have hm2 : m ≤ 1 / 2 := by have := min_le_right (-r) 1; simp only [m]; linarith
  have hm0 : 0 ≤ m := by
    have := le_min (by linarith : (0 : ℝ) ≤ -r) zero_le_one
    simp only [m]; linarith
  have hsq : Real.sinh (r / 2) ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hsq] at hz
  -- `m·Z ≤ a√3·u`
  have key : m * Z ≤ a * √3 * u := by
    have hs := n74_f_sqrt3
    have hmz : (m * Z) ^ 2 ≤ 2 * u ^ 2 := by
      rw [mul_pow, hz]
      rcases le_or_gt u (1 / 2) with h | h
      · have : m ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hm0 hm1 2
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
        have := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 1 + 4 * u ^ 2)
        nlinarith
      · have : m ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith
    have hpos : 0 ≤ a * √3 * u := by
      have : 0 ≤ u := by linarith
      positivity
    have : 2 * u ^ 2 ≤ (a * √3 * u) ^ 2 := by
      have ha2 : (0.89 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
      have := mul_le_mul_of_nonneg_right ha2 (sq_nonneg u)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg u]
    exact (pow_le_pow_iff_left₀ (by positivity) hpos two_ne_zero).1 (hmz.trans this)
  have hZ0 : 0 < Z := by linarith
  have e : √3 * Real.sinh (r / 2) / Z = -(√3 * u) / Z := by rw [hu]; ring
  rw [e] at h2
  have : m ≤ a * (√3 * u / Z) := by
    rw [mul_div_assoc', le_div_iff₀ hZ0]; linarith
  have hb' : 0 ≤ b * (n74_f_V1 (n74_f_ws + r)).re := mul_nonneg hb h1
  have : a * (n74_f_V1 (n74_f_ws + r)).im ≤ -(a * (√3 * u / Z)) := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ a)
    rw [neg_div] at this; linarith
  linarith

/-- On `0 ≤ r ≤ 2`: `φ′(r) ≤ −r/11`. -/
lemma n74_f_dphiL_right {a b r : ℝ} (ha : 0.89 ≤ a) (hba : b ≤ a / 2)
    (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im ≤ -(r / 11) := by
  have h1 := n74_f_re_V1_nonneg r
  have h1' := n74_f_re_V1_le r
  have h2 := n74_f_im_V1_ge hr0
  set u := Real.sinh (r / 2) with hu
  have hu0 : r / 2 ≤ u := Real.self_le_sinh_iff.2 (by linarith)
  have hu1 : u ≤ 1.1753 := (Real.sinh_le_sinh.2 (by linarith)).trans n74_f_sinh_one_le
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hZ0 : 0 < Z := by linarith
  have hZ : Z ≤ 2.56 := by
    refine (pow_le_pow_iff_left₀ hZ0.le (by norm_num) two_ne_zero).1 ?_
    rw [hz]; nlinarith
  have hs := n74_f_sqrt3
  have hre : b * (n74_f_V1 (n74_f_ws + r)).re ≤ a * u ^ 2 / Z := by
    calc b * (n74_f_V1 (n74_f_ws + r)).re ≤ a / 2 * (n74_f_V1 (n74_f_ws + r)).re :=
          mul_le_mul_of_nonneg_right hba h1
      _ ≤ a / 2 * (2 * u ^ 2 / Z) := mul_le_mul_of_nonneg_left h1' (by linarith)
      _ = a * u ^ 2 / Z := by ring
  have him : a * (√3 * u / Z) ≤ a * (n74_f_V1 (n74_f_ws + r)).im :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have key : r * Z / 11 ≤ a * u * (√3 - u) := by
    have e1 : r * Z / 11 ≤ 2 * u * 2.56 / 11 := by
      have := mul_le_mul (by linarith : r ≤ 2 * u) hZ hZ0.le (by linarith)
      linarith
    have h3 : 0.5567 ≤ √3 - u := by linarith [hs.1]
    have e2 : 0.495 ≤ a * (√3 - u) := by nlinarith
    nlinarith
  have e : a * u ^ 2 / Z - a * (√3 * u / Z) = -(a * u * (√3 - u)) / Z := by ring
  have : -(a * u * (√3 - u)) / Z ≤ -(r / 11) := by
    rw [div_le_iff₀ hZ0]; linarith
  linarith

lemma n74_f_phiL_zero (a b : ℝ) : n74_f_phiL a b 0 = 0 := by
  simp [n74_f_phiL]

/-- **(L1) on the line**: `Re((V(w* + r) − V(w*))ζ) ≤ −min(r², |r|)/22` for `r ≤ 2`. -/
theorem n74_f_L1_line {a b r : ℝ} (ha : 0.89 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a / 2) (hr : r ≤ 2) :
    n74_f_phiL a b r ≤ -(min (r ^ 2) |r| / 22) := by
  have hd := n74_f_hasDerivAt_phiL a b
  have hm := min_le_left (r ^ 2) |r|
  have hm' := min_le_right (r ^ 2) |r|
  rcases le_or_gt 0 r with h0 | h0
  · have := n74_f_sub_le_of_deriv (p := 0) (q := r) h0 (fun s _ ↦ hd s)
      (ψ := fun s ↦ -(s ^ 2 / 22)) (ψ' := fun s ↦ -(s / 11))
      (fun s _ ↦ by convert ((hasDerivAt_pow 2 s).div_const 22).neg using 1; push_cast; ring)
      (fun s hs ↦ n74_f_dphiL_right ha hba hs.1.le (by linarith [hs.2]))
    rw [n74_f_phiL_zero] at this
    have : min (r ^ 2) |r| ≤ r ^ 2 := hm
    linarith
  · have hleft : ∀ q, -1 ≤ q → q ≤ 0 → n74_f_phiL a b q ≤ -(q ^ 2 / 4) := fun q hq1 hq0 ↦ by
      have := n74_f_sub_le_of_deriv (p := q) (q := 0) hq0 (φ := fun s ↦ -(s ^ 2 / 4))
        (φ' := fun s ↦ -(s / 2))
        (fun s _ ↦ by convert ((hasDerivAt_pow 2 s).div_const 4).neg using 1; push_cast; ring)
        (fun s _ ↦ hd s) (fun s hs ↦ by
          have := n74_f_dphiL_left ha hb hs.2.le (r := s)
          rw [min_eq_left (by linarith [hs.1])] at this
          linarith)
      rw [n74_f_phiL_zero] at this
      linarith
    rcases le_or_gt (-1) r with h1 | h1
    · have := hleft r h1 h0.le
      nlinarith [sq_nonneg r]
    · have h2 := hleft (-1) le_rfl (by norm_num)
      have := n74_f_sub_le_of_deriv (p := r) (q := -1) h1.le (φ := fun s ↦ s / 2)
        (φ' := fun _ ↦ 1 / 2)
        (fun s _ ↦ (hasDerivAt_id' s).div_const 2)
        (fun s _ ↦ hd s) (fun s hs ↦ by
          have := n74_f_dphiL_left ha hb (by linarith [hs.2]) (r := s)
          rw [min_eq_right (by linarith [hs.2])] at this
          linarith)
      have habs : |r| = -r := abs_of_neg h0
      have : min (r ^ 2) |r| = -r := by
        rw [habs]; exact min_eq_right (by nlinarith)
      rw [this]
      norm_num at h2
      linarith

/-! ### The height on the ray -/

/-- `φ_R(u) = Re((V₊(w* + 2 + u(a + ib)) − V(w*))·ζ)`. -/
def n74_f_phiR (a b u : ℝ) : ℝ :=
  ((n74_f_Vp (n74_f_ws + 2 + u * ((a : ℂ) + b * I)) - n74_f_V n74_f_ws) * ((b : ℂ) + a * I)).re

lemma n74_f_ray_re {a b : ℝ} (u : ℂ) (hu : u.im = 0) :
    (n74_f_ws + 2 + u * ((a : ℂ) + b * I)).re = 2 + u.re * a := by
  simp [n74_f_ws_re, hu]

lemma n74_f_ray_im {a b : ℝ} (u : ℂ) (hu : u.im = 0) :
    (n74_f_ws + 2 + u * ((a : ℂ) + b * I)).im = 2 * π / 3 + u.re * b := by
  simp [n74_f_ws_im, hu]

lemma n74_f_hasDerivAt_phiR {a b u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    HasDerivAt (n74_f_phiR a b)
      ((n74_f_Vp1 (n74_f_ws + 2 + u * ((a : ℂ) + b * I)) * ((a : ℂ) + b * I) *
        ((b : ℂ) + a * I)).re) u := by
  have hre : 0 < (n74_f_ws + 2 + (u : ℂ) * ((a : ℂ) + b * I)).re := by
    rw [n74_f_ray_re _ (ofReal_im u), ofReal_re]; nlinarith
  have hg : HasDerivAt (fun z : ℂ ↦ n74_f_ws + 2 + z * ((a : ℂ) + b * I)) ((a : ℂ) + b * I)
      (u : ℂ) := by
    simpa using ((hasDerivAt_id (u : ℂ)).mul_const ((a : ℂ) + b * I)).const_add (n74_f_ws + 2)
  have h := (((n74_f_hasDerivAt_Vp hre).comp (u : ℂ) hg).sub_const (n74_f_V n74_f_ws)).mul_const
    ((b : ℂ) + a * I)
  exact HasDerivAt.congr_deriv (f := n74_f_phiR a b) h.real_of_complex rfl

lemma n74_f_exp_neg_two : Real.exp (-2) ≤ 0.1354 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  rw [this, inv_le_comm₀ (by positivity) (by norm_num)]
  nlinarith

/-- On the ray: `φ_R′ ≤ −4/5`. -/
lemma n74_f_dphiR {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1) (hu : 0 ≤ u) :
    (n74_f_Vp1 (n74_f_ws + 2 + u * ((a : ℂ) + b * I)) * ((a : ℂ) + b * I) *
        ((b : ℂ) + a * I)).re ≤ -(4 / 5) := by
  set γ := n74_f_ws + 2 + (u : ℂ) * ((a : ℂ) + b * I)
  have e1 : ((a : ℂ) + b * I) * ((b : ℂ) + a * I) = I := by
    apply Complex.ext <;> simp <;> nlinarith
  rw [mul_assoc, e1, mul_I_re, n74_f_Vp1, add_im, div_ofNat_im]
  have hre : (γ).re = 2 + u * a := by rw [n74_f_ray_re _ (ofReal_im u), ofReal_re]
  have him : (γ).im = 2 * π / 3 + u * b := by rw [n74_f_ray_im _ (ofReal_im u), ofReal_re]
  have hn : ‖cexp (-γ)‖ ≤ Real.exp (-2) := by
    rw [Complex.norm_exp, neg_re, hre]; exact Real.exp_le_exp.2 (by nlinarith)
  have h2 := n74_f_exp_neg_two
  have hl := norm_log_one_add_half_le_self (z := cexp (-γ)) (by linarith)
  have hli := (abs_le.1 ((abs_im_le_norm _).trans hl)).1
  rw [him]
  have := Real.pi_gt_d2
  nlinarith

/-- **(L1) on the ray**: `Re((V₊(w* + 2 + u(a + ib)) − V(w*))ζ) ≤ −(2 + u)/22` for `u ≥ 0`. -/
theorem n74_f_L1_ray {a b u : ℝ} (ha : 0.89 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a / 2)
    (hab : a ^ 2 + b ^ 2 = 1) (hu : 0 ≤ u) :
    n74_f_phiR a b u ≤ -((2 + u) / 22) := by
  have h0 : n74_f_phiR a b 0 = n74_f_phiL a b 2 := by
    rw [n74_f_phiR, n74_f_phiL, ofReal_zero, zero_mul, add_zero, ← n74_f_V_eq_Vp]
    · push_cast; ring_nf
    · have := n74_f_strip_line (2 : ℝ) (ofReal_im 2); push_cast at this; exact this
  have hL := n74_f_L1_line ha hb hba (r := 2) le_rfl
  norm_num at hL
  have := n74_f_sub_le_of_deriv (p := 0) (q := u) hu
    (fun s hs ↦ n74_f_hasDerivAt_phiR (b := b) (by linarith) hs.1)
    (ψ := fun s ↦ -(4 / 5) * s) (ψ' := fun _ ↦ -(4 / 5))
    (fun s _ ↦ by simpa using (hasDerivAt_id s).const_mul (-(4 / 5 : ℝ)))
    (fun s hs ↦ n74_f_dphiR (by linarith) hb hab hs.1.le)
  rw [h0] at this
  linarith

end MockTheta.N74
