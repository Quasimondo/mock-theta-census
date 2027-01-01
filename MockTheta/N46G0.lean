module

public import MockTheta.Clausen
public import MockTheta.N45Kernel
import Mathlib.Tactic

/-!
# The function `G₀` on the lines `ℓ_θ = e^{−iθ}ℝ`

`G₀(w) = −w²/2 + Li₂(−e^w)` for `Re w ≤ 0` and `G₀(w) = −w² − π²/6 − Li₂(−e^{−w})` for
`Re w > 0` (v256 Lemma P346, v263 §1), `Li₂` the power series `V210.Li2` (the principal
dilogarithm on the closed unit disc). On the rays `w = r·e^{−iθ}` (`r ≥ 0`) and
`w = −ρ·e^{−iθ}` (`ρ ≥ 0`) it is `Li₂` of `ℂ ∖ [1, ∞)` (`V189.Li2c`) composed with
`−e^{∓w}`, so it has the derivatives `G₀′ = −2w − log(1 + e^{−w})` on the right and
`G₀′ = −w − log(1 + e^w)` on the left.

For `0 ≤ θ_s := θ + ε ≤ π/2` put `Φ_ε(w) = Re(i·e^{−iε}·(G₀(w) − G₀(0)))`, `φ = θ + θ_s`,
`B = log 2·sin θ_s`, `r_θ = (π/2 − θ)/sin θ`. Then:

* right ray (`n46_right_bound`): `Φ_ε(r·e^{−iθ}) ≤ −B·min(r, r_θ) − ½r²·sin φ` for all `r ≥ 0`
  (the derivative is `−r·sin φ − sin θ_s·log|1 + e^w| + cos θ_s·(arg(1 + e^{−w}) − r·sin θ)`,
  and `|1 + e^w| ≥ 1`, `≥ 2` for `r ≤ r_θ`, `arg(1 + e^{−w}) ≤ r·sin θ`);
* left ray (`n46_left_bound`): `Φ_ε(−ρ·e^{−iθ}) ≤ B·ρ − ½ρ²·sin φ` for `ρ·sin θ ≤ π`;
* quadratic bounds (`n46_right_quad`, `n46_left_quad`): `Φ_ε ≤ −r²·sin φ + π²/4` and
  `Φ_ε ≤ −½ρ²·sin φ + π²/4` (from `|Li₂| ≤ π²/6` on the closed disc).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N46

open MockTheta.V189

/-! ### `Li₂` on the closed disc -/

lemma n46_norm_Li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖V210.Li2 z‖ ≤ π ^ 2 / 6 := by
  have h : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at this
    simpa using this
  have hb : ∀ k : ℕ, ‖z ^ (k + 1) / ((k : ℂ) + 1) ^ 2‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := fun k ↦ by
    rw [norm_div, norm_pow, norm_pow, show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)
  have hs : Summable fun k : ℕ ↦ ‖z ^ (k + 1) / ((k : ℂ) + 1) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb h.summable
  unfold V210.Li2
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb h.summable).trans h.tsum_eq.le)

lemma n46_Li2_neg_one : V210.Li2 (-1) = -((π ^ 2 / 12 : ℝ) : ℂ) := by
  rw [← Complex.exp_pi_mul_I, show (π : ℂ) * I = ((π : ℝ) : ℂ) * I from rfl, Li2_exp, Cl2_pi,
    Cc2_eq Real.pi_pos.le (by linarith [Real.pi_pos])]
  push_cast; ring

lemma n46_Li2c_neg_one : Li2c (-1) = -((π ^ 2 / 12 : ℝ) : ℂ) := by
  rw [Li2c_eq_Li2 (by simp) (by norm_num), n46_Li2_neg_one]

/-! ### `G₀` and `Φ_ε` -/

/-- `G₀(w)`: `−w²/2 + Li₂(−e^w)` for `Re w ≤ 0`, `−w² − π²/6 − Li₂(−e^{−w})` for `Re w > 0`. -/
def n46_G0 (w : ℂ) : ℂ :=
  if w.re ≤ 0 then -w ^ 2 / 2 + V210.Li2 (-cexp w)
  else -w ^ 2 - ((π ^ 2 / 6 : ℝ) : ℂ) - V210.Li2 (-cexp (-w))

/-- `Φ_ε(w) = Re(i·e^{−iε}·(G₀(w) − G₀(0)))`. -/
def n46_Phi (ε : ℝ) (w : ℂ) : ℝ := (I * cexp (-(ε * I)) * (n46_G0 w - n46_G0 0)).re

/-- `ψ₀(w) = −Im G₀(w)/(2π)`. -/
def n46_psi0 (w : ℂ) : ℝ := -(n46_G0 w).im / (2 * π)

lemma n46_G0_zero : n46_G0 0 = -((π ^ 2 / 12 : ℝ) : ℂ) := by
  simp [n46_G0, n46_Li2_neg_one]

/-- The inversion form with `Li₂` of `ℂ ∖ [1, ∞)`. -/
def n46_GR (w : ℂ) : ℂ := -w ^ 2 - ((π ^ 2 / 6 : ℝ) : ℂ) - Li2c (-cexp (-w))

/-- The principal form with `Li₂` of `ℂ ∖ [1, ∞)`. -/
def n46_GL (w : ℂ) : ℂ := -w ^ 2 / 2 + Li2c (-cexp w)

lemma n46_hasDerivAt_GR {w : ℂ} (hw : -cexp (-w) ∈ Uslit) :
    HasDerivAt n46_GR (-2 * w - Complex.log (1 + cexp (-w))) w := by
  have hu : HasDerivAt (fun v : ℂ ↦ -cexp (-v)) (cexp (-w)) w := by
    have := ((hasDerivAt_neg w).cexp).fun_neg
    convert this using 1; ring
  have hL := (hasDerivAt_Li2c hw).comp w hu
  have hq : HasDerivAt (fun v : ℂ ↦ -v ^ 2 - ((π ^ 2 / 6 : ℝ) : ℂ)) (-(2 * w)) w := by
    have := ((hasDerivAt_pow 2 w).fun_neg).sub_const ((π ^ 2 / 6 : ℝ) : ℂ)
    convert this using 1; simp
  have h0 : -cexp (-w) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  convert hq.fun_sub hL using 1
  · funext v; simp [n46_GR]
  rw [fL_eq h0, sub_neg_eq_add]
  field_simp

lemma n46_hasDerivAt_GL {w : ℂ} (hw : -cexp w ∈ Uslit) :
    HasDerivAt n46_GL (-w - Complex.log (1 + cexp w)) w := by
  have hu : HasDerivAt (fun v : ℂ ↦ -cexp v) (-cexp w) w := (Complex.hasDerivAt_exp w).fun_neg
  have hL := (hasDerivAt_Li2c hw).comp w hu
  have hq : HasDerivAt (fun v : ℂ ↦ -v ^ 2 / 2) (-w) w := by
    have := ((hasDerivAt_pow 2 w).fun_neg).div_const 2
    convert this using 1; simp; ring
  have h0 : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  convert hq.fun_add hL using 1
  · funext v; simp [n46_GL]
  rw [fL_eq h0, sub_neg_eq_add]
  field_simp
  ring

/-! ### The rays -/

lemma n46_ray (r θ : ℝ) :
    (r : ℂ) * cexp (-(θ * I)) = ((r * Real.cos θ : ℝ) : ℂ) + ((-(r * Real.sin θ) : ℝ) : ℂ) * I := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

lemma n46_ray_re (r θ : ℝ) : ((r : ℂ) * cexp (-(θ * I))).re = r * Real.cos θ := by
  rw [n46_ray]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma n46_ray_im (r θ : ℝ) : ((r : ℂ) * cexp (-(θ * I))).im = -(r * Real.sin θ) := by
  rw [n46_ray]
  simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

lemma n46_neg_exp_mem {w : ℂ} (hw : w.re < 0 ∨ w = 0) : -cexp w ∈ Uslit := by
  rcases hw with hw | rfl
  · refine ball_subset_Ud ?_
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 hw
  · rw [mem_Ud]; left; simp

lemma n46_cos_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩

lemma n46_sin_pos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])

lemma n46_sin_le_cos {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : Real.sin θ ≤ Real.cos θ := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    (by linarith)

/-- On the right ray `G₀ = n46_GR`. -/
lemma n46_G0_right {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    n46_G0 (r * cexp (-(θ * I))) = n46_GR (r * cexp (-(θ * I))) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [n46_G0, n46_GR, n46_Li2_neg_one, n46_Li2c_neg_one]; ring
  set w : ℂ := r * cexp (-(θ * I))
  have hre : 0 < w.re := by rw [n46_ray_re]; exact mul_pos hr (n46_cos_pos hθ0 hθ)
  have hn : ‖-cexp (-w)‖ < 1 := by
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
  simp only [n46_G0, not_le.2 hre, ↓reduceIte]
  rw [n46_GR, Li2c_eq_Li2 hn.le (fun h ↦ by
    rw [h, norm_one] at hn; exact lt_irrefl _ hn)]

/-- On the left ray `G₀ = n46_GL`. -/
lemma n46_G0_left {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n46_G0 (-(ρ * cexp (-(θ * I)))) = n46_GL (-(ρ * cexp (-(θ * I)))) := by
  set w : ℂ := -(ρ * cexp (-(θ * I)))
  have hre : w.re ≤ 0 := by
    simp only [w, Complex.neg_re, n46_ray_re]
    have := n46_cos_pos hθ0 hθ; nlinarith
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  simp only [n46_G0, hre, ↓reduceIte]
  rw [n46_GL]
  rcases hρ.eq_or_lt with h0 | h0
  · subst h0; simp [w, n46_Li2_neg_one, n46_Li2c_neg_one]
  rw [Li2c_eq_Li2 hn]
  intro h
  have : ‖-cexp w‖ < 1 := by
    rw [norm_neg, Complex.norm_exp]
    refine Real.exp_lt_one_iff.2 ?_
    simp only [w, Complex.neg_re, n46_ray_re]
    have := n46_cos_pos hθ0 hθ; nlinarith
  rw [h, norm_one] at this; exact lt_irrefl _ this

/-! ### Elementary bounds on the rays -/

lemma n46_exp_ray_re (r θ : ℝ) :
    (cexp (r * cexp (-(θ * I)))).re = Real.exp (r * Real.cos θ) * Real.cos (r * Real.sin θ) := by
  rw [Complex.exp_re, n46_ray_re, n46_ray_im, Real.cos_neg]

lemma n46_exp_neg_ray_re (r θ : ℝ) :
    (cexp (-(r * cexp (-(θ * I))))).re =
      Real.exp (-(r * Real.cos θ)) * Real.cos (r * Real.sin θ) := by
  rw [Complex.exp_re, Complex.neg_re, Complex.neg_im, n46_ray_re, n46_ray_im, neg_neg]

lemma n46_exp_neg_ray_im (r θ : ℝ) :
    (cexp (-(r * cexp (-(θ * I))))).im =
      Real.exp (-(r * Real.cos θ)) * Real.sin (r * Real.sin θ) := by
  rw [Complex.exp_im, Complex.neg_re, Complex.neg_im, n46_ray_re, n46_ray_im, neg_neg]

/-- `|1 + e^w| ≥ 1` on the right ray. -/
lemma n46_one_le_norm {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ‖1 + cexp (r * cexp (-(θ * I)))‖ := by
  have hc := n46_cos_pos hθ0 hθ
  have hs := n46_sin_pos hθ0 hθ
  have hsc := n46_sin_le_cos hθ0 hθ
  rcases le_or_gt (r * Real.sin θ) (π / 2) with hY | hY
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re, n46_exp_ray_re]
    have : 0 ≤ Real.cos (r * Real.sin θ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], hY⟩
    have := Real.exp_pos (r * Real.cos θ)
    nlinarith
  · have h1 : ‖cexp (r * cexp (-(θ * I)))‖ - ‖(1 : ℂ)‖ ≤ ‖1 + cexp (r * cexp (-(θ * I)))‖ := by
      have := norm_sub_norm_le (cexp (r * cexp (-(θ * I)))) (-1)
      simpa [sub_neg_eq_add, add_comm] using this
    rw [Complex.norm_exp, n46_ray_re, norm_one] at h1
    have h2 : π / 2 < r * Real.cos θ := lt_of_lt_of_le hY (by nlinarith)
    have h3 := Real.add_one_le_exp (r * Real.cos θ)
    linarith [Real.pi_gt_three]

/-- `|1 + e^w| ≥ 2` on the right ray for `r ≤ r_θ = (π/2 − θ)/sin θ`. -/
lemma n46_two_le_norm {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r)
    (hrθ : r ≤ (π / 2 - θ) / Real.sin θ) : 2 ≤ ‖1 + cexp (r * cexp (-(θ * I)))‖ := by
  have hc := n46_cos_pos hθ0 hθ
  have hs := n46_sin_pos hθ0 hθ
  set R := (π / 2 - θ) / Real.sin θ
  have hRs : R * Real.sin θ = π / 2 - θ := by simp only [R]; field_simp
  set f : ℝ → ℝ := fun r ↦ Real.exp (r * Real.cos θ) * Real.cos (r * Real.sin θ)
  have hd : ∀ r, HasDerivAt f (Real.exp (r * Real.cos θ) * Real.cos (θ + r * Real.sin θ)) r := by
    intro r
    have h1 := ((hasDerivAt_mul_const (Real.cos θ)).exp).mul
      ((hasDerivAt_mul_const (Real.sin θ)).cos (x := r))
    convert h1 using 1
    rw [Real.cos_add]; ring
  have hmono : MonotoneOn f (Icc 0 R) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 R)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ (hd x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Icc] at hx
    have : x * Real.sin θ ≤ π / 2 - θ := by rw [← hRs]; nlinarith [hx.2]
    have := Real.cos_nonneg_of_mem_Icc (x := θ + x * Real.sin θ)
      ⟨by nlinarith [hx.1, Real.pi_pos], by linarith⟩
    positivity
  have hf : f 0 ≤ f r := hmono ⟨le_rfl, by linarith [hr]⟩ ⟨hr, hrθ⟩ hr
  simp only [f, zero_mul, Real.exp_zero, Real.cos_zero, mul_one] at hf
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.one_re, n46_exp_ray_re]
  linarith

lemma n46_arg_le_zero {y : ℂ} (h : y.im ≤ 0) (h2 : 0 < y.re) : y.arg ≤ 0 := by
  rcases h.lt_or_eq with h | h
  · exact (Complex.arg_neg_iff.2 h).le
  · have : y = (y.re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [this, Complex.arg_ofReal_of_nonneg h2.le]

/-- `arg(1 + e^{−w}) ≤ r·sin θ` on the right ray. -/
lemma n46_arg_le {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    (1 + cexp (-(r * cexp (-(θ * I))))).arg ≤ r * Real.sin θ := by
  have hc := n46_cos_pos hθ0 hθ
  have hs := n46_sin_pos hθ0 hθ
  set Y := r * Real.sin θ
  set x := r * Real.cos θ
  have hx : 0 ≤ x := by positivity
  have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hex0 := Real.exp_pos (-x)
  rcases le_or_gt (π / 2) Y with hY | hY
  · refine le_trans (Complex.arg_le_pi_div_two_iff.2 (Or.inl ?_)) hY
    rw [Complex.add_re, Complex.one_re, n46_exp_neg_ray_re]
    have := Real.neg_one_le_cos Y
    nlinarith
  · have hY0 : 0 ≤ Y := by positivity
    have hcY : 0 < Real.cos Y := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hY⟩
    set A : ℂ := Real.cos Y + Real.sin Y * I
    set B : ℂ := (Real.cos Y - Real.sin Y * I) + Real.exp (-x)
    have hAre : A.re = Real.cos Y := by
      simp only [A, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]; ring
    have hAim : A.im = Real.sin Y := by
      simp only [A, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]; ring
    have hBre' : B.re = Real.cos Y + Real.exp (-x) := by
      simp only [B, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]; ring
    have hBim' : B.im = -Real.sin Y := by
      simp only [B, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im]; ring
    have hAB : 1 + cexp (-(r * cexp (-(θ * I)))) = A * B := by
      have e1 : cexp (-(r * cexp (-(θ * I)))) = Real.exp (-x) * A := by
        apply Complex.ext
        · rw [n46_exp_neg_ray_re, Complex.re_ofReal_mul, hAre]
        · rw [n46_exp_neg_ray_im, Complex.im_ofReal_mul, hAim]
      rw [e1]
      have hcs : (Real.cos Y : ℂ) ^ 2 + (Real.sin Y : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq Y
      simp only [A, B]
      linear_combination -hcs + (Real.sin Y : ℂ) ^ 2 * Complex.I_sq
    have hA : A.arg = Y := by
      simp only [A]; push_cast
      exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩
    have hBre : 0 < B.re := by rw [hBre']; linarith
    have hBim : B.im ≤ 0 := by
      rw [hBim']; linarith [Real.sin_nonneg_of_nonneg_of_le_pi hY0 (by linarith)]
    have hB := n46_arg_le_zero hBim hBre
    have hB2 : -(π / 2) < B.arg := by
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hBre)
      rw [abs_lt] at this; exact this.1
    have hA0 : A ≠ 0 := by
      intro h; have := congrArg Complex.re h; rw [hAre] at this; simp at this; linarith
    have hB0 : B ≠ 0 := by intro h; rw [h] at hBre; simp at hBre
    rw [hAB, Complex.arg_mul hA0 hB0 ⟨by rw [hA]; linarith [Real.pi_pos],
      by rw [hA]; linarith [Real.pi_pos]⟩, hA]
    linarith

/-- `|1 + e^w| ≤ 2` on the left half plane. -/
lemma n46_log_norm_le_left {w : ℂ} (hw : w.re ≤ 0) : Real.log ‖1 + cexp w‖ ≤ Real.log 2 := by
  have h : ‖1 + cexp w‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    linarith [Real.exp_le_one_iff.2 hw]
  rcases (norm_nonneg (1 + cexp w)).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  · exact Real.log_le_log h0 h

/-! ### The derivatives of `Φ_ε` along the rays -/

lemma n46_u_re (θ : ℝ) : (cexp (-(θ * I))).re = Real.cos θ := by
  simpa using n46_ray_re 1 θ

lemma n46_u_im (θ : ℝ) : (cexp (-(θ * I))).im = -Real.sin θ := by
  simpa using n46_ray_im 1 θ

lemma n46_re_I_exp (α : ℝ) (z : ℂ) :
    (I * cexp (-(α * I)) * z).re = Real.sin α * z.re - Real.cos α * z.im := by
  rw [show -((α : ℂ) * I) = ((-α : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- `Φ_ε` on the right ray, with `Li₂` of `ℂ ∖ [1, ∞)`. -/
def n46_phiR (ε θ r : ℝ) : ℝ :=
  (I * cexp (-(ε * I)) * (n46_GR (r * cexp (-(θ * I))) - n46_G0 0)).re

/-- `Φ_ε` on the left ray, with `Li₂` of `ℂ ∖ [1, ∞)`. -/
def n46_phiL (ε θ ρ : ℝ) : ℝ :=
  (I * cexp (-(ε * I)) * (n46_GL (-(ρ * cexp (-(θ * I)))) - n46_G0 0)).re

lemma n46_mem_right {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    -cexp (-(r * cexp (-(θ * I)))) ∈ Uslit := by
  refine n46_neg_exp_mem ?_
  rcases hr.eq_or_lt with rfl | hr
  · right; simp
  · left; rw [Complex.neg_re, n46_ray_re]
    have := mul_pos hr (n46_cos_pos hθ0 hθ); linarith

lemma n46_log_norm_neg {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {r : ℝ} (hr : 0 ≤ r) :
    Real.log ‖1 + cexp (-(r * cexp (-(θ * I))))‖ =
      -(r * Real.cos θ) + Real.log ‖1 + cexp (r * cexp (-(θ * I)))‖ := by
  set w : ℂ := r * cexp (-(θ * I))
  have h1 : 1 + cexp (-w) = cexp (-w) * (1 + cexp w) := by
    rw [mul_add, mul_one, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, add_comm]
  have hn : 0 < ‖1 + cexp w‖ := lt_of_lt_of_le one_pos (n46_one_le_norm hθ0 hθ hr)
  rw [h1, norm_mul, Real.log_mul (norm_pos_iff.2 (Complex.exp_ne_zero _)).ne' hn.ne',
    Complex.norm_exp, Real.log_exp,
    Complex.neg_re, n46_ray_re]

/-- The derivative of `Φ_ε` along the right ray. -/
theorem n46_hasDerivAt_phiR {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    HasDerivAt (n46_phiR ε θ) (-(r * Real.sin (θ + (θ + ε))) -
      Real.sin (θ + ε) * Real.log ‖1 + cexp (r * cexp (-(θ * I)))‖ +
      Real.cos (θ + ε) * ((1 + cexp (-(r * cexp (-(θ * I))))).arg - r * Real.sin θ)) r := by
  have hl := n46_log_norm_neg hθ0 hθ hr
  set u : ℂ := cexp (-(θ * I))
  have hure : u.re = Real.cos θ := n46_u_re θ
  have huim : u.im = -Real.sin θ := n46_u_im θ
  have h1 := (n46_hasDerivAt_GR (n46_mem_right hθ0 hθ hr)).comp (r : ℂ) (hasDerivAt_mul_const u)
  have h2 := ((h1.sub_const (n46_G0 0)).const_mul (I * cexp (-(ε * I)))).real_of_complex
  convert h2 using 1
  · rfl
  rw [show I * cexp (-(ε * I)) * ((-2 * (r * u) - Complex.log (1 + cexp (-(r * u)))) * u) =
      I * cexp (-(((θ + ε : ℝ) : ℂ) * I)) * (-2 * (r * u) - Complex.log (1 + cexp (-(r * u)))) by
    simp only [u]; push_cast
    rw [show -((θ + ε : ℂ) * I) = -(ε * I) + -(θ * I) by ring, Complex.exp_add]; ring,
    n46_re_I_exp]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.log_re,
    Complex.log_im]
  norm_num
  rw [hure, huim, hl, Real.sin_add θ (θ + ε)]
  ring

lemma n46_mem_left {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    -cexp (-(ρ * cexp (-(θ * I)))) ∈ Uslit := n46_mem_right hθ0 hθ hρ

/-- The derivative of `Φ_ε` along the left ray. -/
theorem n46_hasDerivAt_phiL {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    HasDerivAt (n46_phiL ε θ) (-(ρ * Real.sin (θ + (θ + ε))) +
      Real.sin (θ + ε) * Real.log ‖1 + cexp (-(ρ * cexp (-(θ * I))))‖ -
      Real.cos (θ + ε) * (1 + cexp (-(ρ * cexp (-(θ * I))))).arg) ρ := by
  set u : ℂ := cexp (-(θ * I))
  have hure : u.re = Real.cos θ := n46_u_re θ
  have huim : u.im = -Real.sin θ := n46_u_im θ
  have h1 := (n46_hasDerivAt_GL (n46_mem_left hθ0 hθ hρ)).comp (ρ : ℂ)
    ((hasDerivAt_mul_const u).fun_neg)
  have h2 := ((h1.sub_const (n46_G0 0)).const_mul (I * cexp (-(ε * I)))).real_of_complex
  convert h2 using 1
  · rfl
  rw [show I * cexp (-(ε * I)) * ((-(-(ρ * u)) - Complex.log (1 + cexp (-(ρ * u)))) * -u) =
      I * cexp (-(((θ + ε : ℝ) : ℂ) * I)) * (-(ρ * u) + Complex.log (1 + cexp (-(ρ * u)))) by
    simp only [u]; push_cast
    rw [show -((θ + ε : ℂ) * I) = -(ε * I) + -(θ * I) by ring, Complex.exp_add]; ring,
    n46_re_I_exp]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.log_re,
    Complex.log_im]
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, hure, huim, Real.sin_add θ (θ + ε)]
  ring

/-! ### Integration along the rays -/

/-- A function with nonpositive derivative on `(a, b)`, differentiable on `[a, b]`. -/
lemma n46_le_of_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ y ∈ Icc a b, ∃ d, HasDerivAt f d y ∧ (a < y → y < b → d ≤ 0)) : f b ≤ f a := by
  have hanti : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro y hy; obtain ⟨d, hd, -⟩ := hf y hy; exact hd.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      obtain ⟨d, hd, -⟩ := hf y (Ioo_subset_Icc_self hy)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      obtain ⟨d, hd, h⟩ := hf y (Ioo_subset_Icc_self hy)
      rw [hd.deriv]; exact h hy.1 hy.2
  exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

lemma n46_phiR_zero (ε θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : n46_phiR ε θ 0 = 0 := by
  have := n46_G0_right hθ0 hθ (le_refl 0)
  simp only [Complex.ofReal_zero, zero_mul] at this
  simp [n46_phiR, ← this]

lemma n46_phiL_zero (ε θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) : n46_phiL ε θ 0 = 0 := by
  have := n46_G0_left hθ0 hθ (le_refl 0)
  simp only [Complex.ofReal_zero, zero_mul, neg_zero] at this
  simp [n46_phiL, ← this]

lemma n46_Phi_right {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    n46_Phi ε (r * cexp (-(θ * I))) = n46_phiR ε θ r := by
  rw [n46_Phi, n46_phiR, n46_G0_right hθ0 hθ hr]

lemma n46_Phi_left {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n46_Phi ε (-(ρ * cexp (-(θ * I)))) = n46_phiL ε θ ρ := by
  rw [n46_Phi, n46_phiL, n46_G0_left hθ0 hθ hρ]

/-- **Right ray.** For `0 < θ ≤ π/4`, `0 ≤ θ_s = θ + ε ≤ π/2`, `r ≥ 0`:
`Φ_ε(r·e^{−iθ}) ≤ −B·min(r, r_θ) − ½r²·sin φ`. -/
theorem n46_right_bound {θ ε : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (hs0 : 0 ≤ θ + ε)
    (hs1 : θ + ε ≤ π / 2) {r : ℝ} (hr : 0 ≤ r) :
    n46_Phi ε (r * cexp (-(θ * I))) ≤ -(Real.log 2 * Real.sin (θ + ε)) *
      min r ((π / 2 - θ) / Real.sin θ) - r ^ 2 * Real.sin (θ + (θ + ε)) / 2 := by
  rw [n46_Phi_right hθ0 hθ ε hr]
  have hS := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_pos])
  have hC := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs1⟩
  have hsn := n46_sin_pos hθ0 hθ
  set R := (π / 2 - θ) / Real.sin θ
  have hR : 0 < R := div_pos (by linarith [Real.pi_gt_three]) hsn
  set B := Real.log 2 * Real.sin (θ + ε)
  set sφ := Real.sin (θ + (θ + ε))
  -- derivative bounds
  have hD : ∀ x, 0 ≤ x → ∃ d, HasDerivAt (n46_phiR ε θ) d x ∧ d ≤ -(x * sφ) ∧
      (x ≤ R → d ≤ -(x * sφ) - B) := by
    intro x hx
    refine ⟨_, n46_hasDerivAt_phiR hθ0 hθ ε hx, ?_, ?_⟩
    · have h1 := Real.log_nonneg (n46_one_le_norm hθ0 hθ hx)
      have h2 := n46_arg_le hθ0 hθ hx
      have := mul_nonneg hS h1
      have := mul_nonneg hC (sub_nonneg.2 h2)
      linarith
    · intro hxR
      have h1 : Real.log 2 ≤ Real.log ‖1 + cexp (x * cexp (-(θ * I)))‖ :=
        Real.log_le_log two_pos (n46_two_le_norm hθ0 hθ hx hxR)
      have h2 := n46_arg_le hθ0 hθ hx
      have := mul_le_mul_of_nonneg_left h1 hS
      have := mul_nonneg hC (sub_nonneg.2 h2)
      simp only [B]; linarith
  -- stage 1 on [0, R]
  have st1 : ∀ x, 0 ≤ x → x ≤ R → n46_phiR ε θ x ≤ -(B * x) - x ^ 2 * sφ / 2 := by
    intro x hx hxR
    have := n46_le_of_deriv (f := fun y ↦ n46_phiR ε θ y + B * y + y ^ 2 * sφ / 2) hx
      (fun y hy ↦ by
        obtain ⟨d, hd, -, hd2⟩ := hD y hy.1
        refine ⟨_, (hd.add ((hasDerivAt_id' y).const_mul B)).add
          (((hasDerivAt_pow 2 y).mul_const sφ).div_const 2), fun _ h ↦ ?_⟩
        have := hd2 (h.le.trans hxR)
        simp only [Nat.cast_ofNat]; nlinarith)
    simp only [n46_phiR_zero ε θ hθ0 hθ] at this
    linarith
  rcases le_or_gt r R with hrR | hrR
  · rw [min_eq_left hrR]; have := st1 r hr hrR; linarith
  · rw [min_eq_right hrR.le]
    have h1 := n46_le_of_deriv (f := fun y ↦ n46_phiR ε θ y + y ^ 2 * sφ / 2) hrR.le
      (fun y hy ↦ by
        obtain ⟨d, hd, hd1, -⟩ := hD y (hR.le.trans hy.1)
        refine ⟨_, hd.add (((hasDerivAt_pow 2 y).mul_const sφ).div_const 2), fun _ _ ↦ ?_⟩
        simp only [Nat.cast_ofNat]; nlinarith)
    have h2 := st1 R hR.le le_rfl
    linarith

/-- **Left ray.** For `0 < θ ≤ π/4`, `0 ≤ θ_s = θ + ε ≤ π/2` and `0 ≤ ρ`, `ρ·sin θ ≤ π`:
`Φ_ε(−ρ·e^{−iθ}) ≤ B·ρ − ½ρ²·sin φ`. -/
theorem n46_left_bound {θ ε : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (hs0 : 0 ≤ θ + ε)
    (hs1 : θ + ε ≤ π / 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρπ : ρ * Real.sin θ ≤ π) :
    n46_Phi ε (-(ρ * cexp (-(θ * I)))) ≤
      Real.log 2 * Real.sin (θ + ε) * ρ - ρ ^ 2 * Real.sin (θ + (θ + ε)) / 2 := by
  rw [n46_Phi_left hθ0 hθ ε hρ]
  have hS := Real.sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [Real.pi_pos])
  have hC := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs1⟩
  have hsn := n46_sin_pos hθ0 hθ
  set B := Real.log 2 * Real.sin (θ + ε)
  set sφ := Real.sin (θ + (θ + ε))
  set P := π / Real.sin θ
  have hP : ρ ≤ P := by simp only [P]; rw [le_div_iff₀ hsn]; exact hρπ
  have := n46_le_of_deriv (f := fun y ↦ n46_phiL ε θ y - B * y + y ^ 2 * sφ / 2) hρ
    (fun y hy ↦ by
      have hd := n46_hasDerivAt_phiL hθ0 hθ ε hy.1
      refine ⟨_, (hd.sub ((hasDerivAt_id' y).const_mul B)).add
        (((hasDerivAt_pow 2 y).mul_const sφ).div_const 2), fun _ hyr ↦ ?_⟩
      have hyπ : y * Real.sin θ ≤ π := by
        have := mul_le_mul_of_nonneg_right (hyr.le.trans hP) hsn.le
        simp only [P] at this; rwa [div_mul_cancel₀ _ hsn.ne'] at this
      have h1 : Real.log ‖1 + cexp (-(y * cexp (-(θ * I))))‖ ≤ Real.log 2 :=
        n46_log_norm_le_left (by
          rw [Complex.neg_re, n46_ray_re]; have := n46_cos_pos hθ0 hθ; nlinarith [hy.1])
      have h2 : 0 ≤ (1 + cexp (-(y * cexp (-(θ * I))))).arg := by
        rw [Complex.arg_nonneg_iff, Complex.add_im, Complex.one_im, zero_add,
          n46_exp_neg_ray_im]
        exact mul_nonneg (Real.exp_pos _).le
          (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hy.1]) hyπ)
      have := mul_le_mul_of_nonneg_left h1 hS
      have := mul_nonneg hC h2
      simp only [B, Nat.cast_ofNat]
      nlinarith)
  simp only [n46_phiL_zero ε θ hθ0 hθ] at this
  linarith

/-! ### Quadratic bounds -/

lemma n46_norm_exp_neg (ε : ℝ) : ‖cexp (-(ε * I))‖ = 1 := by
  rw [show -((ε : ℂ) * I) = ((-ε : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma n46_re_c_le (ε : ℝ) (z : ℂ) : (I * cexp (-(ε * I)) * z).re ≤ ‖z‖ := by
  refine (Complex.re_le_norm _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, n46_norm_exp_neg]; ring

lemma n46_sq_ray_re (r θ : ℝ) :
    (((r : ℂ) * cexp (-(θ * I))) ^ 2).re = r ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  rw [pow_two, Complex.mul_re, n46_ray_re, n46_ray_im]; ring

lemma n46_sq_ray_im (r θ : ℝ) :
    (((r : ℂ) * cexp (-(θ * I))) ^ 2).im = -(2 * r ^ 2 * Real.sin θ * Real.cos θ) := by
  rw [pow_two, Complex.mul_im, n46_ray_re, n46_ray_im]; ring

lemma n46_sin_phi (θ ε : ℝ) : Real.sin (θ + (θ + ε)) =
    2 * Real.sin θ * Real.cos θ * Real.cos ε + (Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.sin ε := by
  rw [Real.sin_add, Real.sin_add, Real.cos_add]; ring

/-- `Φ_ε(r·e^{−iθ}) ≤ −r²·sin φ + π²/4`. -/
theorem n46_right_quad {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    n46_Phi ε (r * cexp (-(θ * I))) ≤ -(r ^ 2 * Real.sin (θ + (θ + ε))) + π ^ 2 / 4 := by
  rcases hr.eq_or_lt with rfl | hr
  · rw [n46_Phi_right hθ0 hθ ε le_rfl, n46_phiR_zero ε θ hθ0 hθ]; simp; positivity
  set w : ℂ := r * cexp (-(θ * I))
  have hre : 0 < w.re := by rw [n46_ray_re]; exact mul_pos hr (n46_cos_pos hθ0 hθ)
  have hn : ‖-cexp (-w)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_one_iff.2 (by linarith)
  have hG : n46_G0 w - n46_G0 0 = -w ^ 2 + (-((π ^ 2 / 12 : ℝ) : ℂ) - V210.Li2 (-cexp (-w))) := by
    rw [n46_G0_zero, n46_G0]
    simp only [not_le.2 hre, ↓reduceIte]
    push_cast; ring
  rw [n46_Phi, hG, mul_add, Complex.add_re, n46_re_I_exp, Complex.neg_re, Complex.neg_im,
    n46_sq_ray_re, n46_sq_ray_im, n46_sin_phi]
  have h2 := n46_re_c_le ε (-((π ^ 2 / 12 : ℝ) : ℂ) - V210.Li2 (-cexp (-w)))
  have h3 : ‖-((π ^ 2 / 12 : ℝ) : ℂ) - V210.Li2 (-cexp (-w))‖ ≤ π ^ 2 / 12 + π ^ 2 / 6 := by
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) (n46_norm_Li2_le hn))
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith

/-- `Φ_ε(−ρ·e^{−iθ}) ≤ −½ρ²·sin φ + π²/4`. -/
theorem n46_left_quad {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π / 4) (ε : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    n46_Phi ε (-(ρ * cexp (-(θ * I)))) ≤ -(ρ ^ 2 * Real.sin (θ + (θ + ε)) / 2) + π ^ 2 / 4 := by
  set w : ℂ := -(ρ * cexp (-(θ * I)))
  have hre : w.re ≤ 0 := by
    simp only [w, Complex.neg_re, n46_ray_re]; have := n46_cos_pos hθ0 hθ; nlinarith
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  have hG : n46_G0 w - n46_G0 0 =
      -(((ρ : ℂ) * cexp (-(θ * I))) ^ 2 / 2) + (V210.Li2 (-cexp w) + ((π ^ 2 / 12 : ℝ) : ℂ)) := by
    rw [n46_G0_zero, n46_G0]
    simp only [hre, ↓reduceIte]
    simp only [w]; ring
  rw [n46_Phi, hG, mul_add, Complex.add_re, n46_re_I_exp, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, n46_sq_ray_re, n46_sq_ray_im, n46_sin_phi]
  have h2 := n46_re_c_le ε (V210.Li2 (-cexp w) + ((π ^ 2 / 12 : ℝ) : ℂ))
  have h3 : ‖V210.Li2 (-cexp w) + ((π ^ 2 / 12 : ℝ) : ℂ)‖ ≤ π ^ 2 / 6 + π ^ 2 / 12 := by
    refine (norm_add_le _ _).trans (add_le_add (n46_norm_Li2_le hn) (le_of_eq ?_))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith

end MockTheta.N46
