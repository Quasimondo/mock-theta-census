module

public import MockTheta.N77EH2ABranch
public import MockTheta.N77EHPaths
public import MockTheta.N77EH2CModel
import Mathlib.Tactic

/-!
# v225, Lemma P286, step 5: the lift `u_−([w, v])` lies in `Im u ≤ 0` when `arg w < φ`

`w = f(x⁻)`, `v = γe^{iφ}`, `ξ_l = w + l(v − w)`, the path `l ↦ u(−(2ξ_l)^{1/2})`, `0 ≤ l ≤ 1`
(principal root), for a Morse coordinate with `ρ ≥ 0.482`:

* `n77_e_hgp2f_deriv_real`: for `x_♭ ≤ x < x₀`, `f′(x)` has `Re f′(x) = (3/4)(x − x₀) < 0` and
  `Im f′(x) = ½log(2 sin(x̂/2)) ≤ 0` (fact (ii) of v218, from fact (i) and `Cl₂′`);
* `n77_e_hgp2f_path_deriv`: the path has the derivative `(v − w)/f′(x⁻)` at `l = 0`
  (`f(u(𝗌)) = 𝗌²/2` gives `f′(x⁻)u′(𝗌₀) = 𝗌₀`, `𝗌₀ = −(2w)^{1/2}`);
* `n77_e_hgp2f_lower`: if `arg w < φ`, the path lies in `Im u ≤ 0`. Its imaginary part vanishes at
  `l = 0` (the left branch `u(−(2f(x⁻))^{1/2}) = x⁻`), has the derivative
  `Im((v − w)/f′(x⁻)) = Im(v − w)(Re f′ + σ Im f′)/|f′|² < 0` there
  (`Re(e^{−iφ}(v − w)) = 0`, `Im(v − w) > 0` from `arg w < φ`), and does not vanish for
  `l > 0` (a real point `x` of the path has `g(x) = γ`; `x > x₀` is excluded by
  `Re σ(x) > 0`, `x = x₀` by `f(x₀) = 0`, `x < x₀` gives `x = x⁻` and `l = 0`); so it is
  negative on `(0, 1]` (sign persistence).
-/

@[expose] public section

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N75 MockTheta.N76

open MockTheta.V189

/-- Fact (ii): `Re f′(x) < 0`, `Im f′(x) ≤ 0` for real `x_♭ ≤ x < x₀`. -/
lemma n77_e_hgp2f_deriv_real {x : ℝ} (h1 : n77_e_xb ≤ x) (h2 : x < n71_gp_x0) {F : ℂ}
    (hF : HasDerivAt n71_fi F x) : F.re < 0 ∧ F.im ≤ 0 := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  rw [n77_e_xb] at h1
  rw [n71_gp_x0] at h2
  have hr : HasDerivAt (fun y : ℝ ↦ n71_fi (y : ℂ)) F x := hF.comp_ofReal
  have hre := n71_c2_re_hasDerivAt hr
  have him := n77_e_hgp2a_im_hasDerivAt hr
  have hU : ∀ᶠ y in 𝓝 x, y ∈ Ioo (-(π / 2)) (3 * π / 2) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hre2 : HasDerivAt (fun y : ℝ ↦ 3 / 8 * (y + π / 6) ^ 2) (3 / 4 * (x + π / 6)) x := by
    have := (((hasDerivAt_id' x).add_const (π / 6)).pow 2).const_mul (3 / 8 : ℝ)
    convert this using 1; simp; ring
  have e1 : F.re = 3 / 4 * (x + π / 6) := by
    refine hre.unique (hre2.congr_of_eventuallyEq ?_)
    filter_upwards [hU] with y hy
    exact (n71_c2_fi_re_im hy.1 hy.2).1
  have hx0 : 0 < x + π / 2 := by linarith
  have hx1 : x + π / 2 < 2 * π := by linarith
  have him2 : HasDerivAt (fun y : ℝ ↦ (V210.Vcl - Cl2 (y + π / 2)) / 2)
      (- -Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2) x :=
    (((hasDerivAt_Cl2 hx0 hx1).comp_add_const x (π / 2)).const_sub V210.Vcl).div_const 2
  have e2 : F.im = - -Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2 := by
    refine him.unique (him2.congr_of_eventuallyEq ?_)
    filter_upwards [hU] with y hy
    exact (n71_c2_fi_re_im hy.1 hy.2).2
  refine ⟨by rw [e1]; linarith, ?_⟩
  rw [e2]
  have hs0 : 0 ≤ Real.sin ((x + π / 2) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hs1 : Real.sin ((x + π / 2) / 2) ≤ 1 / 2 := by
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := (x + π / 2) / 2) (y := π / 6)
      (by linarith) (by linarith) (by linarith)
    rwa [Real.sin_pi_div_six] at this
  have hl : Real.log (2 * Real.sin ((x + π / 2) / 2)) ≤ 0 :=
    Real.log_nonpos (by positivity) (by linarith)
  linarith

/-- `2(w + z(v − w))` is in the slit plane when `Re(w + z(v − w)) > 0`. -/
lemma n77_e_hgp2f_slit {ξ : ℂ} (h : 0 < ξ.re) : 2 * ξ ∈ slitPlane := by
  left; simpa using h

/-- The derivative of `z ↦ (2(w + z(v − w)))^{1/2}`. -/
lemma n77_e_hgp2f_sqrt_deriv {w v z : ℂ} (h : 0 < (w + z * (v - w)).re) :
    HasDerivAt (fun z : ℂ ↦ (2 * (w + z * (v - w))) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (2 * (w + z * (v - w))) ^ ((1 / 2 : ℂ) - 1) * (2 * (v - w))) z := by
  have hin : HasDerivAt (fun z : ℂ ↦ 2 * (w + z * (v - w))) (2 * (v - w)) z := by
    have := (((hasDerivAt_id z).mul_const (v - w)).const_add w).const_mul (2 : ℂ)
    simpa using this
  exact hin.cpow_const (n77_e_hgp2f_slit h)

/-- The path `l ↦ u(−(2ξ_l)^{1/2})` has the derivative `(v − w)/f′(x)` at `0`, where
`w = f(x)`, `u(−(2w)^{1/2}) = x`. -/
lemma n77_e_hgp2f_path_deriv {ρ : ℝ} (hρ : 0.482 ≤ ρ) (M : n77_e_MorseInv ρ) {w v : ℂ} {x : ℝ}
    (hwn : ‖w‖ ≤ 0.4790) (hwre : 0 < w.re) (hw : n71_fi x = w)
    (hleft : M.u (-(2 * w) ^ (1 / 2 : ℂ)) = x) {F : ℂ} (hF : HasDerivAt n71_fi F x)
    (hF0 : F ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ M.u (-(2 * (w + z * (v - w))) ^ (1 / 2 : ℂ))) ((v - w) / F) 0 := by
  set q := (2 * w) ^ (1 / 2 : ℂ) with hq
  have hsq : (-q) ^ 2 = 2 * w := by rw [neg_sq, hq, n77_e_hgp_sq_half]
  have hq0 : q ≠ 0 := by
    intro h0
    have : (2 * w) = 0 := by rw [← hsq, h0]; ring
    have : w = 0 := by linear_combination this / 2
    rw [this, zero_re] at hwre; exact lt_irrefl _ hwre
  obtain ⟨hball, -, -⟩ := n77_e_hgp_lift_pt hρ M hwn hsq
  have hU : HasDerivAt M.u (deriv M.u (-q)) (-q) :=
    (M.diff.differentiableAt (isOpen_ball.mem_nhds hball)).hasDerivAt
  -- `f′(x)·u′(−q) = −q`
  have hcomp : HasDerivAt (fun s ↦ n71_fi (M.u s)) (F * deriv M.u (-q)) (-q) :=
    hF.comp_of_eq (-q) hU (by rw [hleft])
  have hsq2 : HasDerivAt (fun s : ℂ ↦ s ^ 2 / 2) (-q) (-q) := by
    have := ((hasDerivAt_id' (-q)).pow 2).div_const (2 : ℂ)
    convert this using 1; simp; ring
  have hkey : F * deriv M.u (-q) = -q := by
    refine hcomp.unique (hsq2.congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_ball.mem_nhds hball] with s hs
    exact M.eq s hs
  -- the path
  have h0 : 0 < (w + (0 : ℂ) * (v - w)).re := by simpa using hwre
  have hP := (n77_e_hgp2f_sqrt_deriv (v := v) h0).neg
  have hc := hU.comp_of_eq (0 : ℂ) hP (by simp [hq])
  have hc' : HasDerivAt (fun z : ℂ ↦ M.u (-(2 * (w + z * (v - w))) ^ (1 / 2 : ℂ)))
      (deriv M.u (-q) * -((1 / 2 : ℂ) * (2 * (w + (0 : ℂ) * (v - w))) ^ ((1 / 2 : ℂ) - 1) *
        (2 * (v - w)))) 0 := hc
  convert hc' using 1
  have hpow : (2 * (w + (0 : ℂ) * (v - w))) ^ ((1 / 2 : ℂ) - 1) = q⁻¹ := by
    rw [zero_mul, add_zero, show (1 / 2 : ℂ) - 1 = -(1 / 2) by norm_num, Complex.cpow_neg]
  rw [hpow]
  field_simp
  linear_combination (v - w) * hkey

/-- `Im w < σ·Re w` when `Re w > 0` and `arg w < arctan σ`. -/
lemma n77_e_hgp2f_im_lt {w : ℂ} (hw : 0 < w.re) {σ : ℝ} (h : arg w < Real.arctan σ) :
    w.im < σ * w.re := by
  have ha : |arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
  have h1 := Real.strictMonoOn_tan ⟨(abs_lt.1 ha).1, (abs_lt.1 ha).2⟩
    ⟨Real.neg_pi_div_two_lt_arctan σ, Real.arctan_lt_pi_div_two σ⟩ h
  rw [Real.tan_arctan, Complex.tan_arg, div_lt_iff₀ hw] at h1
  linarith

/-- `f(x₀) = 0`. -/
lemma n77_e_hgp2f_fi_x0 {ρ : ℝ} (hρ : 0 < ρ) (M : n77_e_MorseInv ρ) :
    n71_fi ((-(π / 6) : ℝ) : ℂ) = 0 := by
  have hρ0 : 0 < √(2 * ρ) := Real.sqrt_pos.2 (by linarith)
  have h := M.eq 0 (mem_ball_self hρ0)
  rw [M.zero] at h
  simpa using h

/-- **The lower lift** (step 5 of the proof of Lemma P286, the case `arg w < φ`): the path
`l ↦ u(−(2(w + l(v − w)))^{1/2})`, `0 ≤ l ≤ 1`, lies in `Im u ≤ 0`, for a Morse coordinate with
`ρ ≥ 0.482`. -/
theorem n77_e_hgp2f_lower {ρ : ℝ} (hρ : 0.482 ≤ ρ)
    (M : n77_e_MorseInv ρ) :
    ∀ σ : ℝ, 0.35 ≤ σ → σ ≤ 20 → arg (n77_e_w σ) < Real.arctan σ →
      ∀ l ∈ Icc (0 : ℝ) 1,
        (M.u (-(2 * (n77_e_w σ + l * (n77_e_v σ - n77_e_w σ))) ^ (1 / 2 : ℂ))).im ≤ 0 := by
  intro σ hσ0 hσ1 harg
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  obtain ⟨hxb, hx0, hga, -, huniq⟩ := n77_e_hgp2a_xm_spec hσ0 hσ1
  set a := n77_e_xm σ with ha
  set w := n77_e_w σ with hwdef
  set v := n77_e_v σ with hvdef
  have hw : n71_fi a = w := rfl
  have hwn : ‖w‖ ≤ 0.4790 := n77_e_hgp2a_norm_le hxb.le hx0.le
  have hleft : M.u (-(2 * w) ^ (1 / 2 : ℂ)) = a := n77_e_hgp2a_left hρ M hxb.le hx0
  have hxb' : -1.47 ≤ a := by have := hxb.le; rwa [n77_e_xb] at this
  have hx0' : a < -(π / 6) := by have := hx0; rwa [n71_gp_x0] at this
  have hwre : 0 < w.re := by
    rw [← hw, (n71_c2_fi_re_im (x := a) (by linarith) (by linarith)).1]
    have : a + π / 6 ≠ 0 := by intro h; linarith
    positivity
  obtain ⟨hvn, hvarg, hvre, hvrot⟩ := n77_e_hgp_v_facts hσ0 hσ1
  have hγ := n77_e_hgam_pos σ
  -- the data along the path
  have hξre : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → 0 < (w + (l : ℂ) * (v - w)).re := by
    intro l hl0 hl1
    have : (w + (l : ℂ) * (v - w)).re = (1 - l) * w.re + l * v.re := by simp; ring
    rw [this]
    rcases eq_or_lt_of_le hl1 with h | h
    · subst h; simpa using hvre
    · have := mul_pos (by linarith : 0 < 1 - l) hwre
      nlinarith
  have hball : ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      -(2 * (w + (l : ℂ) * (v - w))) ^ (1 / 2 : ℂ) ∈ ball (0 : ℂ) √(2 * ρ) ∧
      M.u (-(2 * (w + (l : ℂ) * (v - w))) ^ (1 / 2 : ℂ)) ∈ n76_kk_Gpp ∧
      n71_fi (M.u (-(2 * (w + (l : ℂ) * (v - w))) ^ (1 / 2 : ℂ))) = w + l * (v - w) := by
    intro l hl0 hl1
    exact n77_e_hgp_lift_pt hρ M (n77_e_hgp_norm_seg hwn hvn hl0 hl1)
      (by rw [neg_sq, n77_e_hgp_sq_half])
  -- `f′(x⁻)`
  have hR : (a : ℂ) ∈ n77_e_hgp2c_R := by
    rw [n77_e_hgp2c_R]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have hF := n77_e_hgp2c_hasDerivAt_fi hR
  set F := -V189.PhiI' (a : ℂ) with hFdef
  obtain ⟨hFre, hFim⟩ := n77_e_hgp2f_deriv_real hxb.le hx0 hF
  have hF0 : F ≠ 0 := fun h ↦ by rw [h, zero_re] at hFre; exact lt_irrefl _ hFre
  -- the sign of the derivative
  set δ := v - w with hδ
  have hm0 : 0 < √(1 + σ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hδ1 : δ.re + σ * δ.im = 0 := by
    have h1 := n71_c2_rot_arctan σ v
    have h2 := n71_c2_rot_arctan σ w
    rw [hvrot] at h1
    have h3 : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * w).re = n76_ss_gam σ := by
      rw [← hw]; exact hga
    rw [h3] at h2
    have : 1 / √(1 + σ ^ 2) * (δ.re + σ * δ.im) = 0 := by
      rw [hδ, sub_re, sub_im]
      have e : 1 / √(1 + σ ^ 2) * (v.re - w.re + σ * (v.im - w.im)) =
          (1 / √(1 + σ ^ 2) * v.re + σ / √(1 + σ ^ 2) * v.im) -
          (1 / √(1 + σ ^ 2) * w.re + σ / √(1 + σ ^ 2) * w.im) := by ring
      rw [e]; linarith
    rcases mul_eq_zero.1 this with h | h
    · exfalso; have : 0 < 1 / √(1 + σ ^ 2) := by positivity
      linarith
    · exact h
  have hv1 : v.im = σ * v.re := by
    rw [hvdef, n77_e_v]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im, Real.cos_arctan, Real.sin_arctan]
    ring
  have hw1 := n77_e_hgp2f_im_lt hwre harg
  have hδ2 : 0 < δ.im := by
    have h3 : 0 < δ.im - σ * δ.re := by rw [hδ, sub_im, sub_re]; nlinarith
    have : δ.re = -(σ * δ.im) := by linarith
    rw [this] at h3
    nlinarith [sq_nonneg σ]
  have hdneg : ((v - w) / F).im < 0 := by
    rw [Complex.div_im, ← hδ]
    have hn : 0 < Complex.normSq F := Complex.normSq_pos.2 hF0
    have hσ : 0 < σ := by linarith
    have : δ.im * F.re / Complex.normSq F - δ.re * F.im / Complex.normSq F =
        δ.im * (F.re + σ * F.im) / Complex.normSq F := by
      rw [show δ.re = -(σ * δ.im) by linarith]; ring
    rw [this]
    apply div_neg_of_neg_of_pos _ hn
    apply mul_neg_of_pos_of_neg hδ2
    nlinarith
  -- the path and its imaginary part
  set E : ℂ → ℂ := fun z ↦ M.u (-(2 * (w + z * (v - w))) ^ (1 / 2 : ℂ)) with hE
  set h : ℝ → ℝ := fun l ↦ (E l).im with hh
  have hEd := n77_e_hgp2f_path_deriv (v := v) hρ M hwn hwre hw hleft hF hF0
  have hhd : HasDerivAt h ((v - w) / F).im 0 := by
    have hEd' : HasDerivAt E ((v - w) / F) ((0 : ℝ) : ℂ) := by rw [ofReal_zero]; exact hEd
    exact n77_e_hgp2a_im_hasDerivAt hEd'.comp_ofReal
  have hcont : ContinuousOn h (Icc 0 1) := by
    intro l hl
    have hs := n77_e_hgp2f_sqrt_deriv (w := w) (v := v) (hξre l hl.1 hl.2)
    obtain ⟨hb, -, -⟩ := hball l hl.1 hl.2
    have hU : ContinuousAt M.u (-(2 * (w + (l : ℂ) * (v - w))) ^ (1 / 2 : ℂ)) :=
      (M.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
    have hc : ContinuousAt (fun y : ℝ ↦ -(2 * (w + (y : ℂ) * (v - w))) ^ (1 / 2 : ℂ)) l :=
      (hs.continuousAt.comp continuous_ofReal.continuousAt).neg
    have h2 := ContinuousAt.comp (g := M.u)
      (f := fun y : ℝ ↦ -(2 * (w + (y : ℂ) * (v - w))) ^ (1 / 2 : ℂ)) hU hc
    exact (continuous_im.continuousAt.comp h2).continuousWithinAt
  have h0 : h 0 = 0 := by
    simp only [hh, hE, ofReal_zero, zero_mul, add_zero]
    rw [hleft]; simp
  have hne : ∀ l ∈ Ioc (0 : ℝ) 1, h l ≠ 0 := by
    intro l hl him
    obtain ⟨hb, hG, hf⟩ := hball l hl.1.le hl.2
    set U := M.u (-(2 * (w + (l : ℂ) * (v - w))) ^ (1 / 2 : ℂ)) with hUdef
    have hUr : U = ((U.re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using him)
    set x := U.re
    have hx1 : -1.54 < x := hG.1
    have hx2 : x < 0.75 := hG.2.1
    have hfx : n71_fi x = w + l * (v - w) := by rw [← hUr]; exact hf
    have hsg := n77_e_hgp2a_sg_u M hb
    rw [← hUdef, hUr] at hsg
    have hgx : n71_gp_g σ x = n76_ss_gam σ := by
      rw [n71_gp_g, hfx, n77_e_hgp_rot_seg, hvrot]
      have h3 : (cexp (-((Real.arctan σ : ℝ) : ℂ) * I) * w).re = n76_ss_gam σ := by
        rw [← hw]; exact hga
      rw [h3]; ring
    rcases lt_trichotomy x (-(π / 6)) with hlt | heq | hgt
    · have := huniq x hx1 (by rw [n71_gp_x0]; exact hlt) hgx
      rw [this, hw] at hfx
      have : (l : ℂ) * (v - w) = 0 := by linear_combination -hfx
      rcases mul_eq_zero.1 this with h1 | h1
      · exact hl.1.ne' (by exact_mod_cast h1)
      · have hv : n77_e_v σ = w := sub_eq_zero.1 h1
        rw [hv] at hvarg; linarith
    · have h3 := n77_e_hgp2f_fi_x0 (by linarith) M
      rw [← heq, hfx] at h3
      have : n71_gp_g σ x = 0 := by rw [n71_gp_g, hfx, h3]; simp
      linarith
    · have h1 := n77_e_hgp2a_sg_re_right hgt hx2
      rw [hsg, neg_re] at h1
      linarith [n77_e_hgp2a_sqrt_re (2 * (w + (l : ℂ) * (v - w)))]
  have hneg := QSeries.Analytic.neg_of_hasDerivWithinAt_of_ne_zero hcont h0
    hhd.hasDerivWithinAt hdneg hne
  intro l hl
  rcases eq_or_lt_of_le hl.1 with h1 | h1
  · subst h1
    have := h0; simp only [hh, hE] at this; exact this.le
  · exact (hneg l ⟨h1, hl.2⟩).le

end MockTheta.N77
