module

public import MockTheta.N75C2Morse
import Mathlib.Tactic

/-!
# v222 Lemma P281: the rectangle `G′ = [−1.54, 0.75] × [−1.4, 1.2]`

* (a) `f = A₁ − Φ_i` is holomorphic on the strip `−π/2 < Re u < 3π/2 ⊃ Ḡ′`, `|f′| ≤ 6` on `Ḡ′`
  (`n75_c2_norm_fD_le`, from `0.0168 ≤ |1 − e^{iû}| ≤ 8.4`), `|f| ≥ 0.482` on `∂G′`, and `x₀` is
  the only zero of `f` in `Ḡ′`, a double zero (`N75C2Zeros`);
* (b) the coordinate `𝗌` with `𝗌² = 2f` on `G′` and its inverse `u(𝗌)` on `|𝗌|²/2 < 0.482`
  (`N75C2Morse`), which continues the inverse of Lemma P248 (b) of v212;
* (c) the nearest point of `2πℤ` to `û` is `0`, `|û| ≥ 0.0307`, `π|û| + |f(u)| ≥ 0.5`.
-/

@[expose] public section

open Complex Set Metric Filter Topology

noncomputable section

namespace MockTheta.N75

open MockTheta.N71

/-! ### `|f′| ≤ 6` on `Ḡ′` -/

lemma n75_c2_exp_two_le : Real.exp 2 ≤ 7.39 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

lemma n75_c2_exp_nine_ge : 8000 ≤ Real.exp 9.2 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
  have h9 : 8000 ≤ Real.exp 9 := by
    rw [e]
    have : (2.7182818283 : ℝ) ^ 9 ≤ Real.exp 1 ^ 9 := pow_le_pow_left₀ (by norm_num) h.le 9
    nlinarith
  exact h9.trans (Real.exp_le_exp.2 (by norm_num))

lemma n75_c2_cos_le {x : ℝ} (h0 : 0.0307 ≤ x) (h1 : x ≤ Real.pi) : Real.cos x ≤ 1 - 0.00047 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0.0307) h1 h0
  have hb := Real.cos_bound (x := 0.0307) (by norm_num [abs_of_pos])
  rw [abs_le] at hb
  norm_num [abs_of_pos] at hb
  linarith [hb.2]

/-- `e^{−9.2} ≤ |1 − e^{iû}|² ≤ e^{9.2}` on `Ḡ′`. -/
lemma n75_c2_one_sub_bounds {u : ℂ} (hu : u ∈ n75_c2_Gbar) :
    Real.exp (-9.2) ≤ ‖1 - cexp (I * (u + ((Real.pi / 2 : ℝ) : ℂ)))‖ ^ 2 ∧
      ‖1 - cexp (I * (u + ((Real.pi / 2 : ℝ) : ℂ)))‖ ^ 2 ≤ Real.exp 9.2 := by
  obtain ⟨hr, -⟩ := n75_c2_hat_bounds hu
  obtain ⟨h1, h2, h3, h4⟩ := hu
  set w := u + ((Real.pi / 2 : ℝ) : ℂ)
  have hpi := Real.pi_gt_d6
  have hwre : w.re = u.re + Real.pi / 2 := by simp [w]
  have hwim : w.im = u.im := by simp [w]
  set a := Real.exp (-w.im)
  have ha0 : 0 < a := Real.exp_pos _
  have hz : cexp (I * w) = ⟨a * Real.cos w.re, a * Real.sin w.re⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, a]
  have hn : ‖1 - cexp (I * w)‖ ^ 2 = 1 - 2 * a * Real.cos w.re + a ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    simp only [sub_re, one_re, sub_im, one_im, zero_sub]
    have := Real.sin_sq_add_cos_sq w.re
    nlinarith
  have hE := n75_c2_exp_two_le
  have hE9 := n75_c2_exp_nine_ge
  have ha1 : a ≤ 7.39 := by
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    rw [hwim]; linarith
  have ha2 : 1 / 7.39 ≤ a := by
    have h12 : Real.exp (w.im) ≤ 7.39 := le_trans (Real.exp_le_exp.2 (by rw [hwim]; linarith)) hE
    have e : a = (Real.exp w.im)⁻¹ := by simp only [a, Real.exp_neg]
    rw [e, one_div]
    exact inv_anti₀ (Real.exp_pos _) h12
  have hc := n75_c2_cos_le (x := w.re) (by linarith) (by rw [hwre]; linarith)
  have hcos1 := Real.neg_one_le_cos w.re
  rw [hn]
  constructor
  · have h91 : Real.exp (-9.2) ≤ 1 / 8000 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hE9
    nlinarith [sq_nonneg (1 - a)]
  · nlinarith

lemma n75_c2_fD_eq (u : ℂ) :
    n71_b_fD u = u + I / 2 * Complex.log (1 - cexp (I * (u + ((Real.pi / 2 : ℝ) : ℂ)))) := by
  rw [n71_b_fD, V189.PhiI', V211.I_mul_cexp]; push_cast; ring

/-- `|f′| ≤ 6` on `Ḡ′`. -/
theorem n75_c2_norm_fD_le {u : ℂ} (hu : u ∈ n75_c2_Gbar) : ‖n71_b_fD u‖ ≤ 6 := by
  obtain ⟨hlo, hhi⟩ := n75_c2_one_sub_bounds hu
  set w := 1 - cexp (I * (u + ((Real.pi / 2 : ℝ) : ℂ)))
  have hw0 : 0 < ‖w‖ := by
    have : 0 < ‖w‖ ^ 2 := lt_of_lt_of_le (Real.exp_pos _) hlo
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by rw [← h] at this; norm_num at this)
  have hlog2 : |Real.log (‖w‖ ^ 2)| ≤ 9.2 := by
    rw [abs_le]; constructor
    · rw [Real.le_log_iff_exp_le (by positivity)]; exact hlo
    · rw [Real.log_le_iff_le_exp (by positivity)]; exact hhi
  have hlog : |Real.log ‖w‖| ≤ 4.6 := by
    rw [Real.log_pow] at hlog2; push_cast at hlog2
    rw [abs_mul] at hlog2; norm_num at hlog2; linarith
  have hL : ‖Complex.log w‖ ≤ 4.6 + Real.pi := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.log_re, Complex.log_im]
    exact add_le_add hlog (Complex.abs_arg_le_pi w)
  have hU : ‖u‖ ≤ 2.082 := by
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have hsq : ‖u‖ ^ 2 ≤ 2.082 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 hsq
  rw [n75_c2_fD_eq]
  have hpi := Real.pi_lt_d2
  calc ‖u + I / 2 * Complex.log w‖ ≤ ‖u‖ + ‖I / 2 * Complex.log w‖ := norm_add_le _ _
    _ = ‖u‖ + ‖Complex.log w‖ / 2 := by
        rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat]; ring
    _ ≤ 6 := by linarith

/-! ### Lemma P281 -/

/-- **Lemma P281** of v222 (computer-assisted: the certificates of `N75C2Zeros`).

(a) `f = A₁ − Φ_i` (`n71_fi`) is holomorphic on the open strip `−π/2 < Re u < 3π/2`, which
contains `Ḡ′ = [−1.54, 0.75] × [−1.4, 1.2]`, with `f′ = n71_b_fD`; `|f′| ≤ 6` on `Ḡ′`;
`|f| ≥ 0.482` on `∂G′`; `x₀ = −π/6` is the only zero of `f` in `Ḡ′`, and `f′(x₀) = 0`,
`f″(x₀) = (3 + i√3)/4 ≠ 0`. (b) There are `𝗌` holomorphic on `G′` with `𝗌² = 2f`, `𝗌(x₀) = 0`,
`𝗌′(x₀) = (√3/2)^{1/2}e^{iπ/12}`, and `u` holomorphic on `|𝗌| < (2·0.482)^{1/2}` with values in
`G′`, `𝗌(u(𝗌)) = 𝗌` (so `f(u(𝗌)) = 𝗌²/2`), `u(0) = x₀`, `u(𝗌(w)) = w` for every `w ∈ G′` with
`|f(w)| < 0.482` (so `𝗌` maps `{w ∈ G′ : |f(w)| < 0.482}` one-to-one onto the disc), and `u`
continues every inverse of Lemma P248 (b) of v212 (`n71_MorseInv ρ`, `ρ ≤ 0.482`).
(c) For `u ∈ Ḡ′`, `û = u + π/2`: `dist(û, 2πℤ) = |û|`, `|û| ≥ 0.0307` and `π|û| + |f(u)| ≥ 0.5`.

Scope: `f` is `A₁ − Φ_i` with the continuation `Li2c` of `Li₂`. Hypotheses that differ: the
winding number 2 of `f` along `∂G′` is not stated (Mathlib has no winding numbers); its use in
the text, that `x₀` is the only zero of `f` in `G′`, is certified directly (quadtree with the disc
`|u − x₀| ≤ 0.86` of v212), and the argument principle for `𝗌` is replaced by a covering argument
(`QSeries.Analytic.pli_exists_inverse_conn`) with `f′ ≠ 0` off `x₀` (`n71_b_fD_ne`).
Not formalised: nothing else.
[formalises: v222 Lemma P281 (a, b and c, with the winding number replaced by the zero count)] -/
theorem n75_c2_P281 :
    (n75_c2_Gbar ⊆ n71_b_strip ∧ IsOpen n71_b_strip ∧ DifferentiableOn ℂ n71_fi n71_b_strip) ∧
    (∀ u ∈ n75_c2_Gbar, HasDerivAt n71_fi (n71_b_fD u) u ∧ ‖n71_b_fD u‖ ≤ 6) ∧
    (∀ u ∈ n75_c2_Gbar, u ∉ n75_c2_G → 0.482 ≤ ‖n71_fi u‖) ∧
    (∀ u ∈ n75_c2_Gbar, n71_fi u = 0 ↔ u = n71_b_x0) ∧
    n71_b_fD n71_b_x0 = 0 ∧ HasDerivAt n71_b_fD ((3 + (√3 : ℝ) * I) / 4) n71_b_x0 ∧
    (∃ σ u : ℂ → ℂ, DifferentiableOn ℂ σ n75_c2_G ∧ (∀ w, σ w ^ 2 = 2 * n71_fi w) ∧
      σ n71_b_x0 = 0 ∧
      HasDerivAt σ (((√(√3 / 2) : ℝ) : ℂ) * cexp (((Real.pi / 12 : ℝ) : ℂ) * I)) n71_b_x0 ∧
      DifferentiableOn ℂ u (ball 0 (√(2 * 0.482))) ∧
      MapsTo u (ball 0 (√(2 * 0.482))) n75_c2_G ∧
      (∀ s ∈ ball (0 : ℂ) (√(2 * 0.482)), σ (u s) = s ∧ n71_fi (u s) = s ^ 2 / 2) ∧
      u 0 = n71_b_x0 ∧
      (∀ w ∈ n75_c2_G, ‖n71_fi w‖ < 0.482 → u (σ w) = w) ∧
      (∀ (ρ : ℝ) (M : n71_MorseInv ρ), ρ ≤ 0.482 → ∀ s ∈ ball (0 : ℂ) (√(2 * ρ)),
        u s = M.u s)) ∧
    (∀ u ∈ n75_c2_Gbar,
      Metric.infDist (u + ((Real.pi / 2 : ℝ) : ℂ)) V210.S2pi = ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ ∧
      0.0307 ≤ ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ ∧
      1 / 2 ≤ Real.pi * ‖u + ((Real.pi / 2 : ℝ) : ℂ)‖ + ‖n71_fi u‖) := by
  refine ⟨⟨fun _ hu ↦ n75_c2_Gbar_strip hu, n71_b_isOpen_strip, n71_b_differentiableOn_fi⟩,
    fun u hu ↦ ⟨n71_b_hasDerivAt_fi (n75_c2_Gbar_strip hu), n75_c2_norm_fD_le hu⟩,
    fun _ hu hG ↦ n75_c2_bdry hu hG, fun _ hu ↦ n75_c2_zero_iff hu, n71_b_fD_zero_x0,
    n71_b_f2_x0, ⟨n75_c2_sg, n75_c2_U, n75_c2_sg_diff, n75_c2_sg_sq, n75_c2_sg_x0, ?_,
      n75_c2_U_diff, fun _ hs ↦ (n75_c2_U_E hs).1, fun s hs ↦ ⟨n75_c2_sg_U hs, n75_c2_f_U hs⟩,
      n75_c2_U_zero, fun w hw hf ↦ n75_c2_U_sg ⟨hw, hf⟩,
      fun ρ M hρ ↦ n75_c2_U_eq_P248 M hρ⟩, fun u hu ↦ ?_⟩
  · rw [← N48.n48_fcc_eq]; exact n75_c2_sg_d0
  · obtain ⟨hr, hn⟩ := n75_c2_hat_bounds hu
    have hpi := Real.pi_gt_three
    refine ⟨V210.infDist_S2pi (by linarith), ?_, n75_c2_branch hu⟩
    have := Complex.re_le_norm (u + ((Real.pi / 2 : ℝ) : ℂ))
    linarith

end MockTheta.N75
