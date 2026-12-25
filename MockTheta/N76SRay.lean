module

public import MockTheta.N76SRayCheck
import Mathlib.Tactic

/-!
# v225 Lemma P285 (c): the ray `Γ_R = {p + re^{iπ/6} : r ≥ 0}`

`0 ≤ r ≤ 16`: the kernel checks of `N76SRayCheck`. `r ≥ 16`: `f = (r²/2)e^{iπ/3} + r·pe^{iπ/6} + K`
with `|K| ≤ |A₁| + |p|²/2 + 0.015 ≤ 0.696`; so `|f − (r²/2)e^{iπ/3}| ≤ 0.08·r²/2`, and, since
`Re p − √3·Im p ≤ −0.1258` (the term `r·pe^{iπ/6}` turns `f` to the left), `arg f ≥ π/3`; also
`arg f ≤ 66°`. (The text derives the angles beyond `r = 16` from `|δ| ≤ 0.0789` alone, which
gives only `60° ± 4.6°`.)
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N76

open QSeries.Ball QSeries.Ball.CBall MockTheta.N71

/-! ### The far part `r ≥ 16` -/

lemma n76_ss_p_re : n76_kk_p.re = 0.475371213849 := n76_kk_p_re
lemma n76_ss_p_im : n76_kk_p.im = 0.347123554234 := n76_kk_p_im

lemma n76_ss_norm_p : ‖n76_kk_p‖ ≤ 0.5887 := by
  have h : ‖n76_kk_p‖ ^ 2 ≤ 0.5887 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, n76_ss_p_re, n76_ss_p_im]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h

lemma n76_ss_w6_re : n71_c_w6.re = √3 / 2 := by
  rw [n71_c_w6, exp_ofReal_mul_I_re, Real.cos_pi_div_six]

/-- `f(p + re^{iπ/6}) = (r²/2)e^{iπ/3} + r·pe^{iπ/6} + K`, `|K| ≤ 0.696`, for `r ≥ 16`. -/
lemma n76_ss_far_K {r : ℝ} (hr : 16 ≤ r) : ∃ K : ℂ, ‖K‖ ≤ 0.696 ∧
    n71_fi (n76_kk_p + r * n71_c_w6) =
      (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) + r * (n76_kk_p * n71_c_w6) + K := by
  set u := n76_kk_p + r * n71_c_w6 with hu
  have him : 7.3 ≤ u.im := by
    simp only [hu, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, n71_c_w6_im,
      n76_ss_p_im]
    linarith
  have hz : ‖I * cexp (I * u)‖ = Real.exp (-u.im) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]; simp
  have hq : Real.exp (-u.im) ≤ 1 / 34 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    have := Real.quadratic_le_exp_of_nonneg (x := u.im) (by linarith)
    nlinarith
  have hz1 : ‖I * cexp (I * u)‖ < 1 := by rw [hz]; linarith
  have hL := V210.norm_Li2_le hz1
  have hLi : ‖polylogSeries 2 (I * cexp (I * u))‖ ≤ 0.03 := by
    have e : polylogSeries 2 (I * cexp (I * u)) = V210.Li2 (I * cexp (I * u)) := rfl
    rw [e]; refine hL.trans ?_
    rw [hz]
    have h0 := (Real.exp_pos (-u.im)).le
    have h1 : (1 - Real.exp (-u.im))⁻¹ ≤ 34 / 33 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h2 : Real.exp (-u.im) ^ 2 / 4 * (1 - Real.exp (-u.im))⁻¹ ≤
        (1 / 34) ^ 2 / 4 * (34 / 33) := by
      gcongr
      · have : Real.exp (-u.im) < 1 := by linarith
        have : 0 < 1 - Real.exp (-u.im) := by linarith
        positivity
    linarith
  refine ⟨V211.A1 + n76_kk_p ^ 2 / 2 - polylogSeries 2 (I * cexp (I * u)) / 2, ?_, ?_⟩
  · have hA : ‖V211.A1‖ ≤ 0.5075 := by
      rw [V211.A1, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [V210.Vcl_ge])]
      have := V210.Vcl_le'; norm_num; linarith
    have hp := n76_ss_norm_p
    have hp2 : ‖n76_kk_p ^ 2 / 2‖ ≤ 0.5887 ^ 2 / 2 := by
      rw [norm_div, norm_pow]; norm_num
      nlinarith [pow_le_pow_left₀ (norm_nonneg n76_kk_p) hp 2]
    have hl : ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ ≤ 0.015 := by
      rw [norm_div]; norm_num; linarith
    calc _ ≤ ‖V211.A1 + n76_kk_p ^ 2 / 2‖ + ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ :=
          norm_sub_le _ _
      _ ≤ ‖V211.A1‖ + ‖n76_kk_p ^ 2 / 2‖ + ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 0.696 := by nlinarith
  · rw [n71_c_fi_eq hz1, hu, ← n71_c_w6_sq]; push_cast; ring

/-- **The far part of the ray**: for `r ≥ 16`, `|f − (r²/2)e^{iπ/3}| ≤ 0.08·r²/2` and the
property `n76_ss_rayProp`. -/
theorem n76_ss_far {r : ℝ} (hr : 16 ≤ r) :
    ‖n71_fi (n76_kk_p + r * n71_c_w6) - (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I)‖ ≤
      0.08 * (r ^ 2 / 2) ∧ n76_ss_rayProp (n71_fi (n76_kk_p + r * n71_c_w6)) := by
  obtain ⟨K, hK, hf⟩ := n76_ss_far_K hr
  set w := n71_fi (n76_kk_p + r * n71_c_w6)
  have hp := n76_ss_norm_p
  have hPn : ‖n76_kk_p * n71_c_w6‖ ≤ 0.5887 := by
    rw [norm_mul, n71_c_norm_w6, mul_one]; exact hp
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  have hKr := abs_le.1 ((abs_re_le_norm K).trans hK)
  have hKi := abs_le.1 ((abs_im_le_norm K).trans hK)
  have hPre : (n76_kk_p * n71_c_w6).re = 0.475371213849 * (√3 / 2) - 0.347123554234 / 2 := by
    rw [mul_re, n76_ss_w6_re, n71_c_w6_im, n76_ss_p_re, n76_ss_p_im]; ring
  have hPim : (n76_kk_p * n71_c_w6).im = 0.475371213849 / 2 + 0.347123554234 * (√3 / 2) := by
    rw [mul_im, n76_ss_w6_re, n71_c_w6_im, n76_ss_p_re, n76_ss_p_im]; ring
  have hre : w.re = r ^ 2 / 4 + r * (n76_kk_p * n71_c_w6).re + K.re := by
    rw [hf, add_re, add_re, re_ofReal_mul, re_ofReal_mul]; simp; ring
  have him : w.im = r ^ 2 / 2 * (√3 / 2) + r * (n76_kk_p * n71_c_w6).im + K.im := by
    rw [hf, add_im, add_im, im_ofReal_mul, im_ofReal_mul]; simp
  have hwre : 1 ≤ w.re := by rw [hre, hPre]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf]
    have e : (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) + r * (n76_kk_p * n71_c_w6) + K -
        (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) = r * (n76_kk_p * n71_c_w6) + K := by
      ring
    rw [e]
    have h1 : ‖(r : ℂ) * (n76_kk_p * n71_c_w6)‖ ≤ r * 0.5887 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_left hPn (by linarith)
    calc _ ≤ ‖(r : ℂ) * (n76_kk_p * n71_c_w6)‖ + ‖K‖ := norm_add_le _ _
      _ ≤ _ := by nlinarith
  · exact le_trans (by linarith) ((le_abs_self _).trans (abs_re_le_norm w))
  · -- `arg w ≥ π/3 ≥ 59.7°`
    have hπ := Real.pi_pos
    have h3 : π / 3 ≤ arg w := by
      refine n71_c_le_arg (by linarith) (by linarith) (by linarith) ?_
      rw [Real.sin_pi_div_three, Real.cos_pi_div_three, hre, him, hPre, hPim]
      have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      nlinarith
    linarith
  · refine n71_c_arg_le (by linarith) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) ?_
    obtain ⟨c1, s1'⟩ := n76_ss_cs66
    simp only [S] at c1 s1'
    have hwim0 : 0 ≤ w.im := by rw [him, hPim]; nlinarith
    have a := mul_le_mul_of_nonneg_right c1 hwim0
    have b := mul_le_mul_of_nonneg_right s1' (by linarith : (0 : ℝ) ≤ w.re)
    rw [hre, hPre] at b
    rw [him, hPim] at a
    norm_num at a b
    nlinarith

/-- **Lemma P285 (c)** of v225: on the ray `Γ_R = {p + re^{iπ/6} : r ≥ 0}`, `|f| ≥ 0.468` and
`59.7° ≤ arg f ≤ 66.0°`; for `r ≥ 16`, `f = (r²/2)e^{iπ/3}(1 + δ)` with `|δ| ≤ 0.08`.

Scope: `p = n76_kk_p` (Lemma P285 (b)). The angles beyond `r = 16` use the form of `f` there
(`n76_ss_far`), not only `|δ| ≤ 0.08`.

[formalises: v225 Lemma P285 (c)] -/
theorem n76_lemP285_c {r : ℝ} (hr : 0 ≤ r) :
    0.468 ≤ ‖n71_fi (n76_kk_p + r * n71_c_w6)‖ ∧
    199 / 600 * π ≤ arg (n71_fi (n76_kk_p + r * n71_c_w6)) ∧
    arg (n71_fi (n76_kk_p + r * n71_c_w6)) ≤ 11 / 30 * π ∧
    (16 ≤ r → ∃ δ : ℂ, ‖δ‖ ≤ 0.08 ∧ n71_fi (n76_kk_p + r * n71_c_w6) =
      (r ^ 2 / 2 : ℝ) * cexp (((π / 3 : ℝ) : ℂ) * I) * (1 + δ)) := by
  have hP : n76_ss_rayProp (n71_fi (n76_kk_p + r * n71_c_w6)) := by
    rcases le_total r 16 with h16 | h16
    · exact n76_ss_ray_near hr h16
    · exact (n76_ss_far h16).2
  refine ⟨hP.1, hP.2.1, hP.2.2, fun h16 ↦ ?_⟩
  have he : cexp (((π / 3 : ℝ) : ℂ) * I) = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    push_cast; ring
  set c : ℂ := (r ^ 2 / 2 : ℝ) * cexp (((π / 3 : ℝ) : ℂ) * I) with hc
  have hr2 : 0 < r ^ 2 / 2 := by positivity
  have hcn : ‖c‖ = r ^ 2 / 2 := by
    rw [hc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr2.le]
  have hc0 : c ≠ 0 := by rw [← norm_ne_zero_iff, hcn]; exact hr2.ne'
  refine ⟨(n71_fi (n76_kk_p + r * n71_c_w6) - c) / c, ?_, ?_⟩
  · rw [norm_div, hcn, div_le_iff₀ hr2]
    have := (n76_ss_far h16).1
    rw [← he] at this
    exact this
  · field_simp; ring

end MockTheta.N76
