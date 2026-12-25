module

public import MockTheta.N71CCRay
public import MockTheta.LemmaP241b
import Mathlib.Tactic

/-!
# Lemma P269 (c) of v218: the ray `Γ_R = {p + re^{iπ/6} : r ≥ 0}`

* `0 ≤ r ≤ 14`: the kernel checks of `N71CCRay.lean`;
* `r ≥ 14`: `f = A₁ + u²/2 − ½Li₂(i·e^{iu})` with `u² = r²e^{iπ/3} + 2pre^{iπ/6} + p²`,
  `|Li₂(z)| ≤ 0.03` (`|z| = e^{−Im u} ≤ e^{−7.3}`), so
  `|f − (r²/2)e^{iπ/3}| ≤ V/2 + |p|²/2 + |p|r + 0.015 ≤ 0.075·r²/2` (`n71_c_far`), which gives
  `|f| ≥ 0.37` and `55° ≤ arg f ≤ 68°` there as well.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N71

open QSeries.Ball QSeries.Ball.CBall

/-- `e^{iπ/6}`. -/
def n71_c_w6 : ℂ := cexp (((Real.pi / 6 : ℝ) : ℂ) * I)

lemma n71_c_w6_sq : n71_c_w6 ^ 2 = 1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I := by
  rw [n71_c_w6, sq, ← Complex.exp_add, ← V189.exp_pi_div_three]
  congr 1; push_cast; ring

lemma n71_c_norm_w6 : ‖n71_c_w6‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma n71_c_norm_p : ‖n71_c_p‖ ≤ 0.479 := by
  have h : ‖n71_c_p‖ ^ 2 ≤ 0.479 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [n71_c_p]; norm_num
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 h

lemma n71_c_w6_im : n71_c_w6.im = 1 / 2 := by
  rw [n71_c_w6, exp_ofReal_mul_I_im, Real.sin_pi_div_six]

/-- **The far part of the ray**: `|f − (r²/2)e^{iπ/3}| ≤ 0.075·r²/2` for `r ≥ 14`. -/
theorem n71_c_far {r : ℝ} (hr : 14 ≤ r) :
    ‖n71_fi (n71_c_p + r * n71_c_w6) - (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I)‖ ≤
      0.075 * (r ^ 2 / 2) := by
  set u := n71_c_p + r * n71_c_w6 with hu
  have him : 7.3 ≤ u.im := by
    simp only [hu, add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, n71_c_w6_im]
    simp only [n71_c_p]; linarith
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
  rw [n71_c_fi_eq hz1]
  have e : V211.A1 + u ^ 2 / 2 - polylogSeries 2 (I * cexp (I * u)) / 2 -
      (r ^ 2 / 2 : ℝ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) =
      V211.A1 + n71_c_p ^ 2 / 2 + n71_c_p * r * n71_c_w6 -
        polylogSeries 2 (I * cexp (I * u)) / 2 := by
    rw [hu, ← n71_c_w6_sq]; push_cast; ring
  rw [e]
  have hA : ‖V211.A1‖ ≤ 0.5075 := by
    rw [V211.A1, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [V210.Vcl_ge])]
    have := V210.Vcl_le'; norm_num; linarith
  have hp := n71_c_norm_p
  have hp2 : ‖n71_c_p ^ 2 / 2‖ ≤ 0.479 ^ 2 / 2 := by
    rw [norm_div, norm_pow]; norm_num
    nlinarith [pow_le_pow_left₀ (norm_nonneg n71_c_p) hp 2]
  have hpr : ‖n71_c_p * r * n71_c_w6‖ ≤ 0.479 * r := by
    rw [norm_mul, norm_mul, n71_c_norm_w6, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right hp (by linarith)
  have hl : ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ ≤ 0.015 := by
    rw [norm_div]; norm_num; linarith
  calc _ ≤ ‖V211.A1 + n71_c_p ^ 2 / 2 + n71_c_p * r * n71_c_w6‖ +
        ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ := norm_sub_le _ _
    _ ≤ ‖V211.A1‖ + ‖n71_c_p ^ 2 / 2‖ + ‖n71_c_p * r * n71_c_w6‖ +
        ‖polylogSeries 2 (I * cexp (I * u)) / 2‖ := by
          gcongr; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by nlinarith

/-- The property of the ray beyond `r = 14`. -/
lemma n71_c_far_prop {r : ℝ} (hr : 14 ≤ r) :
    n71_c_rayProp (n71_fi (n71_c_p + r * n71_c_w6)) := by
  have h := n71_c_far hr
  set w := n71_fi (n71_c_p + r * n71_c_w6)
  set W : ℝ := r ^ 2 / 2 with hW
  have hW0 : 98 ≤ W := by rw [hW]; nlinarith
  set E := w - (W : ℂ) * (1 / 2 + ((√3 / 2 : ℝ) : ℂ) * I) with hE
  have hre : w.re = W / 2 + E.re := by rw [hE]; simp; ring
  have him : w.im = W * (√3 / 2) + E.im := by rw [hE]; simp
  have hEr := abs_le.1 ((abs_re_le_norm E).trans h)
  have hEi := abs_le.1 ((abs_im_le_norm E).trans h)
  have hEn : E.re ^ 2 + E.im ^ 2 ≤ (0.075 * W) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at this
  obtain ⟨s1, s2⟩ := n71_c_sqrt3
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_four
  have hwre : 0 < w.re := by rw [hre]; nlinarith
  have hwim : 0 < w.im := by rw [him]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : W * (√3 / 2) - 0.075 * W ≤ w.im := by rw [him]; linarith
    have h2 : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm w)
    nlinarith
  · obtain ⟨c1, s1'⟩ := n71_c_cs55
    have hc := Real.cos_sq_add_sin_sq (11 / 36 * Real.pi)
    refine n71_c_le_arg hwre (by nlinarith) (by nlinarith) ?_
    rw [hre, him]
    have hc0 : 0 < Real.cos (11 / 36 * Real.pi) := lt_of_lt_of_le (by norm_num [S]) c1
    -- `|sin·Re E − cos·Im E| ≤ |E|`
    have hcs : (Real.sin (11 / 36 * Real.pi) * E.re - Real.cos (11 / 36 * Real.pi) * E.im) ^ 2
        ≤ (0.075 * W) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (11 / 36 * Real.pi) * E.im +
        Real.cos (11 / 36 * Real.pi) * E.re)]
    have hcs' := abs_le_of_sq_le_sq' hcs (by positivity)
    simp only [S] at c1 s1'
    have k1 := mul_le_mul c1 s1 (by norm_num) hc0.le
    have k : 0.075 ≤
        Real.cos (11 / 36 * Real.pi) * (√3 / 2) - Real.sin (11 / 36 * Real.pi) / 2 := by
      norm_num at k1 s1' ⊢; linarith
    have k2 := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ W)
    nlinarith
  · obtain ⟨c1, s1'⟩ := n71_c_cs68
    have hc := Real.cos_sq_add_sin_sq (17 / 45 * Real.pi)
    refine n71_c_arg_le hwre (by nlinarith) (by nlinarith) ?_
    rw [hre, him]
    have hcs : (Real.cos (17 / 45 * Real.pi) * E.im - Real.sin (17 / 45 * Real.pi) * E.re) ^ 2
        ≤ (0.075 * W) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (17 / 45 * Real.pi) * E.im +
        Real.cos (17 / 45 * Real.pi) * E.re)]
    have hcs' := abs_le_of_sq_le_sq' hcs (by positivity)
    have hs0 : 0 < Real.sin (17 / 45 * Real.pi) := lt_of_lt_of_le (by norm_num [S]) s1'
    simp only [S] at c1 s1'
    have k1 := mul_le_mul c1 s2 (Real.sqrt_nonneg 3) (by norm_num)
    have k : 0.075 ≤
        Real.sin (17 / 45 * Real.pi) / 2 - Real.cos (17 / 45 * Real.pi) * (√3 / 2) := by
      norm_num at k1 s1' ⊢; linarith
    have k2 := mul_le_mul_of_nonneg_left k (by linarith : (0 : ℝ) ≤ W)
    have e : Real.cos (17 / 45 * Real.pi) * (W * (√3 / 2) + E.im) -
        Real.sin (17 / 45 * Real.pi) * (W / 2 + E.re) =
        (Real.cos (17 / 45 * Real.pi) * E.im - Real.sin (17 / 45 * Real.pi) * E.re) -
        W * (Real.sin (17 / 45 * Real.pi) / 2 - Real.cos (17 / 45 * Real.pi) * (√3 / 2)) := by
      ring
    linarith [hcs'.2]

/-- **Lemma P269 (c), first part**: on `Γ_R`, `|f| ≥ 0.37` and `55° ≤ arg f ≤ 68°`. -/
theorem n71_c_ray_prop {r : ℝ} (hr : 0 ≤ r) :
    n71_c_rayProp (n71_fi (n71_c_p + r * n71_c_w6)) := by
  have hS := S_pos
  have c3 : ((3 * S : ℤ) : ℝ) = 3 * S := by push_cast; ring
  have c14 : ((14 * S : ℤ) : ℝ) = 14 * S := by push_cast; ring
  rcases le_total r 1 with h1 | h1
  · exact n71_c_rayOK_spec 14 n71_c_ray1 (by rw [Int.cast_zero]; nlinarith) (by nlinarith)
  rcases le_total r 3 with h3 | h3
  · exact n71_c_rayOK_spec 14 n71_c_ray2 (by nlinarith) (by rw [c3]; nlinarith)
  rcases le_total r 14 with h14 | h14
  · exact n71_c_rayOK_spec 14 n71_c_ray3 (by rw [c3]; nlinarith) (by rw [c14]; nlinarith)
  · exact n71_c_far_prop h14

end MockTheta.N71
