module

public import QSeries.Analytic.Faddeev
public import QSeries.Analytic.SinhFourier
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# Faddeev's integral equals the product formula of the quantum dilogarithm
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

variable {x w : ℂ} {c : ℝ}

/-- Faddeev's integrand is integrable on its domain. -/
theorem integrable_fad (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    (hw : |w.im| < π * (1 + x.re)) :
    Integrable (fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / fadDen x c t) := by
  obtain ⟨r, hr, κ, hκ, hb⟩ := fadDen_lower (l := (|w.im| + π * (1 + x.re)) / 2) hx hc hc1 hcx
    (by linarith)
  exact (fadInt_bound hc hc1 hcx hκ (hb x (mem_closedBall_self hr.le)).2.2
    (by linarith)).1

lemma fad_sigma_ne (c t : ℝ) (hc : 0 < c) : (t : ℂ) + c * I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h; simp at this; linarith

lemma abs_add_sub_lt {u v a : ℝ} (hv : 0 ≤ v) (hu : |u| < a) :
    |u - v| < a + v ∧ |u + v| < a + v := by
  constructor
  · calc |u - v| ≤ |u| + |v| := abs_sub _ _
      _ < a + v := by rw [abs_of_nonneg hv]; linarith
  · calc |u + v| ≤ |u| + |v| := abs_add_le _ _
      _ < a + v := by rw [abs_of_nonneg hv]; linarith

lemma fad_integrand_shift_x (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re) (t : ℝ) :
    cexp (-(I * (w - π * I * x) * (t + c * I))) / fadDen x c t -
      cexp (-(I * (w + π * I * x) * (t + c * I))) / fadDen x c t =
      -(cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * 1 * (t + c * I)))) /
        2 := by
  have hd := fadDen_ne_zero hc hc1 hcx t
  rw [fadDen] at hd ⊢
  set σ : ℂ := t + c * I
  set y : ℂ := π * x * σ
  have hS2 : Complex.sinh y ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
  have e1 : cexp (-(I * (w - π * I * x) * σ)) = cexp (-(I * w * σ)) * cexp (-y) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  have e2 : cexp (-(I * (w + π * I * x) * σ)) = cexp (-(I * w * σ)) * cexp y := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  have e3 := Complex.two_sinh y
  rw [e1, e2, mul_one, ← sub_div, ← mul_sub, show cexp (-y) - cexp y = -(2 * Complex.sinh y) by
    rw [e3]; ring]
  have hS1 : Complex.sinh (π * σ) ≠ 0 := fun h ↦ hd (by rw [h, mul_zero, zero_mul])
  have hσ : σ ≠ 0 := fun h ↦ hd (by rw [h]; ring)
  clear_value σ y
  field_simp
  norm_num

lemma fad_integrand_shift_one (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re) (t : ℝ) :
    cexp (-(I * (w - π * I) * (t + c * I))) / fadDen x c t -
      cexp (-(I * (w + π * I) * (t + c * I))) / fadDen x c t =
      -(cexp (-(I * w * (t + c * I))) / ((t + c * I) * Complex.sinh (π * x * (t + c * I)))) /
        2 := by
  have hd := fadDen_ne_zero hc hc1 hcx t
  rw [fadDen] at hd ⊢
  set σ : ℂ := t + c * I
  set y : ℂ := π * σ
  have hS1 : Complex.sinh y ≠ 0 := fun h ↦ hd (by rw [h, mul_zero, zero_mul])
  have e1 : cexp (-(I * (w - π * I) * σ)) = cexp (-(I * w * σ)) * cexp (-y) := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  have e2 : cexp (-(I * (w + π * I) * σ)) = cexp (-(I * w * σ)) * cexp y := by
    rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
  have e3 := Complex.two_sinh y
  rw [e1, e2, ← sub_div, ← mul_sub, show cexp (-y) - cexp y = -(2 * Complex.sinh y) by
    rw [e3]; ring]
  have hS2 : Complex.sinh (π * x * σ) ≠ 0 := fun h ↦ hd (by rw [h, mul_zero])
  have hσ : σ ≠ 0 := fun h ↦ hd (by rw [h]; ring)
  clear_value σ y
  field_simp
  norm_num

/-- The functional equation in the direction `ib`: `e^{F(w − πix)} = (1 + e^w)·e^{F(w + πix)}`. -/
theorem fadInt_exp_shift_x (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    (hw : |w.im| < π) :
    cexp (fadInt x (w - π * I * x) c) = (1 + cexp w) * cexp (fadInt x (w + π * I * x) c) := by
  have hpi := Real.pi_pos
  have h0 : 0 ≤ π * x.re := by positivity
  have hb := abs_add_sub_lt h0 hw
  have e1 : (w - π * I * x).im = w.im - π * x.re := by simp [mul_im]
  have e2 : (w + π * I * x).im = w.im + π * x.re := by simp [mul_im]
  have hd : fadInt x (w - π * I * x) c - fadInt x (w + π * I * x) c = -(sinhG 1 w c / 2) := by
    rw [fadInt, fadInt, ← integral_sub (integrable_fad hx hc hc1 hcx (by rw [e1]; linarith [hb.1]))
      (integrable_fad hx hc hc1 hcx (by rw [e2]; linarith [hb.2])), sinhG, ← integral_div,
      ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only; exact (fad_integrand_shift_x (w := w) hc hc1 hcx t).trans (by ring))
  have hG := exp_neg_sinhG_half (a := 1) (w := w) (c := c) (by norm_num) hc (by simpa using hc1)
    (by simpa using hw)
  rw [div_one] at hG
  rw [show fadInt x (w - π * I * x) c = fadInt x (w + π * I * x) c + -(sinhG 1 w c / 2) by
    linear_combination hd, Complex.exp_add, hG]
  ring

/-- The functional equation in the direction `i/b`:
`e^{F(w − πi)} = (1 + e^{w/x})·e^{F(w + πi)}`. -/
theorem fadInt_exp_shift_one (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    (hw : |w.im| < π * x.re) :
    cexp (fadInt x (w - π * I) c) = (1 + cexp (w / x)) * cexp (fadInt x (w + π * I) c) := by
  have hpi := Real.pi_pos
  have hb := abs_add_sub_lt (le_of_lt hpi) hw
  have e1 : (w - π * I).im = w.im - π := by simp
  have e2 : (w + π * I).im = w.im + π := by simp
  have hd : fadInt x (w - π * I) c - fadInt x (w + π * I) c = -(sinhG x w c / 2) := by
    rw [fadInt, fadInt, ← integral_sub (integrable_fad hx hc hc1 hcx (by rw [e1]; linarith [hb.1]))
      (integrable_fad hx hc hc1 hcx (by rw [e2]; linarith [hb.2])), sinhG, ← integral_div,
      ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp only; exact (fad_integrand_shift_one (w := w) hc hc1 hcx t).trans (by ring))
  have hG := exp_neg_sinhG_half (a := x) (w := w) (c := c) hx hc hcx hw
  rw [show fadInt x (w - π * I) c = fadInt x (w + π * I) c + -(sinhG x w c / 2) by
    linear_combination hd, Complex.exp_add, hG]
  ring

/-! ### The products -/

/-- `N(w) = (−e^{πix}e^w; e^{2πix})_∞`. -/
noncomputable def fadN (x w : ℂ) : ℂ :=
  qPochhammerInf (-cexp (π * I * x) * cexp w) (cexp (2 * π * I * x))

/-- `D(w) = (−e^{−πi/x}e^{w/x}; e^{−2πi/x})_∞`. -/
noncomputable def fadD (x w : ℂ) : ℂ :=
  qPochhammerInf (-cexp (-(π * I / x)) * cexp (w / x)) (cexp (-(2 * π * I / x)))

/-- `N′(w) = (−e^{πi/x}e^{w/x}; e^{2πi/x})_∞` (the numerator below the axis). -/
noncomputable def fadNl (x w : ℂ) : ℂ :=
  qPochhammerInf (-cexp (π * I / x) * cexp (w / x)) (cexp (2 * π * I / x))

/-- `D′(w) = (−e^{−πix}e^w; e^{−2πix})_∞` (the denominator below the axis). -/
noncomputable def fadDl (x w : ℂ) : ℂ :=
  qPochhammerInf (-cexp (-(π * I * x)) * cexp w) (cexp (-(2 * π * I * x)))

lemma norm_cexp_two_pi_I_mul (x : ℂ) : ‖cexp (2 * π * I * x)‖ = Real.exp (-(2 * π * x.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

lemma norm_cexp_neg_two_pi_I_mul (x : ℂ) :
    ‖cexp (-(2 * π * I * x))‖ = Real.exp (2 * π * x.im) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

lemma norm_cexp_two_pi_I_div (x : ℂ) :
    ‖cexp (2 * π * I / x)‖ = Real.exp (2 * π * x.im / normSq x) := by
  rw [Complex.norm_exp]; congr 1; simp [div_re, mul_re, mul_im]

lemma norm_cexp_neg_two_pi_I_div (x : ℂ) :
    ‖cexp (-(2 * π * I / x))‖ = Real.exp (-(2 * π * x.im / normSq x)) := by
  rw [Complex.norm_exp]; congr 1; simp [div_re, mul_re, mul_im]

lemma normSq_pos_of_im {x : ℂ} (hx : x.im ≠ 0) : 0 < normSq x :=
  normSq_pos.2 fun h ↦ hx (by rw [h]; simp)

lemma fad_qU (hx : 0 < x.im) : ‖cexp (2 * π * I * x)‖ < 1 := by
  rw [norm_cexp_two_pi_I_mul, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma fad_qtU (hx : 0 < x.im) : ‖cexp (-(2 * π * I / x))‖ < 1 := by
  rw [norm_cexp_neg_two_pi_I_div, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact div_pos (by nlinarith [Real.pi_pos]) (normSq_pos_of_im hx.ne')

lemma fad_qL (hx : x.im < 0) : ‖cexp (-(2 * π * I * x))‖ < 1 := by
  rw [norm_cexp_neg_two_pi_I_mul, ← Real.exp_zero]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma fad_qtL (hx : x.im < 0) : ‖cexp (2 * π * I / x)‖ < 1 := by
  rw [norm_cexp_two_pi_I_div, ← Real.exp_zero, Real.exp_lt_exp]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) (normSq_pos_of_im hx.ne)

lemma cexp_two_pi_I_div_mul {x : ℂ} (hx : x ≠ 0) (u : ℂ) :
    cexp ((u + 2 * π * I * x) / x) = cexp (u / x) := by
  rw [show (u + 2 * π * I * x) / x = u / x + 2 * π * I by field_simp, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

lemma cexp_add_two_pi_I (u : ℂ) : cexp (u + 2 * π * I) = cexp u := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The step relation above the axis: with `A = e^F·D − N`,
`A(v) = (1 + e^{v+πix})·A(v + 2πix − 2πi)`. -/
theorem fad_step_upper (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {v : ℂ} (h1 : |v.im + π * x.re| < π)
    (h2 : |v.im + 2 * π * x.re - π| < π * x.re) :
    cexp (fadInt x v c) * fadD x v - fadN x v = (1 + cexp (v + π * I * x)) *
      (cexp (fadInt x (v + 2 * π * I * x - 2 * π * I) c) *
        fadD x (v + 2 * π * I * x - 2 * π * I) - fadN x (v + 2 * π * I * x - 2 * π * I)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  set u := v + 2 * π * I * x - 2 * π * I with hu
  have eF1 := fadInt_exp_shift_x (w := v + π * I * x) hx hc hc1 hcx (by simpa [mul_re] using h1)
  rw [show v + π * I * x - π * I * x = v by ring,
    show v + π * I * x + π * I * x = v + 2 * π * I * x by ring] at eF1
  have eF2 := fadInt_exp_shift_one (w := u + π * I) hx hc hc1 hcx (by
    simp only [hu, add_im, sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    simpa [mul_re] using (show |v.im + 2 * π * x.re - π| < π * x.re from h2) |>.trans_eq'
      (by ring_nf))
  rw [show u + π * I - π * I = u by ring,
    show u + π * I + π * I = v + 2 * π * I * x by rw [hu]; ring] at eF2
  have eN : fadN x v = (1 + cexp (v + π * I * x)) * fadN x u := by
    rw [fadN, qPochhammerInf_eq_one_sub_mul _ (fad_qU hxi), fadN]
    congr 2
    · rw [Complex.exp_add]; ring
    · rw [hu, show v + 2 * π * I * x - 2 * π * I = v + 2 * π * I * x + (-(2 * π * I)) by ring,
        Complex.exp_add (v + _), Complex.exp_add v, Complex.exp_neg, Complex.exp_two_pi_mul_I]
      ring
  have eD1 : fadD x v = fadD x (v + 2 * π * I * x) := by
    rw [fadD, fadD, cexp_two_pi_I_div_mul hx0]
  have eD2 : fadD x (v + 2 * π * I * x) =
      (1 + cexp ((u + π * I) / x)) * fadD x u := by
    rw [fadD, show v + 2 * π * I * x = u + 2 * π * I by rw [hu]; ring,
      qPochhammerInf_eq_one_sub_mul _ (fad_qtU hxi), fadD]
    congr 2
    · rw [show (u + 2 * π * I) / x = u / x + 2 * π * I / x by ring, Complex.exp_add,
        show (u + π * I) / x = π * I / x + u / x by ring, Complex.exp_add]
      have : cexp (-(π * I / x)) * cexp (2 * π * I / x) = cexp (π * I / x) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (cexp (u / x)) * this
    · rw [show (u + 2 * π * I) / x = u / x + 2 * π * I / x by ring, Complex.exp_add]
      have : cexp (2 * π * I / x) * cexp (-(2 * π * I / x)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-cexp (-(π * I / x)) * cexp (u / x)) * this
  rw [eN, eD1, eD2, eF1]
  linear_combination (-(1 + cexp (v + π * I * x)) * fadD x u) * eF2

/-- The step relation below the axis: with `A′ = e^F·D′ − N′`,
`A′(v) = (1 + e^{(v+πi)/x})·A′(v + 2πi − 2πix)`. -/
theorem fad_step_lower (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) {v : ℂ} (h1 : |v.im + π| < π * x.re)
    (h2 : |v.im + 2 * π - π * x.re| < π) :
    cexp (fadInt x v c) * fadDl x v - fadNl x v = (1 + cexp ((v + π * I) / x)) *
      (cexp (fadInt x (v + 2 * π * I - 2 * π * I * x) c) *
        fadDl x (v + 2 * π * I - 2 * π * I * x) - fadNl x (v + 2 * π * I - 2 * π * I * x)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  set u := v + 2 * π * I - 2 * π * I * x with hu
  have eF1 := fadInt_exp_shift_one (w := v + π * I) hx hc hc1 hcx (by simpa using h1)
  rw [show v + π * I - π * I = v by ring,
    show v + π * I + π * I = v + 2 * π * I by ring] at eF1
  have eF2 := fadInt_exp_shift_x (w := u + π * I * x) hx hc hc1 hcx (by
    have e : (u + π * I * x).im = v.im + 2 * π - π * x.re := by
      simp [hu, mul_im, mul_re]; ring
    rw [e]; exact h2)
  rw [show u + π * I * x - π * I * x = u by ring,
    show u + π * I * x + π * I * x = v + 2 * π * I by rw [hu]; ring] at eF2
  have eN : fadNl x v = (1 + cexp ((v + π * I) / x)) * fadNl x u := by
    rw [fadNl, qPochhammerInf_eq_one_sub_mul _ (fad_qtL hxi), fadNl]
    congr 2
    · rw [show (v + π * I) / x = π * I / x + v / x by ring, Complex.exp_add]; ring
    · rw [hu, show (v + 2 * π * I - 2 * π * I * x) / x = v / x + 2 * π * I / x - 2 * π * I by
        field_simp, Complex.exp_sub, Complex.exp_add, Complex.exp_two_pi_mul_I]
      ring
  have eD1 : fadDl x v = fadDl x (v + 2 * π * I) := by
    rw [fadDl, fadDl, cexp_add_two_pi_I]
  have eD2 : fadDl x (v + 2 * π * I) = (1 + cexp (u + π * I * x)) * fadDl x u := by
    rw [fadDl, show v + 2 * π * I = u + 2 * π * I * x by rw [hu]; ring,
      qPochhammerInf_eq_one_sub_mul _ (fad_qL hxi), fadDl]
    congr 2
    · rw [Complex.exp_add, Complex.exp_add u]
      have : cexp (-(π * I * x)) * cexp (2 * π * I * x) = cexp (π * I * x) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination (cexp u) * this
    · rw [Complex.exp_add]
      have : cexp (2 * π * I * x) * cexp (-(2 * π * I * x)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (-cexp (-(π * I * x)) * cexp u) * this
  rw [eN, eD1, eD2, eF1]
  linear_combination (-(1 + cexp ((v + π * I) / x)) * fadDl x u) * eF2

/-! ### Iteration -/

/-- If `A_n = (1 + r_n)·A_{n+1}` with `Σ‖r_n‖ < ∞` and `A_n → 0`, then `A_0 = 0`. -/
theorem eq_zero_of_step {A r : ℕ → ℂ} (h : ∀ n, A n = (1 + r n) * A (n + 1))
    (hr : Summable fun n ↦ ‖r n‖) (hA : Tendsto A atTop (𝓝 0)) : A 0 = 0 := by
  have key : ∀ n, ‖A 0‖ ≤ Real.exp (∑ k ∈ Finset.range n, ‖r k‖) * ‖A n‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      rw [Finset.sum_range_succ, Real.exp_add, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [h n, norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_one]; linarith [Real.add_one_le_exp ‖r n‖]
  have hS : ∀ n, Real.exp (∑ k ∈ Finset.range n, ‖r k‖) * ‖A n‖ ≤
      Real.exp (∑' k, ‖r k‖) * ‖A n‖ := fun n ↦
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hr.sum_le_tsum _ fun k _ ↦ norm_nonneg _))
      (norm_nonneg _)
  have t : Tendsto (fun n ↦ Real.exp (∑' k, ‖r k‖) * ‖A n‖) atTop (𝓝 0) := by
    simpa using (tendsto_norm_zero.comp hA).const_mul (Real.exp (∑' k, ‖r k‖))
  have : ‖A 0‖ ≤ 0 := ge_of_tendsto t (Eventually.of_forall fun n ↦ (key n).trans (hS n))
  exact norm_le_zero_iff.1 this

lemma tendsto_cexp_sub_nat_mul {z w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun n : ℕ ↦ cexp (z - n * w)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp]
  refine Real.tendsto_exp_atBot.comp ?_
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * w.re) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hw
  have h2 := tendsto_atBot_add_const_left _ z.re (tendsto_neg_atTop_atBot.comp h1)
  refine h2.congr fun n ↦ ?_
  simp [sub_eq_add_neg, mul_re]

lemma summable_norm_cexp_sub_nat_mul {z w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ ↦ ‖cexp (z - n * w)‖ := by
  have e : ∀ n : ℕ, ‖cexp (z - n * w)‖ = Real.exp z.re * Real.exp (-w.re) ^ n := fun n ↦ by
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; simp [mul_re]; ring
  simp_rw [e]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    (by rw [Real.exp_lt_one_iff]; linarith)).mul_left _

/-- `e^{F(v − nw)} → 1` for `Re w > 0` (fixed `Im`). -/
lemma tendsto_cexp_fadInt {x v w : ℂ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hv : |v.im| < π * (1 + x.re)) (hw : 0 < w.re) (hwi : w.im = 0) :
    Tendsto (fun n : ℕ ↦ cexp (fadInt x (v - n * w) c)) atTop (𝓝 1) := by
  obtain ⟨r, hr, κ, hκ, hb⟩ := fadDen_lower (l := (|v.im| + π * (1 + x.re)) / 2) hx hc hc1 hcx
    (by linarith)
  have hbd : ∀ n : ℕ, ‖fadInt x (v - n * w) c‖ ≤ ‖cexp (c * v - n * (c * w))‖ *
      (2 / (κ * ((|v.im| + π * (1 + x.re)) / 2 - |v.im|))) := fun n ↦ by
    have hi : (v - n * w).im = v.im := by simp [hwi]
    have := (fadInt_bound hc hc1 hcx hκ (hb x (mem_closedBall_self hr.le)).2.2
      (w := v - n * w) (by rw [hi]; linarith)).2
    rw [hi] at this
    convert this using 2
    rw [Complex.norm_exp]; congr 1; simp [mul_re]; ring
  have t0 : Tendsto (fun n : ℕ ↦ fadInt x (v - n * w) c) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) hbd ?_
    have := (tendsto_cexp_sub_nat_mul (z := c * v) (w := c * w) (by simp; positivity)).norm
    simpa using this.mul_const (2 / (κ * ((|v.im| + π * (1 + x.re)) / 2 - |v.im|)))
  have := (Complex.continuous_exp.tendsto 0).comp t0
  rw [Complex.exp_zero] at this
  exact this

lemma tendsto_qPochhammerInf_cexp {q b z w : ℂ} (hq : ‖q‖ < 1) (hw : 0 < w.re) :
    Tendsto (fun n : ℕ ↦ qPochhammerInf (b * cexp (z - n * w)) q) atTop (𝓝 1) := by
  have := (tendsto_cexp_sub_nat_mul (z := z) hw).const_mul b
  rw [mul_zero] at this
  exact (tendsto_qPochhammerInf_nhds_zero hq).comp this

lemma re_two_pi_mul_div_pos {t : ℝ} {x : ℂ} (ht : 0 < t) (hx : 0 < (x⁻¹).re) :
    0 < ((2 * π * t : ℝ) / x : ℂ).re := by
  rw [div_eq_mul_inv, re_ofReal_mul]; exact mul_pos (by positivity) hx

/-- On the line `x = 1 + it`: `e^{F(v)}·D(v) = N(v)` for `−2π < Im v < 0`. -/
theorem fad_vanish_line_upper {t : ℝ} (ht : 0 < t) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < ((1 + t * I)⁻¹).re) {v : ℂ} (hv1 : -(2 * π) < v.im) (hv2 : v.im < 0) :
    cexp (fadInt (1 + t * I) v c) * fadD (1 + t * I) v - fadN (1 + t * I) v = 0 := by
  set x : ℂ := 1 + t * I with hxd
  have hxr : x.re = 1 := by simp [hxd]
  have hxi : 0 < x.im := by simp [hxd, ht]
  have hx : 0 < x.re := by rw [hxr]; norm_num
  have hpi := Real.pi_pos
  set w : ℂ := ((2 * π * t : ℝ) : ℂ) with hw
  have hw0 : 0 < w.re := by simp [hw]; positivity
  set A : ℕ → ℂ := fun n ↦ cexp (fadInt x (v - n * w) c) * fadD x (v - n * w) -
    fadN x (v - n * w) with hA
  have h0 := eq_zero_of_step (A := A) (r := fun n ↦ cexp ((v + π * I * x) - n * w)) ?_
    (summable_norm_cexp_sub_nat_mul hw0) ?_
  · simpa [hA] using h0
  · intro n
    have hi : (v - n * w).im = v.im := by simp [hw]
    have hs := fad_step_upper hxi hx hc hc1 hcx (v := v - n * w)
      (by rw [hi, hxr]; rw [abs_lt]; constructor <;> linarith)
      (by rw [hi, hxr]; rw [abs_lt]; constructor <;> linarith)
    have e1 : v - n * w + 2 * π * I * x - 2 * π * I = v - ((n + 1 : ℕ) : ℂ) * w := by
      rw [hxd, hw]; push_cast; ring_nf; rw [I_sq]; ring
    rw [e1, show v - n * w + π * I * x = v + π * I * x - n * w by ring] at hs
    exact hs
  · have hD : Tendsto (fun n : ℕ ↦ fadD x (v - n * w)) atTop (𝓝 1) := by
      have := tendsto_qPochhammerInf_cexp (q := cexp (-(2 * π * I / x)))
        (b := -cexp (-(π * I / x))) (z := v / x) (w := w / x) (fad_qtU hxi)
        (re_two_pi_mul_div_pos ht (hc.trans hcx))
      refine this.congr fun n ↦ ?_
      rw [fadD]; congr 2; ring
    have hN : Tendsto (fun n : ℕ ↦ fadN x (v - n * w)) atTop (𝓝 1) :=
      tendsto_qPochhammerInf_cexp (fad_qU hxi) hw0
    have hF := tendsto_cexp_fadInt hx hc hc1 hcx (v := v)
      (by rw [hxr]; rw [abs_lt]; constructor <;> linarith) hw0 (by simp [hw])
    simpa using (hF.mul hD).sub hN

/-- On the line `x = 1 − it`: `e^{F(v)}·D′(v) = N′(v)` for `−2π < Im v < 0`. -/
theorem fad_vanish_line_lower {t : ℝ} (ht : 0 < t) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < ((1 - t * I)⁻¹).re) {v : ℂ} (hv1 : -(2 * π) < v.im) (hv2 : v.im < 0) :
    cexp (fadInt (1 - t * I) v c) * fadDl (1 - t * I) v - fadNl (1 - t * I) v = 0 := by
  set x : ℂ := 1 - t * I with hxd
  have hxr : x.re = 1 := by simp [hxd]
  have hxi : x.im < 0 := by simp [hxd, ht]
  have hx : 0 < x.re := by rw [hxr]; norm_num
  have hpi := Real.pi_pos
  set w : ℂ := ((2 * π * t : ℝ) : ℂ) with hw
  have hw0 : 0 < w.re := by simp [hw]; positivity
  set A : ℕ → ℂ := fun n ↦ cexp (fadInt x (v - n * w) c) * fadDl x (v - n * w) -
    fadNl x (v - n * w) with hA
  have h0 := eq_zero_of_step (A := A) (r := fun n ↦ cexp ((v + π * I) / x - n * (w / x))) ?_
    (summable_norm_cexp_sub_nat_mul (re_two_pi_mul_div_pos ht (hc.trans hcx))) ?_
  · simpa [hA] using h0
  · intro n
    have hi : (v - n * w).im = v.im := by simp [hw]
    have hs := fad_step_lower hxi hx hc hc1 hcx (v := v - n * w)
      (by rw [hi, hxr]; rw [abs_lt]; constructor <;> linarith)
      (by rw [hi, hxr]; rw [abs_lt]; constructor <;> linarith)
    have e1 : v - n * w + 2 * π * I - 2 * π * I * x = v - ((n + 1 : ℕ) : ℂ) * w := by
      rw [hxd, hw]; push_cast; ring_nf; rw [I_sq]; ring
    have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxr; simp at hxr
    rw [e1, show (v - n * w + π * I) / x = (v + π * I) / x - n * (w / x) by ring] at hs
    exact hs
  · have hD : Tendsto (fun n : ℕ ↦ fadDl x (v - n * w)) atTop (𝓝 1) :=
      tendsto_qPochhammerInf_cexp (fad_qL hxi) hw0
    have hN : Tendsto (fun n : ℕ ↦ fadNl x (v - n * w)) atTop (𝓝 1) := by
      have := tendsto_qPochhammerInf_cexp (q := cexp (2 * π * I / x))
        (b := -cexp (π * I / x)) (z := v / x) (w := w / x) (fad_qtL hxi)
        (re_two_pi_mul_div_pos ht (hc.trans hcx))
      refine this.congr fun n ↦ ?_
      rw [fadNl]; congr 2; ring
    have hF := tendsto_cexp_fadInt hx hc hc1 hcx (v := v)
      (by rw [hxr]; rw [abs_lt]; constructor <;> linarith) hw0 (by simp [hw])
    simpa using (hF.mul hD).sub hN

/-! ### Identity theorems -/

lemma convex_abs_im_lt (a : ℝ) : Convex ℝ {v : ℂ | |v.im| < a} := by
  have : {v : ℂ | |v.im| < a} = Complex.imLm ⁻¹' Ioo (-a) a := by
    ext v; simp [abs_lt]
  rw [this]; exact (convex_Ioo _ _).linear_preimage _

lemma isOpen_abs_im_lt (a : ℝ) : IsOpen {v : ℂ | |v.im| < a} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The frequently-condition along the vertical line `1 + it` at an interior point. -/
lemma frequently_line {P : ℂ → Prop} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (h : ∀ t ∈ Ioo a b, P (1 + t * I)) : ∃ᶠ z in 𝓝[≠] (1 + s * I), P z := by
  have hinj : Function.Injective fun t : ℝ ↦ (1 : ℂ) + t * I := fun t₁ t₂ e ↦ by
    have := congrArg Complex.im e; simpa using this
  have hf : Tendsto (fun t : ℝ ↦ (1 : ℂ) + t * I) (𝓝[≠] s) (𝓝[≠] (1 + s * I)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((by fun_prop : Continuous fun t : ℝ ↦ (1 : ℂ) + t * I).tendsto s).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun e ↦ ht (hinj e)
  refine hf.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with t ht using h t ht

/-- The identity theorem used twice: if `A(x, v)` is holomorphic in each variable, `X` is open
and preconnected, and `A(z, v) = 0` for `−2π < Im v < 0` on the line `Re z = 1` frequently near a
point of `X`, then `A = 0` on `x ∈ X`, `|Im v| < π(1 + Re x)`. -/
theorem fad_identity {A : ℂ → ℂ → ℂ} {X : Set ℂ} (hXo : IsOpen X) (hXc : IsPreconnected X)
    (hXre : ∀ x ∈ X, 0 < x.re)
    (hdx : ∀ v : ℂ, |v.im| < π → DifferentiableOn ℂ (fun x ↦ A x v) X)
    (hdv : ∀ x ∈ X, DifferentiableOn ℂ (A x) {v | |v.im| < π * (1 + x.re)})
    {z₀ : ℂ} (hz₀ : z₀ ∈ X)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, z ∈ X ∧ z.re = 1 ∧
      ∀ v : ℂ, -(2 * π) < v.im → v.im < 0 → A z v = 0) :
    ∀ x ∈ X, ∀ v : ℂ, |v.im| < π * (1 + x.re) → A x v = 0 := by
  have hpi := Real.pi_pos
  -- the identity theorem in `v` from an open set around a point `v₀`
  have hv : ∀ x ∈ X, ∀ v₀ : ℂ, |v₀.im| < π * (1 + x.re) → A x =ᶠ[𝓝 v₀] 0 →
      ∀ v : ℂ, |v.im| < π * (1 + x.re) → A x v = 0 := fun x hx v₀ hv₀ h0 v hv ↦
    ((hdv x hx).analyticOnNhd (isOpen_abs_im_lt _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_abs_im_lt _).isPreconnected hv₀ h0 hv
  -- step 1: on the line, `A(z, v) = 0` for `|Im v| < π`
  have h1 : ∃ᶠ z in 𝓝[≠] z₀, ∀ v : ℂ, |v.im| < π → A z v = 0 := by
    refine hfreq.mono fun z ⟨hzX, hzr, hz⟩ v hv' ↦ hv z hzX (-(π * I)) ?_ ?_ v ?_
    · simp [hzr, abs_of_pos hpi]; linarith
    · have : {u : ℂ | -(2 * π) < u.im ∧ u.im < 0} ∈ 𝓝 (-(π * I)) :=
        ((isOpen_lt continuous_const continuous_im).inter
          (isOpen_lt continuous_im continuous_const)).mem_nhds (by simp [hpi])
      filter_upwards [this] with u hu using hz u hu.1 hu.2
    · rw [hzr]; linarith
  -- step 2: in `x`
  have h2 : ∀ v : ℂ, |v.im| < π → ∀ x ∈ X, A x v = 0 := fun v hv' x hx ↦
    ((hdx v hv').analyticOnNhd hXo).eqOn_zero_of_preconnected_of_frequently_eq_zero hXc hz₀
      (h1.mono fun z hz ↦ hz v hv') hx
  -- step 3: in `v`
  intro x hx v hv'
  refine hv x hx 0 (by simp; positivity [hXre x hx]) ?_ v hv'
  filter_upwards [(isOpen_abs_im_lt π).mem_nhds (by simp [hpi] : (0 : ℂ) ∈ {u : ℂ | |u.im| < π})]
    with u hu using h2 u hu x hx

/-- For `c > 0`, `c < Re(1/x)` iff `x` lies in the disc `|x − 1/(2c)| < 1/(2c)`. -/
lemma lt_inv_re_iff_mem_ball {c : ℝ} (hc : 0 < c) (x : ℂ) :
    c < (x⁻¹).re ↔ x ∈ ball ((1 / (2 * c) : ℝ) : ℂ) (1 / (2 * c)) := by
  rw [mem_ball, dist_eq_norm, inv_re]
  have h0 : 0 ≤ 1 / (2 * c) := by positivity
  rw [← sq_lt_sq₀ (norm_nonneg _) h0, Complex.sq_norm]
  have e : normSq (x - ((1 / (2 * c) : ℝ) : ℂ)) = normSq x - x.re / c + (1 / (2 * c)) ^ 2 := by
    rw [normSq_apply, normSq_apply]; simp; field_simp; ring
  rw [e]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hc.le]
  · have hn : 0 < normSq x := normSq_pos.2 hx
    rw [lt_div_iff₀ hn, add_lt_iff_neg_right, sub_neg, lt_div_iff₀ hc, mul_comm]

lemma inv_re_one_add_mul_I (t : ℝ) : (((1 : ℂ) + t * I)⁻¹).re = 1 / (1 + t ^ 2) := by
  rw [inv_re, normSq_apply]; simp; ring

lemma inv_re_one_sub_mul_I (t : ℝ) : (((1 : ℂ) - t * I)⁻¹).re = 1 / (1 + t ^ 2) := by
  rw [inv_re, normSq_apply]; simp; ring

lemma c_lt_line {c t : ℝ} (hc : 0 < c) (ht0 : 0 ≤ t) (ht1 : t < 1) (ht2 : t < (1 - c) / c) :
    c < 1 / (1 + t ^ 2) := by
  rw [lt_div_iff₀ (by positivity)]
  have : t ^ 2 ≤ t := by nlinarith
  have : c * t < 1 - c := by rwa [lt_div_iff₀ hc, mul_comm] at ht2
  nlinarith

/-- The two products as functions of `x` are holomorphic off the real axis. -/
lemma differentiableOn_fad_products (w : ℂ) {X : Set ℂ} (hX : IsOpen X) (hX0 : ∀ x ∈ X, x ≠ 0) :
    ((∀ x ∈ X, 0 < x.im) → DifferentiableOn ℂ (fun x ↦ fadN x w) X ∧
      DifferentiableOn ℂ (fun x ↦ fadD x w) X) ∧
    ((∀ x ∈ X, x.im < 0) → DifferentiableOn ℂ (fun x ↦ fadNl x w) X ∧
      DifferentiableOn ℂ (fun x ↦ fadDl x w) X) := by
  have hinv : DifferentiableOn ℂ (fun x : ℂ ↦ x⁻¹) X := fun x hx ↦
    (differentiableAt_inv (hX0 x hx)).differentiableWithinAt
  have hd1 : DifferentiableOn ℂ (fun x : ℂ ↦ cexp (-(π * I / x))) X := by
    simp only [div_eq_mul_inv]; fun_prop
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun hn ↦ ⟨?_, ?_⟩⟩
  · exact differentiableOn_qPochhammerInf_comp hX (by fun_prop) (by fun_prop)
      fun x hx ↦ fad_qU (hp x hx)
  · refine differentiableOn_qPochhammerInf_comp hX ?_ ?_ fun x hx ↦ fad_qtU (hp x hx)
    · simp only [div_eq_mul_inv]; fun_prop
    · simp only [div_eq_mul_inv]; fun_prop
  · refine differentiableOn_qPochhammerInf_comp hX ?_ ?_ fun x hx ↦ fad_qtL (hn x hx)
    · simp only [div_eq_mul_inv]; fun_prop
    · simp only [div_eq_mul_inv]; fun_prop
  · exact differentiableOn_qPochhammerInf_comp hX (by fun_prop) (by fun_prop)
      fun x hx ↦ fad_qL (hn x hx)

lemma differentiableOn_fadInt_x {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {X : Set ℂ} (v : ℂ)
    (hX : ∀ x ∈ X, 0 < x.re ∧ c < (x⁻¹).re ∧ |v.im| < π * (1 + x.re)) :
    DifferentiableOn ℂ (fun x ↦ fadInt x v c) X :=
  (differentiableOn_fadInt hc hc1).comp (f := fun x : ℂ ↦ (x, v)) (by fun_prop)
    fun x hx ↦ hX x hx

lemma differentiableOn_fadInt_v {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {x : ℂ} (hx : 0 < x.re)
    (hcx : c < (x⁻¹).re) : DifferentiableOn ℂ (fun v ↦ fadInt x v c)
      {v | |v.im| < π * (1 + x.re)} :=
  (differentiableOn_fadInt hc hc1).comp (f := fun v : ℂ ↦ (x, v)) (by fun_prop)
    fun v hv ↦ ⟨hx, hcx, hv⟩

/-- **Faddeev's integral is the product formula above the axis**: for `Im x > 0`, `Re x > 0`,
`0 < c < min(1, Re(1/x))` and `|Im w| < π(1 + Re x)`,
`e^{F(x,w)}·(−e^{−πi/x}e^{w/x}; e^{−2πi/x})_∞ = (−e^{πix}e^w; e^{2πix})_∞`. -/
theorem fad_product_upper (hxi : 0 < x.im) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hw : |w.im| < π * (1 + x.re)) :
    cexp (fadInt x w c) * fadD x w = fadN x w := by
  set X : Set ℂ := {x | 0 < x.im} ∩ ball ((1 / (2 * c) : ℝ) : ℂ) (1 / (2 * c)) with hXd
  have hmem : ∀ x : ℂ, x ∈ X ↔ 0 < x.im ∧ c < (x⁻¹).re := fun x ↦ by
    rw [hXd, mem_inter_iff, ← lt_inv_re_iff_mem_ball hc]; rfl
  have hre : ∀ x ∈ X, 0 < x.re := fun x hx ↦ by
    have h := ((hmem x).1 hx).2
    rw [inv_re] at h
    have := hc.trans h
    by_contra h'; replace h' := not_lt.1 h'
    have : x.re / normSq x ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' (normSq_nonneg x)
    linarith
  have hX0 : ∀ x ∈ X, x ≠ 0 := fun x hx h ↦ by have := hre x hx; rw [h] at this; simp at this
  have hXo : IsOpen X := (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hXc : IsPreconnected X :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  set t₀ := min 1 ((1 - c) / c) with ht₀
  have ht₀0 : 0 < t₀ := lt_min one_pos (div_pos (by linarith) hc)
  have hline : ∀ t ∈ Ioo 0 t₀, c < (((1 : ℂ) + t * I)⁻¹).re := fun t ht ↦ by
    rw [inv_re_one_add_mul_I]
    exact c_lt_line hc ht.1.le (lt_of_lt_of_le ht.2 (min_le_left _ _))
      (lt_of_lt_of_le ht.2 (min_le_right _ _))
  have key := fad_identity (A := fun x v ↦ cexp (fadInt x v c) * fadD x v - fadN x v)
    hXo hXc hre (fun v hv ↦ ?_) (fun x hx ↦ ?_) (z₀ := 1 + (t₀ / 2 : ℝ) * I)
    ((hmem _).2 ⟨by simp; positivity, hline _ ⟨by positivity, by linarith⟩⟩)
    (frequently_line ⟨by positivity, by linarith⟩ fun t ht ↦ ⟨(hmem _).2 ⟨by simp [ht.1],
      hline t ht⟩, by simp, fun v hv1 hv2 ↦ fad_vanish_line_upper ht.1 hc hc1 (hline t ht)
        hv1 hv2⟩) x ((hmem x).2 ⟨hxi, hcx⟩) w hw
  · exact sub_eq_zero.1 key
  · obtain ⟨hN, hD⟩ := (differentiableOn_fad_products v hXo hX0).1 fun x hx ↦ ((hmem x).1 hx).1
    refine ((Complex.differentiable_exp.comp_differentiableOn (differentiableOn_fadInt_x hc hc1 v
      fun x hx ↦ ⟨hre x hx, ((hmem x).1 hx).2, ?_⟩)).mul hD).sub hN
    nlinarith [hre x hx, Real.pi_pos]
  · have hxr := hre x hx
    have hcx' := ((hmem x).1 hx).2
    have hq := fad_qU ((hmem x).1 hx).1
    have hqt := fad_qtU ((hmem x).1 hx).1
    refine ((Complex.differentiable_exp.comp_differentiableOn
      (differentiableOn_fadInt_v hc hc1 hxr hcx')).mul ?_).sub ?_
    · exact ((differentiable_qPochhammerInf hqt).comp (by fun_prop)).differentiableOn
    · exact ((differentiable_qPochhammerInf hq).comp (by fun_prop)).differentiableOn

/-- **Faddeev's integral is the product formula below the axis** (`Φ_b = Φ_{1/b}`): for
`Im x < 0`, `Re x > 0`, `0 < c < min(1, Re(1/x))` and `|Im w| < π(1 + Re x)`,
`e^{F(x,w)}·(−e^{−πix}e^w; e^{−2πix})_∞ = (−e^{πi/x}e^{w/x}; e^{2πi/x})_∞`. -/
theorem fad_product_lower (hxi : x.im < 0) (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (hw : |w.im| < π * (1 + x.re)) :
    cexp (fadInt x w c) * fadDl x w = fadNl x w := by
  set X : Set ℂ := {x | x.im < 0} ∩ ball ((1 / (2 * c) : ℝ) : ℂ) (1 / (2 * c)) with hXd
  have hmem : ∀ x : ℂ, x ∈ X ↔ x.im < 0 ∧ c < (x⁻¹).re := fun x ↦ by
    rw [hXd, mem_inter_iff, ← lt_inv_re_iff_mem_ball hc]; rfl
  have hre : ∀ x ∈ X, 0 < x.re := fun x hx ↦ by
    have h := ((hmem x).1 hx).2
    rw [inv_re] at h
    have := hc.trans h
    by_contra h'; replace h' := not_lt.1 h'
    have : x.re / normSq x ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' (normSq_nonneg x)
    linarith
  have hX0 : ∀ x ∈ X, x ≠ 0 := fun x hx h ↦ by have := hre x hx; rw [h] at this; simp at this
  have hXo : IsOpen X := (isOpen_lt continuous_im continuous_const).inter isOpen_ball
  have hXc : IsPreconnected X :=
    ((convex_halfSpace_im_lt 0).inter (convex_ball _ _)).isPreconnected
  set t₀ := min 1 ((1 - c) / c) with ht₀
  have ht₀0 : 0 < t₀ := lt_min one_pos (div_pos (by linarith) hc)
  have hline : ∀ t ∈ Ioo (-t₀) 0, c < (((1 : ℂ) + t * I)⁻¹).re := fun t ht ↦ by
    rw [inv_re_one_add_mul_I, show t ^ 2 = (-t) ^ 2 by ring]
    exact c_lt_line hc (by linarith [ht.2]) (by linarith [ht.1, min_le_left 1 ((1 - c) / c)])
      (by linarith [ht.1, min_le_right 1 ((1 - c) / c)])
  have hvan : ∀ t ∈ Ioo (-t₀) 0, ∀ v : ℂ, -(2 * π) < v.im → v.im < 0 →
      cexp (fadInt (1 + t * I) v c) * fadDl (1 + t * I) v - fadNl (1 + t * I) v = 0 := by
    intro t ht v hv1 hv2
    have e : (1 : ℂ) + t * I = 1 - ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have h := hline t ht
    rw [e] at h ⊢
    exact fad_vanish_line_lower (by linarith [ht.2]) hc hc1 h hv1 hv2
  have key := fad_identity (A := fun x v ↦ cexp (fadInt x v c) * fadDl x v - fadNl x v)
    hXo hXc hre (fun v hv ↦ ?_) (fun x hx ↦ ?_) (z₀ := 1 + (-(t₀ / 2) : ℝ) * I)
    ((hmem _).2 ⟨by simp; positivity, hline _ ⟨by linarith, by linarith⟩⟩)
    (frequently_line ⟨by linarith, by linarith⟩ fun t ht ↦ ⟨(hmem _).2 ⟨by simp [ht.2],
      hline t ht⟩, by simp, hvan t ht⟩) x ((hmem x).2 ⟨hxi, hcx⟩) w hw
  · exact sub_eq_zero.1 key
  · obtain ⟨hN, hD⟩ := (differentiableOn_fad_products v hXo hX0).2 fun x hx ↦ ((hmem x).1 hx).1
    refine ((Complex.differentiable_exp.comp_differentiableOn (differentiableOn_fadInt_x hc hc1 v
      fun x hx ↦ ⟨hre x hx, ((hmem x).1 hx).2, ?_⟩)).mul hD).sub hN
    nlinarith [hre x hx, Real.pi_pos]
  · have hxr := hre x hx
    have hcx' := ((hmem x).1 hx).2
    have hq := fad_qL ((hmem x).1 hx).1
    have hqt := fad_qtL ((hmem x).1 hx).1
    refine ((Complex.differentiable_exp.comp_differentiableOn
      (differentiableOn_fadInt_v hc hc1 hxr hcx')).mul ?_).sub ?_
    · exact ((differentiable_qPochhammerInf hq).comp (by fun_prop)).differentiableOn
    · exact ((differentiable_qPochhammerInf hqt).comp (by fun_prop)).differentiableOn

end QSeries.Analytic
