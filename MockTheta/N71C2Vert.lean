module

public import MockTheta.N71C2Real
import Mathlib.Tactic

/-!
# Elementary fact (iii) after Lemma P269 of v218: `f` on the vertical line through `x₀`

For every `θ` with `|θ − π/3| ≤ 10⁻⁶` and every `y > 0`: `Re(e^{−iθ}f(x₀ + iy)) < 0`
(`x₀ = −π/6`, `f = f_i`); the text needs it for `θ = θ*` and `0 < y ≤ 1`. Proof of the text:
`f″(u) = 1 + ½w/(1 − w)`, `w = i·e^{iu} = a·e^{iπ/3}`, `a = e^{−y}`, so
`Re(e^{−iπ/3}f″) = ½ + a(2 − a)/(8(1 − a + a²)) ≥ ½`, and `≥ 0.49` for `θ` near `π/3`;
`h(y) = Re(e^{−iθ}f(x₀ + iy))` has `h(0) = h′(0) = 0` (`f(x₀) = f′(x₀) = 0`, Lemma P187 (a) of
v189) and `h″ = −Re(e^{−iθ}f″) < 0`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

lemma n71_c2_v_w (y : ℝ) :
    I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I)) =
      ((Real.exp (-y) / 2 : ℝ) : ℂ) + ((Real.exp (-y) * √3 / 2 : ℝ) : ℂ) * I := by
  have e : I * (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I) =
      I * ((-(π / 6) : ℝ) : ℂ) + ((-y : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e, Complex.exp_add, ← mul_assoc, w0_eq, exp_pi_div_three, ← Complex.ofReal_exp]
  push_cast; ring

lemma n71_c2_v_mem (y : ℝ) : I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I)) ∈ Uslit := by
  rw [n71_c2_v_w, mem_Ud]
  right
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_zero, zero_add, mul_one]
  have : 0 < √3 := by positivity
  positivity

lemma n71_c2_re_hasDerivAt {F : ℝ → ℂ} {F' : ℂ} {x : ℝ} (h : HasDerivAt F F' x) :
    HasDerivAt (fun t ↦ (F t).re) F'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n71_c2_hu (y : ℝ) :
    HasDerivAt (fun z : ℂ ↦ ((-(π / 6) : ℝ) : ℂ) + z * I) I (y : ℂ) := by
  simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (((-(π / 6) : ℝ) : ℂ))

/-- `Re(e^{−iθ}z) = cos θ·Re z + sin θ·Im z`. -/
lemma n71_c2_re_rot (θ : ℝ) (z : ℂ) :
    (cexp (-(θ : ℂ) * I) * z).re = Real.cos θ * z.re + Real.sin θ * z.im := by
  have h1 : (cexp (-(θ : ℂ) * I)).re = Real.cos θ := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg]
  have h2 : (cexp (-(θ : ℂ) * I)).im = -Real.sin θ := by
    rw [show -(θ : ℂ) * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg]
  rw [mul_re, h1, h2]; ring

lemma n71_c2_abs_mul_le {x y ε M : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ M) : |x * y| ≤ ε * M := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- `Re(e^{−iθ}f″(x₀ + iy)) ≥ 0.49` for `|θ − π/3| ≤ 10⁻⁶`, `y ≥ 0`. -/
lemma n71_c2_v_fpp {θ : ℝ} (hθ : |θ - π / 3| ≤ 1 / 10 ^ 6) {y : ℝ} (hy : 0 ≤ y) :
    0.49 ≤ (cexp (-(θ : ℂ) * I) * (1 + I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I)) /
      (2 * (1 - I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I)))))).re := by
  rw [n71_c2_v_w, n71_c2_re_rot]
  set a := Real.exp (-y) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.2 (by linarith)
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  have hs2 : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set D := 1 - a + a ^ 2 with hD
  have hD0 : 3 / 4 ≤ D := by rw [hD]; nlinarith [sq_nonneg (a - 1 / 2)]
  set w : ℂ := ((a / 2 : ℝ) : ℂ) + ((a * √3 / 2 : ℝ) : ℂ) * I with hw
  have hne : (2 : ℂ) * (1 - w) ≠ 0 := by
    refine mul_ne_zero two_ne_zero fun h ↦ ?_
    have := congrArg Complex.im h
    simp [hw] at this
    linarith
  set X := w / (2 * (1 - w)) with hX
  have hXe : X * (2 * (1 - w)) = w := div_mul_cancel₀ w hne
  set p := X.re
  set q := X.im
  have L1 : p * (2 - a) + q * a * √3 = a / 2 := by
    have := congrArg Complex.re hXe
    simp only [hw, mul_re, mul_im, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
      I_im, one_re, one_im, re_ofNat, im_ofNat] at this
    linear_combination this
  have L2 : q * (2 - a) - p * a * √3 = a * √3 / 2 := by
    have := congrArg Complex.im hXe
    simp only [hw, mul_re, mul_im, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
      I_im, one_re, one_im, re_ofNat, im_ofNat] at this
    linear_combination this
  have hs3' : √3 ^ 2 = 3 := by rw [sq]; exact hs3
  have hpe : 4 * D * p = a - 2 * a ^ 2 := by
    rw [hD]
    linear_combination (2 - a) * L1 + (-a * √3) * L2 + (-a ^ 2 * p - a ^ 2 / 2) * hs3'
  have hqe : 4 * D * q = a * √3 := by
    rw [hD]
    linear_combination (a * √3) * L1 + (2 - a) * L2 + (-a ^ 2 * q) * hs3'
  simp only [add_re, add_im, one_re, one_im]
  have hc := Real.abs_cos_sub_cos_le θ (π / 3)
  have hsn := Real.abs_sin_sub_sin_le θ (π / 3)
  rw [Real.cos_pi_div_three] at hc
  rw [Real.sin_pi_div_three] at hsn
  have hc' := hc.trans hθ
  have hs' := hsn.trans hθ
  have h4D : 0 < 4 * D := by linarith
  have hkey : 0 ≤ p + √3 * q := by
    have : 4 * D * (p + √3 * q) = 4 * a - 2 * a ^ 2 := by
      have e : 4 * D * (p + √3 * q) = 4 * D * p + √3 * (4 * D * q) := by ring
      rw [e, hpe, hqe]; nlinarith
    by_contra hcon
    push Not at hcon
    nlinarith
  have hp1 : |p| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hq1 : |q| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hp1' : |1 + p| ≤ 3 / 2 := by
    rw [abs_le] at hp1 ⊢; constructor <;> linarith
  have t1 := abs_le.1 (n71_c2_abs_mul_le hc' hp1')
  have t2 := abs_le.1 (n71_c2_abs_mul_le hs' hq1)
  have e : Real.cos θ * (1 + p) + Real.sin θ * (0 + q) = 1 / 2 + (p + √3 * q) / 2 +
      (Real.cos θ - 1 / 2) * (1 + p) + (Real.sin θ - √3 / 2) * q := by ring
  rw [e]
  norm_num at t1 t2 ⊢
  linarith

/-- Fact (iii): `Re(e^{−iθ}f(x₀ + iy)) < 0` for `|θ − π/3| ≤ 10⁻⁶` and every `y > 0`. -/
theorem n71_c2_vert {θ : ℝ} (hθ : |θ - π / 3| ≤ 1 / 10 ^ 6) {y : ℝ} (hy : 0 < y) :
    (cexp (-(θ : ℂ) * I) * n71_fi ((-(π / 6) : ℝ) + y * I)).re < 0 := by
  set e := cexp (-(θ : ℂ) * I)
  set u : ℝ → ℂ := fun t ↦ ((-(π / 6) : ℝ) : ℂ) + (t : ℂ) * I with hu
  set w : ℝ → ℂ := fun t ↦ I * cexp (I * u t) with hw
  have hP0 := (lemmaP187_a).2.2.2.1
  have hD0 := (lemmaP187_a).2.2.2.2.1
  have hF : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ PhiIc (u t)) (PhiI' (u t) * I) t := fun t ↦ by
    have := ((hasDerivAt_PhiIc (n71_c2_v_mem t)).comp (t : ℂ) (n71_c2_hu t)).comp_ofReal
    exact this
  have hF1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ PhiI' (u t))
      ((-1 - w t / (2 * (1 - w t))) * I) t := fun t ↦ by
    have := ((hasDerivAt_PhiI' (n71_c2_v_mem t)).comp (t : ℂ) (n71_c2_hu t)).comp_ofReal
    exact this
  have key := n71_c2_two_step_strict (D := y)
    (g := fun t ↦ (e * (PhiIc (u t) - V211.A1)).re)
    (g1 := fun t ↦ (e * (PhiI' (u t) * I)).re)
    (g2 := fun t ↦ (e * ((-1 - w t / (2 * (1 - w t))) * I * I)).re)
    (fun t _ ↦ n71_c2_re_hasDerivAt (((hF t).sub_const _).const_mul e))
    (fun t _ ↦ n71_c2_re_hasDerivAt (((hF1 t).mul_const I).const_mul e)) ?_ ?_ ?_ y ⟨hy, le_rfl⟩
  · have e1 : n71_fi (((-(π / 6) : ℝ) : ℂ) + (y : ℂ) * I) = -(PhiIc (u y) - V211.A1) := by
      rw [n71_fi]; ring
    rw [e1, mul_neg, neg_re]
    exact neg_neg_of_pos key
  · simp only [hu, ofReal_zero, zero_mul, add_zero, hP0, V211.A1, sub_self, mul_zero, zero_re]
  · have h0 : PhiI' (u 0) = 0 := by
      have : u 0 = ((-(π / 6) : ℝ) : ℂ) := by simp [hu]
      have hd := hasDerivAt_PhiIc (n71_c2_v_mem 0)
      rw [← this] at hD0
      exact hd.unique hD0
    simp only [h0, zero_mul, mul_zero, zero_re]
  · intro t ht
    have := n71_c2_v_fpp hθ ht.1.le
    have e2 : (-1 - w t / (2 * (1 - w t))) * I * I = 1 + w t / (2 * (1 - w t)) := by
      rw [mul_assoc, I_mul_I]; ring
    change 0 < (e * ((-1 - w t / (2 * (1 - w t))) * I * I)).re
    rw [e2]
    linarith

/-- Fact (iii) in the range of the text: `0 < y ≤ 1`. -/
theorem n71_c2_fact_iii {θ : ℝ} (hθ : |θ - π / 3| ≤ 1 / 10 ^ 6) {y : ℝ} (hy : 0 < y)
    (_hy1 : y ≤ 1) : (cexp (-(θ : ℂ) * I) * n71_fi ((-(π / 6) : ℝ) + y * I)).re < 0 :=
  n71_c2_vert hθ hy

end MockTheta.N71
