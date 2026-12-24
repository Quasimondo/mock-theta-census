module

public import MockTheta.N63CSmall
public import MockTheta.N63CCase
public import MockTheta.Z8U
import Mathlib.Tactic

/-!
# v256 Theorem 285 (2): the saddle expression of `I(a/b)` in the layer `a = c/X`

Real `X > 0`, `x = 1/X`, `t = −2πix`, `b = √x` (`z9_b x`), `a = c/X`, `φ = (1 + √5)/2`,
`w* = −log φ`, `W = n46_W a`, `W₁ = −1 − W`, `w₁ = Log W₁` (`n53_w1 a`), `V_a = n53_Va a`,
`M_dec = n63_c_Mdec a x` (the saddle-point expression of v19 Theorem 7 at `w₁`).

* `n63_h_W_lip`: `|W(a) + φ| ≤ 4a` for `0 < a ≤ 0.01`;
* `n63_h_w1_lip`: `|w₁(a) − w*| ≤ 8a`;
* `n63_h_taylor`: `|V_a(w*) − V_a(w₁)| ≤ 5|w* − w₁|²` (`V_a′(w₁) = 0`, `|V_a″| ≤ 5` near `w*`);
* `n63_h_V0`: `V_0(w*) = −π²/15` (Landen's value `Li₂(−1/φ) = ½log²φ − π²/15`, `Z8.z8_U_Xs`);
* `n63_h_M2`: the main term `(2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}`;
* `n63_h_Mdec`: `|M_dec(c/X, 1/X) − M₂| ≤ (K/X)|M₂|` uniformly in `0 < c ≤ C`, real `X ≥ X₀`.
-/

@[expose] public section

open Complex Set
open scoped Real goldenRatio

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z8 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46
  MockTheta.N51 MockTheta.N53

/-- `|W(a) + φ| ≤ 4a` for `0 < a ≤ 0.01`. -/
lemma n63_h_W_lip {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) : ‖n46_W a + (φ : ℂ)‖ ≤ 4 * a := by
  obtain ⟨hg2, hg1, hg3⟩ := n63_c_gold
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  set W := n46_W a
  have hW : W ^ 2 + W = cexp (-(2 * π * a * I)) := n46_W_eq a
  have h3 : ‖W + (φ : ℂ)‖ ≤ 0.03 := n63_c_W_near0 h0 h1
  have hfac : (W + φ) * (W - φ + 1) = cexp (-(2 * π * a * I)) - 1 := by
    rw [← hW]
    have : ((φ : ℝ) : ℂ) ^ 2 = φ + 1 := by exact_mod_cast hg2
    linear_combination -this
  have he : ‖cexp (-(2 * π * a * I)) - 1‖ ≤ 2 * π * a * Real.exp (2 * π * a) := by
    have h := n63_c_exp_sub_one (-(2 * π * a * I))
    have hn : ‖-(2 * (π : ℂ) * a * I)‖ = 2 * π * a := by
      rw [norm_neg, show (2 * (π : ℂ) * a * I) = ((2 * π * a : ℝ) : ℂ) * I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rwa [hn] at h
  have hexp : Real.exp (2 * π * a) ≤ 1.1 := by
    have : 2 * π * a ≤ 0.08 := by nlinarith
    calc Real.exp (2 * π * a) ≤ Real.exp 0.08 := Real.exp_le_exp.2 this
      _ ≤ 1.1 := by
        have := Real.exp_bound' (x := 0.08) (by norm_num) (by norm_num) (n := 2) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at this
        linarith
  have hlow : 2.2 ≤ ‖W - φ + 1‖ := by
    have e : W - φ + 1 = (W + φ) - ((2 * φ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    have := norm_sub_norm_le (((2 * φ - 1 : ℝ) : ℂ)) (W + φ)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    linarith
  have key : ‖W + (φ : ℂ)‖ * ‖W - φ + 1‖ ≤ 2 * π * a * 1.1 := by
    rw [← norm_mul, hfac]
    exact he.trans (by gcongr)
  nlinarith [norm_nonneg (W + (φ : ℂ))]

lemma n63_h_logphi : (Real.log φ⁻¹ : ℂ) = Complex.log ((φ⁻¹ : ℝ) : ℂ) :=
  Complex.ofReal_log (inv_pos.2 Real.goldenRatio_pos).le

/-- `|w₁(a) − w*| ≤ 8a`, `w* = −log φ = Log φ⁻¹`. -/
lemma n63_h_w1_lip {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) :
    ‖n53_w1 a - ((-Real.log φ : ℝ) : ℂ)‖ ≤ 8 * a := by
  obtain ⟨hg2, hg1, hg3⟩ := n63_c_gold
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hinv : φ⁻¹ = φ - 1 :=
    (eq_inv_of_mul_eq_one_left (by nlinarith : (φ - 1) * φ = 1)).symm
  have hinv6 : 0.618 ≤ φ⁻¹ := by rw [hinv]; linarith
  have hW1 : ‖n46_W1 a - ((φ⁻¹ : ℝ) : ℂ)‖ ≤ 4 * a := by
    have e : n46_W1 a - ((φ⁻¹ : ℝ) : ℂ) = -(n46_W a + (φ : ℂ)) := by
      rw [n46_W1, hinv]; push_cast; ring
    rw [e, norm_neg]; exact n63_h_W_lip h0 h1
  set s := Metric.closedBall ((φ⁻¹ : ℝ) : ℂ) 0.04
  have hre : ∀ z ∈ s, 0.57 ≤ z.re := by
    intro z hz
    have h := Metric.mem_closedBall.1 hz
    rw [dist_eq_norm] at h
    have := abs_re_le_norm (z - ((φ⁻¹ : ℝ) : ℂ))
    rw [sub_re, Complex.ofReal_re] at this
    have := abs_le.1 (this.trans h)
    linarith
  have hderiv : ∀ z ∈ s, HasDerivWithinAt Complex.log z⁻¹ s z := fun z hz ↦
    (Complex.hasDerivAt_log (Or.inl (by linarith [hre z hz]))).hasDerivWithinAt
  have hbd : ∀ z ∈ s, ‖z⁻¹‖ ≤ 2 := by
    intro z hz
    have h1 : 0.57 ≤ ‖z‖ := (hre z hz).trans ((le_abs_self _).trans (abs_re_le_norm z))
    rw [norm_inv]
    calc ‖z‖⁻¹ ≤ (0.57 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ ≤ 2 := by norm_num
  have hx : ((φ⁻¹ : ℝ) : ℂ) ∈ s := Metric.mem_closedBall_self (by norm_num)
  have hy : n46_W1 a ∈ s := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  have h := (convex_closedBall _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hx hy
  have e : ((-Real.log φ : ℝ) : ℂ) = Complex.log ((φ⁻¹ : ℝ) : ℂ) := by
    rw [← n63_h_logphi, Real.log_inv]
  rw [n53_w1, e]
  linarith

/-- `|V_a(w*) − V_a(w₁)| ≤ 5|w* − w₁|²` for `0 < a ≤ 0.01`. -/
lemma n63_h_taylor {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) :
    ‖n53_Va a ((-Real.log φ : ℝ) : ℂ) - n53_Va a (n53_w1 a)‖ ≤
      5 * ‖((-Real.log φ : ℝ) : ℂ) - n53_w1 a‖ ^ 2 := by
  have hXs := z8_Xs_bounds
  have hXd : z8_Xs = Real.log φ := rfl
  rw [hXd] at hXs
  set ws : ℂ := ((-Real.log φ : ℝ) : ℂ)
  set w1 := n53_w1 a
  have hw1 : ‖w1 - ws‖ ≤ 8 * a := n63_h_w1_lip h0 h1
  set B := Metric.closedBall ws 0.1
  have hreB : ∀ w ∈ B, w.re ≤ -0.3 := by
    intro w hw
    have h := Metric.mem_closedBall.1 hw
    rw [dist_eq_norm] at h
    have := abs_re_le_norm (w - ws)
    rw [sub_re, Complex.ofReal_re] at this
    have := abs_le.1 (this.trans h)
    linarith
  have hexp3 : Real.exp (-0.3) ≤ 0.8 := by
    have h : (1.3 : ℝ) ≤ Real.exp 0.3 := by
      have := Real.add_one_le_exp (0.3 : ℝ); norm_num at this ⊢; linarith
    rw [Real.exp_neg]
    calc (Real.exp 0.3)⁻¹ ≤ (1.3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ ≤ 0.8 := by norm_num
  have hE : ∀ w ∈ B, ‖cexp w‖ ≤ 0.8 := by
    intro w hw
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.2 (hreB w hw)).trans hexp3
  have hslit : ∀ w ∈ B, 1 + cexp w ∈ slitPlane := by
    intro w hw
    refine Or.inl ?_
    have := (abs_re_le_norm (cexp w)).trans (hE w hw)
    rw [add_re, one_re]
    linarith [(abs_le.1 this).1]
  have hd2 : ∀ w ∈ B, ‖-1 - cexp w / (1 + cexp w)‖ ≤ 5 := by
    intro w hw
    have hl : 0.2 ≤ ‖1 + cexp w‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-cexp w)
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith [hE w hw]
    calc ‖-1 - cexp w / (1 + cexp w)‖ ≤ ‖(-1 : ℂ)‖ + ‖cexp w / (1 + cexp w)‖ := norm_sub_le _ _
      _ ≤ 1 + 0.8 / 0.2 := by
          rw [norm_neg, norm_one, norm_div]
          gcongr
          · exact hE w hw
      _ ≤ 5 := by norm_num
  have hw1B : w1 ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith
  -- `|V_a′(w)| ≤ 5|w − w₁|` on `B`
  have hV1 : ∀ w ∈ B, ‖n63_c_VL1 a w‖ ≤ 5 * ‖w - w1‖ := by
    intro w hw
    have h := (convex_closedBall ws 0.1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (n63_c_hasDerivAt_VL1 a (hslit z hz)).hasDerivWithinAt) hd2 hw1B hw
    rwa [n63_c_VL1_w1 h0 (by linarith), sub_zero] at h
  -- on the segment `[w₁, w*]`
  set S := segment ℝ w1 ws
  have hSB : S ⊆ B := (convex_closedBall ws 0.1).segment_subset hw1B (Metric.mem_closedBall_self
    (by norm_num))
  have hSr : S ⊆ Metric.closedBall w1 ‖ws - w1‖ :=
    (convex_closedBall w1 _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
  have hbd : ∀ w ∈ S, ‖n63_c_VL1 a w‖ ≤ 5 * ‖ws - w1‖ := by
    intro w hw
    refine (hV1 w (hSB hw)).trans ?_
    have := Metric.mem_closedBall.1 (hSr hw)
    rw [dist_eq_norm] at this
    gcongr
  have h := (convex_segment w1 ws).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (n63_c_hasDerivAt_VL a (hslit z (hSB hz))).hasDerivWithinAt) hbd
    (left_mem_segment ℝ w1 ws) (right_mem_segment ℝ w1 ws)
  calc ‖n53_Va a ws - n53_Va a w1‖ ≤ 5 * ‖ws - w1‖ * ‖ws - w1‖ := h
    _ = 5 * ‖ws - w1‖ ^ 2 := by ring

/-- `V_0(w*) = −π²/15`. -/
lemma n63_h_V0 : n53_Va 0 ((-Real.log φ : ℝ) : ℂ) = -((π ^ 2 / 15 : ℝ) : ℂ) := by
  have h := z8_U_Xs
  have hXd : z8_Xs = Real.log φ := rfl
  rw [hXd] at h
  unfold z8_U at h
  unfold n53_Va
  have e : -((π ^ 2 / 15 : ℝ) : ℂ) = ((π ^ 2 / 60 : ℝ) : ℂ) - (π : ℂ) ^ 2 / 12 := by
    push_cast; ring
  rw [e, ← h]
  push_cast
  ring

/-- The main term of Theorem 285 (2):
`M₂ = (2πb)^{−1}·φ^{−c}·e^{−iπX/30}·e^{−iπ/4}·(2π/√X)·(φ/√5)^{1/2}`, `b = z9_b (1/X)`. -/
def n63_h_M2 (c X : ℝ) : ℂ :=
  (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * ((φ ^ (-c) : ℝ) : ℂ) * cexp (-(π * I * X / 30)) *
    cexp (-(π * I / 4)) * ((2 * π / Real.sqrt X : ℝ) : ℂ) * ((Real.sqrt (φ / √5) : ℝ) : ℂ)

lemma n63_h_d_eq : cexp (-(π * I / 4)) = n63_c_d := by
  rw [n63_c_d, show -((π : ℂ) * I / 4) = ((-(π / 4)) : ℝ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- `q₀ = (1 + φ⁻¹)/(1 + 2φ⁻¹) = φ/√5`. -/
lemma n63_h_q0 : (1 + φ⁻¹) / (1 + 2 * φ⁻¹) = φ / √5 := by
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < √5 := by positivity
  have hφ : φ = (1 + √5) / 2 := rfl
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  rw [div_eq_div_iff (by positivity) h5p.ne']
  field_simp
  nlinarith

/-- The square root of `M_dec`: `(2πt(1 + W₁)/(1 + 2W₁))^{1/2} = e^{−iπ/4}·u` with
`|u − √(4π²x·φ/√5)| ≤ 6a·√(4π²x·φ/√5)`. -/
lemma n63_h_sqrt {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 0.01) {x : ℝ} (hx : 0 < x) :
    ∃ u : ℂ, (2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^ (1 / 2 : ℂ) =
      n63_c_d * u ∧ ‖u - (Real.sqrt (4 * π ^ 2 * x * (φ / √5)) : ℂ)‖ ≤
        6 * a * Real.sqrt (4 * π ^ 2 * x * (φ / √5)) := by
  obtain ⟨hg2, hg1, hg3⟩ := n63_c_gold
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hinv : φ⁻¹ = φ - 1 :=
    (eq_inv_of_mul_eq_one_left (by nlinarith : (φ - 1) * φ = 1)).symm
  have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < √5 := by positivity
  have h5b : √5 < 2.237 := by nlinarith
  set W1 := n46_W1 a
  have hW1 : ‖W1 - ((φ⁻¹ : ℝ) : ℂ)‖ ≤ 4 * a := by
    have e : W1 - ((φ⁻¹ : ℝ) : ℂ) = -(n46_W a + (φ : ℂ)) := by
      simp only [W1, n46_W1, hinv]; push_cast; ring
    rw [e, norm_neg]; exact n63_h_W_lip h0 h1
  have hinv6 : 0.618 ≤ φ⁻¹ := by rw [hinv]; linarith
  have hW1re : 0.57 ≤ W1.re := by
    have := abs_re_le_norm (W1 - ((φ⁻¹ : ℝ) : ℂ))
    rw [sub_re, Complex.ofReal_re] at this
    have := abs_le.1 (this.trans hW1)
    linarith
  have hD1 : 1 ≤ ‖1 + 2 * W1‖ := by
    have := re_le_norm (1 + 2 * W1)
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
    linarith
  have hD1ne : 1 + 2 * W1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at hD1; linarith
  set q0 : ℝ := φ / √5 with hq0
  have hq0e : (1 + φ⁻¹) / (1 + 2 * φ⁻¹) = q0 := n63_h_q0
  have hq0l : 0.72 ≤ q0 := by
    rw [hq0, le_div_iff₀ h5p]; nlinarith
  set q1 := (1 + W1) / (1 + 2 * W1)
  set p : ℂ := ((φ⁻¹ : ℝ) : ℂ)
  have hp1 : (1 : ℝ) ≤ 1 + 2 * φ⁻¹ := by linarith
  have hpn : ‖1 + 2 * p‖ = 1 + 2 * φ⁻¹ := by
    rw [show 1 + 2 * p = ((1 + 2 * φ⁻¹ : ℝ) : ℂ) by simp only [p]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hpne : 1 + 2 * p ≠ 0 := fun h ↦ by rw [h, norm_zero] at hpn; linarith
  have hq0c : (q0 : ℂ) = (1 + p) / (1 + 2 * p) := by
    rw [← hq0e]; simp only [p]; push_cast; ring
  have hq : q1 - (q0 : ℂ) = (p - W1) / ((1 + 2 * W1) * (1 + 2 * p)) := by
    rw [hq0c, div_sub_div _ _ hD1ne hpne]; congr 1; ring
  have hq1 : ‖q1 - (q0 : ℂ)‖ ≤ 4 * a := by
    rw [hq, norm_div, norm_mul, hpn, norm_sub_rev, div_le_iff₀ (by positivity)]
    calc ‖W1 - p‖ ≤ 4 * a := hW1
      _ = 4 * a * (1 * 1) := by ring
      _ ≤ 4 * a * (‖1 + 2 * W1‖ * (1 + 2 * φ⁻¹)) := by gcongr
  have hq1re : 0 < q1.re := by
    have := abs_re_le_norm (q1 - (q0 : ℂ))
    rw [sub_re, Complex.ofReal_re] at this
    have := abs_le.1 (this.trans hq1)
    linarith
  set Y := ((4 * π ^ 2 * x : ℝ) : ℂ) * q1
  have hk : 0 < 4 * π ^ 2 * x := by positivity
  have hYre : 0 < Y.re := by
    simp only [Y, re_ofReal_mul]; positivity
  have hZ : 2 * π * (-2 * π * I * x) * (1 + W1) / (1 + 2 * W1) = -I * Y := by
    simp only [Y, q1]; push_cast; ring
  rw [hZ, (n63_c_sqrt_rot hYre).1]
  refine ⟨Y ^ (1 / 2 : ℂ), rfl, ?_⟩
  set u := Y ^ (1 / 2 : ℂ)
  set v := Real.sqrt (4 * π ^ 2 * x * q0)
  have hv : 0 < v := Real.sqrt_pos.2 (by positivity)
  have hv2 : v ^ 2 = 4 * π ^ 2 * x * q0 := Real.sq_sqrt (by positivity)
  have hY0 : Y ≠ 0 := fun h ↦ by rw [h] at hYre; simp at hYre
  have hure : 0 < u.re := n63_c_sqrt_re_pos hY0 (fun h ↦ by linarith [h.1])
  have hu2 : u ^ 2 = Y := n63_c_sqrt_sq Y
  have hprod : (u - v) * (u + v) = ((4 * π ^ 2 * x : ℝ) : ℂ) * (q1 - q0) := by
    have : ((v : ℂ)) ^ 2 = ((4 * π ^ 2 * x : ℝ) : ℂ) * q0 := by
      rw [← Complex.ofReal_pow, hv2]; push_cast; ring
    linear_combination hu2 - this
  have hsum : v ≤ ‖u + v‖ := by
    have := re_le_norm (u + v)
    rw [add_re, Complex.ofReal_re] at this
    linarith
  have h2 : ‖u - v‖ * v ≤ 4 * π ^ 2 * x * (4 * a) := by
    have := congrArg norm hprod
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le] at this
    calc ‖u - v‖ * v ≤ ‖u - v‖ * ‖u + v‖ := by gcongr
      _ = 4 * π ^ 2 * x * ‖q1 - q0‖ := this
      _ ≤ 4 * π ^ 2 * x * (4 * a) := by gcongr
  -- `4π²x = v²/q0 ≤ v²/0.72`
  have h3 : 4 * π ^ 2 * x * (4 * a) ≤ 6 * a * v * v := by
    have e : 4 * π ^ 2 * x = v ^ 2 / q0 := by rw [hv2]; field_simp
    rw [e, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : 0 ≤ v ^ 2 * a := by positivity
    nlinarith
  have := h2.trans h3
  exact le_of_mul_le_mul_right (by linarith) hv

/-- `M₂ = (2πb)^{−1}·e^{−iπ/4}·√(4π²x·φ/√5)·e^{−iπX/30 − c·log φ}`, `x = 1/X`. -/
lemma n63_h_M2_eq (c : ℝ) {X : ℝ} (hX : 0 < X) :
    n63_h_M2 c X = (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * n63_c_d *
      ((Real.sqrt (4 * π ^ 2 * X⁻¹ * (φ / √5)) : ℝ) : ℂ) *
        cexp (-(π * I * X / 30) + c * ((-Real.log φ : ℝ) : ℂ)) := by
  have hpi := Real.pi_pos
  have hφ0 : 0 < φ := Real.goldenRatio_pos
  have hs : Real.sqrt (4 * π ^ 2 * X⁻¹ * (φ / √5)) = 2 * π / Real.sqrt X * Real.sqrt (φ / √5) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
      show 4 * π ^ 2 = (2 * π) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hp : ((φ ^ (-c) : ℝ) : ℂ) = cexp (c * ((-Real.log φ : ℝ) : ℂ)) := by
    rw [Real.rpow_def_of_pos hφ0, Complex.ofReal_exp]; push_cast; ring_nf
  rw [n63_h_M2, hs, hp, ← n63_h_d_eq, Complex.exp_add]
  push_cast
  ring

/-- The exponent: `V_a(w₁)/t = −iπX/30 − c·log φ + (V_a(w₁) − V_a(w*))/t`, `a = c/X`. -/
lemma n63_h_expo (c : ℝ) {X : ℝ} (hX : 0 < X) :
    n53_Va (c / X) (n53_w1 (c / X)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) =
      (-(π * I * X / 30) + c * ((-Real.log φ : ℝ) : ℂ)) +
        (n53_Va (c / X) (n53_w1 (c / X)) - n53_Va (c / X) ((-Real.log φ : ℝ) : ℂ)) /
          (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hX' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h0 := n63_h_V0
  have e : n53_Va (c / X) ((-Real.log φ : ℝ) : ℂ) = n53_Va 0 ((-Real.log φ : ℝ) : ℂ) -
      2 * π * I * ((c / X : ℝ) : ℂ) * ((-Real.log φ : ℝ) : ℂ) := by
    unfold n53_Va; push_cast; ring
  rw [e, h0]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **`M_dec(c/X, 1/X) = M₂·(1 + O_C(1/X))`**, uniformly in `0 < c ≤ C`, real `X ≥ X₀`. -/
theorem n63_h_Mdec {C : ℝ} (hC : 0 < C) :
    ∃ X₀ K : ℝ, 0 < X₀ ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X → ∀ c : ℝ, 0 < c → c ≤ C →
      ‖n63_c_Mdec (c / X) X⁻¹ - n63_h_M2 c X‖ ≤ K / X * ‖n63_h_M2 c X‖ := by
  have hpi := Real.pi_pos
  refine ⟨100 * C + 60 * C ^ 2 + 1, 18 * C + 180 * C ^ 2, by positivity, by positivity,
    fun X hX c hc0 hc1 ↦ ?_⟩
  have hX0 : 0 < X := by nlinarith
  have hx : 0 < X⁻¹ := inv_pos.2 hX0
  set a := c / X with ha
  have ha0 : 0 < a := div_pos hc0 hX0
  have ha1 : a ≤ 0.01 := by
    rw [ha, div_le_iff₀ hX0]; nlinarith
  obtain ⟨u, hu, huv⟩ := n63_h_sqrt ha0 ha1 hx
  set v := Real.sqrt (4 * π ^ 2 * X⁻¹ * (φ / √5))
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  set E0 := -(π * I * X / 30) + c * ((-Real.log φ : ℝ) : ℂ)
  set t : ℂ := -2 * π * I * ((X⁻¹ : ℝ) : ℂ)
  set D := (n53_Va a (n53_w1 a) - n53_Va a ((-Real.log φ : ℝ) : ℂ)) / t
  have hnt : ‖t‖ = 2 * π * X⁻¹ := by
    simp only [t]
    rw [show -2 * (π : ℂ) * I * ((X⁻¹ : ℝ) : ℂ) = ((-(2 * π * X⁻¹)) : ℝ) * I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
  have hD : ‖D‖ ≤ 60 * C ^ 2 / X := by
    have h1 := n63_h_taylor ha0 ha1
    have h2 := n63_h_w1_lip ha0 ha1
    rw [norm_sub_rev] at h1
    simp only [D]
    rw [norm_div, hnt, div_le_iff₀ (by positivity)]
    rw [norm_sub_rev] at h2
    have h3 : ‖((-Real.log φ : ℝ) : ℂ) - n53_w1 a‖ ^ 2 ≤ (8 * a) ^ 2 := by gcongr
    have e : 60 * C ^ 2 / X * (2 * π * X⁻¹) = 120 * π * C ^ 2 / X ^ 2 := by
      field_simp; ring
    rw [e]
    have hac : a ^ 2 ≤ C ^ 2 / X ^ 2 := by
      rw [ha, div_pow]; gcongr
    have hpi4 := Real.pi_gt_three
    calc ‖n53_Va a (n53_w1 a) - n53_Va a ((-Real.log φ : ℝ) : ℂ)‖
        ≤ 5 * ‖((-Real.log φ : ℝ) : ℂ) - n53_w1 a‖ ^ 2 := h1
      _ ≤ 5 * (8 * a) ^ 2 := by gcongr
      _ = 320 * a ^ 2 := by ring
      _ ≤ 320 * (C ^ 2 / X ^ 2) := by gcongr
      _ ≤ 120 * π * C ^ 2 / X ^ 2 := by
          rw [mul_div_assoc]; gcongr; nlinarith
  have hD1 : ‖D‖ ≤ 1 := by
    refine hD.trans ?_
    rw [div_le_one hX0]; nlinarith
  have hexp1 : Real.exp ‖D‖ ≤ 3 :=
    (Real.exp_le_exp.2 hD1).trans (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith)
  have heD : ‖cexp D‖ ≤ 3 := by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.2 (re_le_norm D)).trans hexp1
  have heD1 : ‖cexp D - 1‖ ≤ 3 * ‖D‖ := by
    refine (n63_c_exp_sub_one D).trans ?_
    nlinarith [norm_nonneg D]
  have hMd : n63_c_Mdec a X⁻¹ = (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * n63_c_d * cexp E0 *
      (u * cexp D) := by
    rw [n63_c_Mdec, hu, show (n53_Va a (n53_w1 a)) / (-2 * π * I * ((X⁻¹ : ℝ) : ℂ)) = E0 + D
      from n63_h_expo c hX0, Complex.exp_add]
    ring
  have hM2 : n63_h_M2 c X = (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * n63_c_d * cexp E0 * (v : ℂ) := by
    rw [n63_h_M2_eq c hX0]; ring
  set A := (2 * π * z9_b ((X⁻¹ : ℝ) : ℂ))⁻¹ * n63_c_d * cexp E0
  have key : ‖u * cexp D - v‖ ≤ (18 * C + 180 * C ^ 2) / X * v := by
    have e : u * cexp D - v = (u - v) * cexp D + v * (cexp D - 1) := by ring
    rw [e]
    have hu6 : ‖u - v‖ ≤ 6 * C / X * v := by
      have : a ≤ C / X := by rw [ha]; gcongr
      calc ‖u - v‖ ≤ 6 * a * v := huv
        _ ≤ 6 * (C / X) * v := by gcongr
        _ = 6 * C / X * v := by ring
    calc ‖(u - v) * cexp D + v * (cexp D - 1)‖ ≤ ‖u - v‖ * ‖cexp D‖ + v * ‖cexp D - 1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv]
      _ ≤ 6 * C / X * v * 3 + v * (3 * (60 * C ^ 2 / X)) := by
          gcongr
          exact heD1.trans (by gcongr)
      _ = (18 * C + 180 * C ^ 2) / X * v := by ring
  rw [hMd, hM2, ← mul_sub, norm_mul A, norm_mul A, Complex.norm_real, Real.norm_of_nonneg hv]
  calc ‖A‖ * ‖u * cexp D - v‖ ≤ ‖A‖ * ((18 * C + 180 * C ^ 2) / X * v) := by gcongr
    _ = (18 * C + 180 * C ^ 2) / X * (‖A‖ * v) := by ring

end MockTheta.N63
