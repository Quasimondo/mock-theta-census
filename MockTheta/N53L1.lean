module

public import MockTheta.N53Base
import Mathlib.Tactic

/-!
# v258 Lemma P351 (1), part 1: the decaying saddle `w₁` with constants uniform on `[a₁, a₂]`

Notation of v19 §4 and v258 §2 at real `0 < a < 1`: `W = N46.n46_W a` the root of
`W² + W = e^{−2πia}` with `Im W > 0`, `W₁ = −1 − W` (`N46.n46_W1 a`) the root with `Im W₁ < 0`,
`w₁ = Log W₁` (`n53_w1 a`), `η₁ = Im w₁ = arg W₁`.

* `n53_l_arg_sub`: `arg x − arg y = arg(x/y)` for `Im x, Im y < 0`;
* `n53_l_norm_le_two`, `n53_l_norm_W_ge`: `|W|, |W₁| ≤ 2` and `|W| = |1 + W₁| ≥ ½`;
* `n53_l_saddle`: the critical point `w₁ + 2πia + Log(1 + W₁) = 0`
  (v19 §4: `arg W₁ + arg(1 + W₁) = −2πa` exactly);
* `n53_l_valley`: the valley conditions `−2πa < η₁ < −πa` of v19 §4;
* `n53_l_eta_le`: `|η₁| ≤ π − Im W/2` (the distance of the contour `Im w = η₁` from the edges
  `Im w = ±π` of the strip);
* `n53_l_unif`: `Im W(a) ≥ m > 0` on `[a₁, a₂] ⊂ (0, 1)` (compactness).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N46

/-- `arg x − arg y = arg(x/y)` for two points of the open lower half-plane. -/
lemma n53_l_arg_sub {x y : ℂ} (hx : x.im < 0) (hy : y.im < 0) :
    x.arg - y.arg = (x / y).arg := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy
  have h1 := Complex.arg_neg_iff.2 hx
  have h2 := Complex.arg_neg_iff.2 hy
  have h3 := Complex.neg_pi_lt_arg x
  have h4 := Complex.neg_pi_lt_arg y
  have e := Complex.arg_div_coe_angle hx0 hy0
  rw [← Real.Angle.coe_sub] at e
  have := congrArg Real.Angle.toReal e
  rw [Real.Angle.toReal_coe_eq_self_iff.2 ⟨neg_pi_lt_arg _, arg_le_pi _⟩,
    Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩] at this
  exact this.symm

lemma n53_l_W1_sq (a : ℝ) : n46_W1 a ^ 2 + n46_W1 a = cexp (-(2 * π * a * I)) := by
  rw [← n46_W_eq a, n46_W1]; ring

lemma n53_l_one_add_W1 (a : ℝ) : 1 + n46_W1 a = -n46_W a := by rw [n46_W1]; ring

lemma n53_l_W1_im (a : ℝ) : (n46_W1 a).im = -(n46_W a).im := by simp [n46_W1]

lemma n53_l_W1_im_neg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : (n46_W1 a).im < 0 := by
  rw [n53_l_W1_im]; linarith [n46_W_im_pos h0 h1]

lemma n53_l_W1_ne {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_W1 a ≠ 0 := fun h ↦ by
  have := n53_l_W1_im_neg h0 h1; rw [h] at this; simp at this

/-- A root of `V² + V = e^{−2πia}` has `|V| ≤ 2` (from `|V|² ≤ 1 + |V|`). -/
lemma n53_l_norm_le_two {a : ℝ} {V : ℂ} (h : V ^ 2 + V = cexp (-(2 * π * a * I))) : ‖V‖ ≤ 2 := by
  have h1 : V ^ 2 = cexp (-(2 * π * a * I)) - V := by linear_combination h
  have h2 : ‖V‖ ^ 2 ≤ 1 + ‖V‖ := by
    rw [← norm_pow, h1]
    exact (norm_sub_le _ _).trans (by rw [n46_norm_e])
  nlinarith [norm_nonneg V]

lemma n53_l_norm_W_le (a : ℝ) : ‖n46_W a‖ ≤ 2 := n53_l_norm_le_two (n46_W_eq a)

lemma n53_l_norm_W1_le (a : ℝ) : ‖n46_W1 a‖ ≤ 2 := n53_l_norm_le_two (n53_l_W1_sq a)

lemma n53_l_norm_one_add_W1 (a : ℝ) : ‖1 + n46_W1 a‖ = ‖n46_W a‖ := by
  rw [n53_l_one_add_W1, norm_neg]

/-- `|W| ≥ ½`, from `|W|·|1 + W| = 1` and `|1 + W| = |W₁| ≤ 2`. -/
lemma n53_l_norm_W_ge (a : ℝ) : 1 / 2 ≤ ‖n46_W a‖ := by
  have h := n46_norm_W_mul a
  have h2 : ‖1 + n46_W a‖ ≤ 2 := by
    rw [show 1 + n46_W a = -n46_W1 a by rw [n46_W1]; ring, norm_neg]
    exact n53_l_norm_W1_le a
  nlinarith [norm_nonneg (n46_W a), norm_nonneg (1 + n46_W a)]

lemma n53_l_exp_w1 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : cexp (n53_w1 a) = n46_W1 a :=
  Complex.exp_log (n53_l_W1_ne h0 h1)

lemma n53_l_w1_im (a : ℝ) : (n53_w1 a).im = (n46_W1 a).arg := by
  rw [n53_w1, Complex.log_im]

/-- **The critical point** (v19 §4): `w₁ + 2πia + Log(1 + W₁) = 0`. -/
lemma n53_l_saddle {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_w1 a + 2 * π * I * a + Complex.log (1 + n46_W1 a) = 0 := by
  have hW1 := n53_l_W1_im_neg h0 h1
  have h1W : (1 + n46_W1 a).im < 0 := by simpa using hW1
  have hne : 1 + n46_W1 a ≠ 0 := fun h ↦ by rw [h] at h1W; simp at h1W
  have he : cexp (n53_w1 a + Complex.log (1 + n46_W1 a)) = cexp (-(2 * π * a * I)) := by
    rw [Complex.exp_add, n53_l_exp_w1 h0 h1, Complex.exp_log hne, ← n53_l_W1_sq a]; ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him := congrArg Complex.im hn
  simp only [add_im, n53_l_w1_im, Complex.log_im, neg_im, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, intCast_re, intCast_im, re_ofNat, im_ofNat, mul_re] at him
  have a1 := Complex.arg_neg_iff.2 hW1
  have a2 := Complex.arg_neg_iff.2 h1W
  have a3 := Complex.neg_pi_lt_arg (n46_W1 a)
  have a4 := Complex.neg_pi_lt_arg (1 + n46_W1 a)
  have hpi := Real.pi_pos
  have hn1 : (n : ℝ) * π < π := by nlinarith
  have hn2 : -π < (n : ℝ) * π := by nlinarith
  have hn1' : (n : ℝ) < 1 := by nlinarith
  have hn2' : (-1 : ℝ) < n := by nlinarith
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast hn1'
    have : -1 < n := by exact_mod_cast hn2'
    omega
  rw [hn0] at hn
  linear_combination hn

/-- `arg W₁ + 2πa + arg(1 + W₁) = 0`. -/
lemma n53_l_arg_sum {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (n46_W1 a).arg + 2 * π * a + (1 + n46_W1 a).arg = 0 := by
  have h := congrArg Complex.im (n53_l_saddle h0 h1)
  simpa [n53_l_w1_im, Complex.log_im] using h

/-- **The valley conditions** of v19 §4: `−2πa < η₁ < −πa`. -/
lemma n53_l_valley {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -(2 * π * a) < (n46_W1 a).arg ∧ (n46_W1 a).arg < -(π * a) := by
  have hW1 := n53_l_W1_im_neg h0 h1
  have h1W : (1 + n46_W1 a).im < 0 := by simpa using hW1
  have hs := n53_l_arg_sum h0 h1
  have a2 := Complex.arg_neg_iff.2 h1W
  refine ⟨by linarith, ?_⟩
  -- `arg(1 + W₁) − arg W₁ = arg((1 + W₁)/W₁) > 0`
  have hq := n53_l_arg_sub h1W hW1
  have hne := n53_l_W1_ne h0 h1
  have hqim : 0 < ((1 + n46_W1 a) / n46_W1 a).im := by
    rw [show (1 + n46_W1 a) / n46_W1 a = (n46_W1 a)⁻¹ + 1 by field_simp]
    rw [add_im, one_im, add_zero, inv_im, neg_div]
    have : 0 < Complex.normSq (n46_W1 a) := Complex.normSq_pos.2 hne
    have : (n46_W1 a).im / Complex.normSq (n46_W1 a) < 0 := div_neg_of_neg_of_pos hW1 this
    linarith
  have hpos : 0 < ((1 + n46_W1 a) / n46_W1 a).arg := by
    have hnn := Complex.arg_nonneg_iff.2 hqim.le
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso
      have hs := Complex.sin_arg ((1 + n46_W1 a) / n46_W1 a)
      rw [← h, Real.sin_zero] at hs
      have : 0 < ((1 + n46_W1 a) / n46_W1 a).im / ‖(1 + n46_W1 a) / n46_W1 a‖ :=
        div_pos hqim (by
          have : (1 + n46_W1 a) / n46_W1 a ≠ 0 := fun h0 ↦ by rw [h0] at hqim; simp at hqim
          exact norm_pos_iff.2 this)
      linarith
  have hpi := Real.pi_pos
  nlinarith

/-- **The contour stays inside the strip**: `|η₁| ≤ π − Im W/2`. -/
lemma n53_l_eta_le {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    |(n46_W1 a).arg| ≤ π - (n46_W a).im / 2 := by
  have hW := n46_W_im_pos h0 h1
  have h1W : 0 < (1 + n46_W a).im := by simpa using hW
  have e : n46_W1 a = -(1 + n46_W a) := by rw [n46_W1]; ring
  have harg : (n46_W1 a).arg = (1 + n46_W a).arg - π := by
    rw [e, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h1W]
  have hneg := Complex.arg_neg_iff.2 (n53_l_W1_im_neg h0 h1)
  have hle : (1 + n46_W a).im / 2 ≤ (1 + n46_W a).arg := by
    have hs := Complex.sin_arg (1 + n46_W a)
    have hnn := Complex.arg_nonneg_iff.2 h1W.le
    have hsle := Real.sin_le hnn
    have hn2 : ‖1 + n46_W a‖ ≤ 2 := by
      rw [show 1 + n46_W a = -n46_W1 a by rw [n46_W1]; ring, norm_neg]
      exact n53_l_norm_W1_le a
    have hnp : 0 < ‖1 + n46_W a‖ := norm_pos_iff.2 (fun h ↦ by rw [h] at h1W; simp at h1W)
    have : (1 + n46_W a).im / 2 ≤ (1 + n46_W a).im / ‖1 + n46_W a‖ :=
      div_le_div_of_nonneg_left h1W.le hnp hn2
    linarith
  have him : (1 + n46_W a).im = (n46_W a).im := by simp
  rw [abs_of_neg hneg, harg]
  rw [him] at hle
  linarith

/-- **Uniformity on `[a₁, a₂]`**: `Im W(a) ≥ m > 0`. -/
lemma n53_l_unif {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ a ∈ Icc a₁ a₂, m ≤ (n46_W a).im := by
  rcases lt_or_ge a₂ a₁ with h | h
  · exact ⟨1, one_pos, fun a ha ↦ absurd (ha.1.trans ha.2) (not_le.2 h)⟩
  have hc : ContinuousOn (fun a ↦ (n46_W a).im) (Icc a₁ a₂) := fun a ha ↦
    (Complex.continuous_im.continuousAt.comp
      (n46_hasDerivAt_W (by linarith [ha.1]) (by linarith [ha.2])).continuousAt).continuousWithinAt
  obtain ⟨a₀, ha₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h) hc
  exact ⟨(n46_W a₀).im, n46_W_im_pos (by linarith [ha₀.1]) (by linarith [ha₀.2]),
    fun a ha ↦ hmin ha⟩

end MockTheta.N53
