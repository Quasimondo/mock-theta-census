module

public import MockTheta.N51DecV
import Mathlib.Tactic

/-!
# v26 Lemma V: on the horizontal line through the saddle, `Re V` has its maximum at the saddle

Notation of v19 §4, v26 §3: `0 < a < 1`, `W` a root of `W² + W = e^{−2πia}` with `Im W < 0`,
`w₁ = Log W = r₁ + iη₁`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)` (`n51_dV a`).

* `n54_a_g`: `g(λ) = λ⁴ + 2cλ³ + λ² = λ²·|1 + λe^{iη₁}|²`, `c = cos η₁`;
* `n54_a_g_deriv_pos`: where `g ≥ 1` (and `λ > 0`, `c ≥ −1`), `g′ > 0`: if
  `2λ² + 3cλ + 1 ≤ 0` then `g ≤ λ²(1 − λ²)/3 ≤ 1/12`;
* `n54_a_g_up`: hence once `g(λ′) ≥ 1`, `g(μ) > 1` for all `μ > λ′` (a barrier argument,
  `image_le_of_deriv_right_lt_deriv_boundary`, then strict monotonicity);
* `n54_a_lemmaV`: **Lemma V**: `R(r) = Re V(r + iη₁)` has `R′(r) = −½·log g(e^r)`, so `R`
  increases strictly up to `r₁` and decreases strictly after it.

The argument for the sign of `g − 1` replaces the case distinction `c ≷ −2√2/3` of the text by
the observation that `g′ ≤ 0` forces `g ≤ 1/12`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N54

open MockTheta.N51

/-- `g(λ) = λ⁴ + 2cλ³ + λ²`. -/
def n54_a_g (c l : ℝ) : ℝ := l ^ 4 + 2 * c * l ^ 3 + l ^ 2

lemma n54_a_g_hasDeriv (c l : ℝ) :
    HasDerivAt (n54_a_g c) (4 * l ^ 3 + 6 * c * l ^ 2 + 2 * l) l := by
  have := (((hasDerivAt_pow 4 l).add ((hasDerivAt_pow 3 l).const_mul (2 * c))).add
    (hasDerivAt_pow 2 l))
  convert this using 1
  · funext y; simp [n54_a_g]
  · push_cast; ring

/-- Where `g ≥ 1`, `g′ > 0`. -/
lemma n54_a_g_deriv_pos {c l : ℝ} (hc : -1 ≤ c) (hl : 0 < l) (h1 : 1 ≤ n54_a_g c l) :
    0 < 4 * l ^ 3 + 6 * c * l ^ 2 + 2 * l := by
  unfold n54_a_g at h1
  by_contra hneg
  push_neg at hneg
  have hq : 2 * l ^ 2 + 3 * c * l + 1 ≤ 0 := by nlinarith
  -- then `l² + 2cl + 1 ≤ (1 − l²)/3`
  have hc0 : c < 0 := by nlinarith
  have h2 : l ^ 2 + 2 * c * l + 1 ≤ (1 - l ^ 2) / 3 := by nlinarith
  have h3 : n54_a_g c l ≤ l ^ 2 * ((1 - l ^ 2) / 3) := by
    unfold n54_a_g
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg l)
    nlinarith
  unfold n54_a_g at h3
  nlinarith [sq_nonneg (l ^ 2 - 1 / 2)]

/-- Once `g(λ′) ≥ 1`, `g(μ) > 1` for every `μ > λ′`. -/
lemma n54_a_g_up {c l μ : ℝ} (hc : -1 ≤ c) (hl : 0 < l) (h1 : 1 ≤ n54_a_g c l) (hμ : l < μ) :
    1 < n54_a_g c μ := by
  have hge : ∀ y ∈ Icc l μ, (fun _ ↦ (1 : ℝ)) y ≤ n54_a_g c y :=
    image_le_of_deriv_right_lt_deriv_boundary (f' := fun _ ↦ 0) continuousOn_const
      (fun _ _ ↦ hasDerivWithinAt_const _ _ _) h1 (fun y ↦ n54_a_g_hasDeriv c y)
      (fun y hy hy1 ↦ n54_a_g_deriv_pos hc (hl.trans_le hy.1) (le_of_eq hy1))
  have hmono : StrictMonoOn (n54_a_g c) (Icc l μ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc l μ)
      (fun y _ ↦ (n54_a_g_hasDeriv c y).continuousAt.continuousWithinAt) fun y hy ↦ ?_
    rw [interior_Icc] at hy
    rw [(n54_a_g_hasDeriv c y).deriv]
    exact n54_a_g_deriv_pos hc (hl.trans hy.1) (hge y (Ioo_subset_Icc_self hy))
  exact h1.trans_lt (hmono (left_mem_Icc.2 hμ.le) (right_mem_Icc.2 hμ.le) hμ)

/-- The sign of `g − 1`: `g(λ) < 1` for `0 < λ < λ₀` and `g(λ) > 1` for `λ > λ₀`, where
`g(λ₀) = 1`. -/
lemma n54_a_g_sign {c l₀ l : ℝ} (hc : -1 ≤ c) (hl₀ : 0 < l₀) (h₀ : n54_a_g c l₀ = 1)
    (hl : 0 < l) : (l < l₀ → n54_a_g c l < 1) ∧ (l₀ < l → 1 < n54_a_g c l) := by
  refine ⟨fun h ↦ ?_, fun h ↦ n54_a_g_up hc hl₀ h₀.ge h⟩
  by_contra hn
  push_neg at hn
  have := n54_a_g_up hc hl hn h
  linarith

/-- `|e^w + e^{2w}|² = g(e^r)` on the line `w = r + iη`, `c = cos η`. -/
lemma n54_a_normSq (r η : ℝ) :
    Real.exp r ^ 2 * Complex.normSq (1 + cexp (r + η * I)) =
      n54_a_g (Real.cos η) (Real.exp r) := by
  have e : cexp ((r : ℂ) + η * I) = ((Real.exp r * Real.cos η : ℝ) : ℂ) +
      ((Real.exp r * Real.sin η : ℝ) : ℂ) * I := by
    rw [Complex.exp_add, Complex.exp_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  rw [e, Complex.normSq_apply]
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, add_im, one_im, mul_im, zero_add]
  unfold n54_a_g
  have hs := Real.sin_sq_add_cos_sq η
  linear_combination (Real.exp r ^ 4) * hs

/-- The derivative of `R(r) = Re V(r + iη)`: `R′(r) = −r − log|1 + e^{r+iη}|`. -/
lemma n54_a_R_hasDeriv (a : ℝ) {η : ℝ} (hη : |η| < π) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (n51_dV a (s + η * I)).re)
      (-r - Real.log ‖1 + cexp (r + η * I)‖) r := by
  have hw : |((r : ℂ) + η * I).im| < π := by simpa using hη
  have h := n51_dv_hasDeriv a hw
  have h2 : HasDerivAt (fun w : ℂ ↦ n51_dV a (w + η * I)) (n51_dV1 a (r + η * I)) (r : ℂ) := by
    have := h.comp (r : ℂ) ((hasDerivAt_id (r : ℂ)).add_const (η * I))
    simp only [id, mul_one] at this
    exact this
  have h3 := h2.real_of_complex
  convert h3 using 1
  simp [n51_dV1, Complex.log_re]

/-- **Lemma V** of v26. Let `a ∈ ℝ`, `W` with `W² + W = e^{−2πia}` and `Im W < 0`,
`w₁ = Log W = r₁ + iη₁`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)`. On the line `w = r + iη₁`,
`Re V(w) < Re V(w₁)` for `r ≠ r₁`; more precisely `r ↦ Re V(r + iη₁)` is strictly increasing on
`(−∞, r₁]` and strictly decreasing on `[r₁, ∞)`.

Scope: every real `a` (the text: `0 < a < 1`, where the root with `Im W < 0` is the one of v19);
`Li₂ = V189.Li2c` (principal branch). The sign of `g − 1` is proved by a barrier argument
(`g′ > 0` wherever `g ≥ 1`), not by the case distinction of the text.
[formalises: v26 Lemma V] -/
theorem n54_a_lemmaV {a : ℝ} {W : ℂ} (hW : W ^ 2 + W = cexp (-(2 * π * I * a)))
    (hWi : W.im < 0) :
    StrictMonoOn (fun r : ℝ ↦ (n51_dV a (r + (Complex.log W).im * I)).re)
        (Iic (Complex.log W).re) ∧
    StrictAntiOn (fun r : ℝ ↦ (n51_dV a (r + (Complex.log W).im * I)).re)
        (Ici (Complex.log W).re) ∧
    ∀ r : ℝ, r ≠ (Complex.log W).re →
      (n51_dV a (r + (Complex.log W).im * I)).re < (n51_dV a (Complex.log W)).re := by
  have hW0 : W ≠ 0 := n51_dw_ne hWi
  set η := (Complex.log W).im with hηdef
  set r₁ := (Complex.log W).re with hr₁def
  have hηW : η = arg W := by rw [hηdef, Complex.log_im]
  have hr₁W : r₁ = Real.log ‖W‖ := by rw [hr₁def, Complex.log_re]
  have hη : |η| < π := by
    obtain ⟨h1, h2⟩ := n51_dw_arg hWi
    rw [hηW, abs_lt]; constructor <;> linarith
  have hc : -1 ≤ Real.cos η := Real.neg_one_le_cos η
  set R := fun r : ℝ ↦ (n51_dV a (r + η * I)).re with hR
  have hd := n54_a_R_hasDeriv a hη
  have hns : ∀ r : ℝ, Complex.normSq (1 + cexp (r + η * I)) ≠ 0 := by
    intro r h0
    rw [Complex.normSq_eq_zero] at h0
    have := congrArg Complex.im h0
    simp only [add_im, one_im, zero_im, zero_add] at this
    rw [Complex.exp_im] at this
    have hs : Real.sin η ≠ 0 := by
      rw [hηW]
      exact (Real.sin_neg_of_neg_of_neg_pi_lt (n51_dw_arg hWi).2 (n51_dw_arg hWi).1).ne
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at this
    exact hs (by simpa [Real.exp_ne_zero] using this)
  have hgpos : ∀ r : ℝ, 0 < n54_a_g (Real.cos η) (Real.exp r) := fun r ↦ by
    rw [← n54_a_normSq]
    exact mul_pos (by positivity) ((Complex.normSq_nonneg _).lt_of_ne (hns r).symm)
  -- `R′(r) = −½ log g(e^r)`
  have hRd : ∀ r : ℝ, -r - Real.log ‖1 + cexp (r + η * I)‖ =
      -(1 / 2) * Real.log (n54_a_g (Real.cos η) (Real.exp r)) := by
    intro r
    rw [← n54_a_normSq, Real.log_mul (by positivity) (hns r), Real.log_pow, Real.log_exp,
      ← Complex.sq_norm, Real.log_pow]
    push_cast; ring
  -- `g(|W|) = 1`
  have hg₀ : n54_a_g (Real.cos η) ‖W‖ = 1 := by
    have h1 : ‖W‖ ^ 2 * Complex.normSq (1 + W) = 1 := by
      rw [← Complex.sq_norm, ← mul_pow, ← norm_mul,
        show W * (1 + W) = W ^ 2 + W by ring, hW, Complex.norm_exp]
      simp
    have h2 := n54_a_normSq r₁ η
    have hWe : cexp ((r₁ : ℂ) + η * I) = W := by
      rw [hr₁def, hηdef, ← Complex.re_add_im (Complex.log W)] at *
      simp [Complex.exp_log hW0]
    rw [hWe, hr₁W, Real.exp_log (norm_pos_iff.2 hW0)] at h2
    rw [← h2, h1]
  have hWpos : 0 < ‖W‖ := norm_pos_iff.2 hW0
  have hsign := fun r ↦ n54_a_g_sign (l := Real.exp r) hc hWpos hg₀ (Real.exp_pos r)
  have hlt : ∀ r, r < r₁ → Real.exp r < ‖W‖ := fun r h ↦ by
    rw [hr₁W] at h; rwa [← Real.exp_log hWpos, Real.exp_lt_exp]
  have hgt : ∀ r, r₁ < r → ‖W‖ < Real.exp r := fun r h ↦ by
    rw [hr₁W] at h; rwa [← Real.exp_log hWpos, Real.exp_lt_exp]
  have hpos : ∀ r, r < r₁ → 0 < -r - Real.log ‖1 + cexp (r + η * I)‖ := fun r h ↦ by
    rw [hRd]
    have h1 := (hsign r).1 (hlt r h)
    have := Real.log_neg (hgpos r) h1
    nlinarith
  have hneg : ∀ r, r₁ < r → -r - Real.log ‖1 + cexp (r + η * I)‖ < 0 := fun r h ↦ by
    rw [hRd]
    have := Real.log_pos ((hsign r).2 (hgt r h))
    nlinarith
  have hcont : Continuous R := continuous_iff_continuousAt.2 fun r ↦ (hd r).continuousAt
  have hmono : StrictMonoOn R (Iic r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic r₁) hcont.continuousOn fun r hr ↦ ?_
    rw [interior_Iic] at hr
    rw [(hd r).deriv]; exact hpos r hr
  have hanti : StrictAntiOn R (Ici r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r₁) hcont.continuousOn fun r hr ↦ ?_
    rw [interior_Ici] at hr
    rw [(hd r).deriv]; exact hneg r hr
  have hR₁ : R r₁ = (n51_dV a (Complex.log W)).re := by
    simp only [hR, hr₁def, hηdef]
    rw [Complex.re_add_im]
  refine ⟨hmono, hanti, fun r hr ↦ ?_⟩
  rw [← hR₁]
  rcases lt_or_gt_of_ne hr with h | h
  · exact hmono (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
  · exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

end MockTheta.N54
