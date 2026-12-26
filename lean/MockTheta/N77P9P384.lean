module

public import MockTheta.N53V280A
import Mathlib.Tactic

/-!
# v279 Lemma P384 at the endpoint `ε = 90°`

Notation of v252 §1 (`N53Base`): `W = n46_W a`, `w₀ = r₀ + iη₀ = Log W`, `V = n53_V a`,
`D(w) = V(w) − V(w₀)`; the horizontal line `H_a = {r + iη₀}` through the growing saddle.

At `ε = 90°`, `Im(e^{−iε}D) = −Re D`, and on `H_a` (with `λ = e^{r − r₀}`, `e^w = λW`)
`d/dr(−Re D) = log|Z(λ)|`, `|Z(λ)| = λ|1 + λW|/|1 + W|`. From `|W|²|1 + W|² = 1`:
* `λ ≥ 1`: `|1 + λW| ≥ |1 + W|`, so `log|Z| ≥ log λ = r − r₀` (`n77_p9_norm_ge`);
* `λ ≤ 1`: `λ|1 + λW|² ≤ |1 + W|²` (the Cassini identity of the text with
  `x(1 − λx) ≤ 1/(4λ)`), so `log|Z| ≤ (r − r₀)/2` (`n77_p9_norm_le`).
Hence `−Re D(r + iη₀) ≥ (r − r₀)²/4` on the whole line, for every `0 < a < 1`
(`n77_p9_P384_90`, tagged form `n77_p9_lemmaP384_90`). This is a quantitative form of the
endpoint `ε = 90°` of the proof of
Lemma P384 (and of v26 Lemma V for the growing saddle), with `c₀ = 1/4`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N46 MockTheta.N53

/-- `|1 + λW| ≥ |1 + W|` for `λ ≥ 1`, when `|W|²|1 + W|² = 1`. -/
lemma n77_p9_norm_ge {W : ℂ} (hW : ‖W‖ ^ 2 * ‖1 + W‖ ^ 2 = 1) {l : ℝ} (hl : 1 ≤ l) :
    ‖1 + W‖ ^ 2 ≤ ‖1 + (l : ℂ) * W‖ ^ 2 := by
  simp only [Complex.sq_norm] at *
  simp only [normSq_apply, add_re, one_re, add_im, one_im, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero, zero_add] at *
  set u := W.re
  set v := W.im
  set x := u * u + v * v
  have hx : 0 < x := by
    have hx0 : (0 : ℝ) ≤ x := add_nonneg (mul_self_nonneg u) (mul_self_nonneg v)
    rcases eq_or_lt_of_le hx0 with h | h
    · have h' : x = 0 := h.symm
      rw [h', zero_mul] at hW; norm_num at hW
    · exact h
  have hrel : x * (1 + 2 * u + x) = 1 := by
    have h := hW; simp only [x] at h ⊢; linear_combination h
  have h2 : 0 ≤ 2 * u + 2 * x := by
    have : 0 < x * (2 * u + 2 * x) := by nlinarith [sq_nonneg (x - 1 / 2)]
    exact (pos_of_mul_pos_right this hx.le).le
  have : 0 ≤ (l - 1) * (2 * u + (l + 1) * x) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- `λ|1 + λW|² ≤ |1 + W|²` for `0 ≤ λ ≤ 1`, when `|W|²|1 + W|² = 1`. -/
lemma n77_p9_norm_le {W : ℂ} (hW : ‖W‖ ^ 2 * ‖1 + W‖ ^ 2 = 1) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ 1) : l * ‖1 + (l : ℂ) * W‖ ^ 2 ≤ ‖1 + W‖ ^ 2 := by
  simp only [Complex.sq_norm] at *
  simp only [normSq_apply, add_re, one_re, add_im, one_im, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero, zero_add] at *
  set u := W.re
  set v := W.im
  set x := u * u + v * v
  have hx : 0 < x := by
    have hx0 : (0 : ℝ) ≤ x := add_nonneg (mul_self_nonneg u) (mul_self_nonneg v)
    rcases eq_or_lt_of_le hx0 with h | h
    · have h' : x = 0 := h.symm
      rw [h', zero_mul] at hW; norm_num at hW
    · exact h
  have hrel : x * (1 + 2 * u + x) = 1 := by
    have h := hW; simp only [x] at h ⊢; linear_combination h
  have key : 0 ≤ (1 - l) * ((l * x - 1 / 2) ^ 2 + 3 / 4 + l) :=
    mul_nonneg (by linarith) (by positivity)
  -- multiply the claim by `x > 0`
  have h : x * (l * ((1 + l * u) * (1 + l * u) + l * v * (l * v))) ≤
      x * ((1 + u) * (1 + u) + v * v) := by
    have e1 : x * ((1 + u) * (1 + u) + v * v) = 1 := hW
    have e2 : x * (l * ((1 + l * u) * (1 + l * u) + l * v * (l * v))) =
        l * x + l ^ 2 * (x * 2 * u) + l ^ 3 * x ^ 2 := by simp only [x]; ring
    have e3 : x * 2 * u = 1 - x - x ^ 2 := by nlinarith
    rw [e1, e2, e3]
    nlinarith
  exact le_of_mul_le_mul_left h hx

/-- **v279 Lemma P384 at `ε = 90°`**, quantitatively: on the horizontal line through the growing
saddle, `−Re(V(r + iη₀) − V(w₀)) ≥ (r − r₀)²/4` for every `0 < a < 1` and every real `r`. -/
theorem n77_p9_P384_90 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (r : ℝ) :
    (r - n46_r0 a) ^ 2 / 4 ≤ -n53_vc_R a (n53_vc_vt r (n46_eta0 a)) := by
  have hpi := Real.pi_pos
  set r0 := n46_r0 a
  set η := n46_eta0 a
  set W := n46_W a
  have hη0 : 0 < η := n53_vv_eta0_pos h0 h1
  have hWi := n46_W_im_pos h0 h1
  have hηπ : η < π := by
    have := Complex.arg_lt_pi_iff.2 (Or.inr hWi.ne')
    exact this
  have hW0 := n46_W_ne h0 h1
  have hnW : ‖W‖ = Real.exp r0 := n53_vc_norm_W a (h0 := h0) (h1 := h1)
  have h1W : Real.log ‖1 + W‖ = -r0 := by
    have := (n46_lemmaP342_1a h0 h1).2.2.2.2.2.1
    rw [n46_W1, show -1 - n46_W a = -(1 + n46_W a) by ring, norm_neg] at this
    exact this
  have h1Wpos : 0 < ‖1 + W‖ := by
    rcases (norm_nonneg (1 + W)).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at h1W
      exfalso
      have : r0 = 0 := by linarith
      -- `‖1 + W‖ = 0` forces `W = −1`, impossible as `Im W > 0`
      have hw : 1 + W = 0 := norm_eq_zero.1 h.symm
      have := congrArg Complex.im hw
      simp at this; linarith
  have hn1W : ‖1 + W‖ = Real.exp (-r0) := by
    rw [← h1W, Real.exp_log h1Wpos]
  have hrel : ‖W‖ ^ 2 * ‖1 + W‖ ^ 2 = 1 := by
    rw [hnW, hn1W, ← mul_pow, ← Real.exp_add]; simp
  -- `e^w = λW` on the line
  have hexp : ∀ s : ℝ, cexp (n53_vc_vt s η) = ((Real.exp (s - r0) : ℝ) : ℂ) * W := by
    intro s
    rw [show W = cexp (n53_vc_vt r0 η) by rw [n53_vc_vt_w0]; exact (n53_exp_w0 h0 h1).symm,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; simp only [n53_vc_vt]; push_cast; ring
  -- the derivative of `−Re V` along the line
  set φ : ℝ → ℝ := fun s ↦ -((n53_V a (n53_vc_vt s η)).re - (n53_V a (n53_w0 a)).re) -
    (s - r0) ^ 2 / 4 with hφ
  set f : ℝ → ℝ := fun s ↦ s + Real.log ‖1 + cexp (n53_vc_vt s η)‖ - (s - r0) / 2
  have hd : ∀ s : ℝ, HasDerivAt φ (f s) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ ↦ n53_vc_vt s η) 1 s := by
      have := ((hasDerivAt_id s).ofReal_comp).add_const ((η : ℂ) * I)
      unfold n53_vc_vt; convert this using 1; simp
    have hV := (n53_vl_hasDerivAt_V a (n53_vc_slit (r := s) hη0 hηπ)).comp s hl
    have hre := n46_hasDerivAt_re hV
    have hsq : HasDerivAt (fun s : ℝ ↦ (s - r0) ^ 2 / 4) ((s - r0) / 2) s := by
      have := (((hasDerivAt_id' s).sub_const r0).pow 2).div_const 4
      exact this.congr_deriv (by push_cast; ring)
    have := (hre.sub_const (n53_V a (n53_w0 a)).re).neg.sub hsq
    refine (show HasDerivAt φ _ s from this).congr_deriv ?_
    have e := n53_vc_Vp_re a (n53_vc_vt s η)
    simp only [n53_vc_Vp] at e
    rw [mul_one, e, n53_vc_vt_re]
    simp only [f]; ring
  have hφ0 : φ r0 = 0 := by simp [φ, r0, η, n53_vc_vt_w0]
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun s ↦ (hd s).continuousAt
  -- the sign of the derivative
  have hf_pos : ∀ s, r0 ≤ s → 0 ≤ f s := by
    intro s hs
    have hl : 1 ≤ Real.exp (s - r0) := Real.one_le_exp (by linarith)
    have hA := n77_p9_norm_ge hrel hl
    have hlog : Real.log ‖1 + W‖ ≤ Real.log ‖1 + ((Real.exp (s - r0) : ℝ) : ℂ) * W‖ := by
      apply Real.log_le_log h1Wpos
      nlinarith [norm_nonneg (1 + ((Real.exp (s - r0) : ℝ) : ℂ) * W), norm_nonneg (1 + W)]
    simp only [f]; rw [hexp]; linarith
  have hf_neg : ∀ s, s ≤ r0 → f s ≤ 0 := by
    intro s hs
    have hl0 := Real.exp_pos (s - r0)
    have hl1 : Real.exp (s - r0) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hB := n77_p9_norm_le hrel hl0.le hl1
    set N := ‖1 + ((Real.exp (s - r0) : ℝ) : ℂ) * W‖
    have hN : 0 < N := norm_pos_iff.2 (fun h ↦ by
      have hi : (1 + ((Real.exp (s - r0) : ℝ) : ℂ) * W).im = Real.exp (s - r0) * W.im := by
        rw [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      rw [h, zero_im] at hi; nlinarith [mul_pos hl0 hWi])
    have hlog := Real.log_le_log (by positivity) hB
    rw [Real.log_mul hl0.ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_pow] at hlog
    simp only [f]; rw [hexp]
    push_cast at hlog
    linarith
  rcases le_total r0 r with hr | hr
  · have hm : MonotoneOn φ (Ici r0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) hφc.continuousOn
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hd s).deriv]; exact hf_pos s (le_of_lt hs))
    have := hm (show r0 ∈ Ici r0 from le_rfl) hr hr
    rw [hφ0] at this
    simp only [φ, n53_vc_R] at this ⊢
    linarith
  · have hm : AntitoneOn φ (Iic r0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic _) hφc.continuousOn
        (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Iic] at hs
          rw [(hd s).deriv]; exact hf_neg s (le_of_lt hs))
    have := hm hr (show r0 ∈ Iic r0 from le_rfl) hr
    rw [hφ0] at this
    simp only [φ, n53_vc_R] at this ⊢
    linarith

/-- **v279 Lemma P384 at `ε = 90°`**: for every `0 < a < 1` and every `w = r + iη₀(a)` on the
horizontal line `H_a` through the growing saddle,
`Im(e^{−iε}D(w)) ≥ c₀·min(|w − w₀|², |w − w₀|)` at `ε = 90°`, with `c₀ = 1/4`.

Scope: `D(w) = n53_V a w − n53_V a w₀`, `w₀ = n53_w0 a`, `H_a = {n53_vc_vt r η₀}`; only the
endpoint `ε = 90°` of `[60°, 90°]` is formalised (with the elementary bounds
`|1 + λW| ≥ |1 + W|` for `λ ≥ 1` and `λ|1 + λW|² ≤ |1 + W|²` for `λ ≤ 1` in place of the sign
analysis of `f_{90°}`), on `0 < a < 1` (the text: `0.14 ≤ a ≤ 1`). The endpoint `ε = 60°` (the
roots of `h_{60°}`, the monotonicity of `f_{60°}(λ₁(a))` and the value at `a = 0.14`) and the
window extension to `[60°, 90°]` are not formalised.
[formalises: v279 Lemma P384 (at ε = 90°)] -/
theorem n77_p9_lemmaP384_90 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (r : ℝ) :
    1 / 4 * min (‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ^ 2)
        ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ ≤
      (cexp (-((π / 2 : ℝ) * I)) *
        (n53_V a (n53_vc_vt r (n46_eta0 a)) - n53_V a (n53_w0 a))).im := by
  have hd : ‖n53_vc_vt r (n46_eta0 a) - n53_w0 a‖ = |r - n46_r0 a| := by
    rw [← n53_vc_vt_w0, n53_vc_vt, n53_vc_vt,
      show (r : ℂ) + (n46_eta0 a : ℂ) * I - ((n46_r0 a : ℂ) + (n46_eta0 a : ℂ) * I) =
        ((r - n46_r0 a : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]
  have he : cexp (-((π / 2 : ℝ) * I)) = -I := by
    rw [Complex.exp_neg, show ((π / 2 : ℝ) : ℂ) * I = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [hd, he]
  have hR := n77_p9_P384_90 h0 h1 r
  have him : (-I * (n53_V a (n53_vc_vt r (n46_eta0 a)) - n53_V a (n53_w0 a))).im =
      -n53_vc_R a (n53_vc_vt r (n46_eta0 a)) := by
    simp [n53_vc_R]
  rw [him]
  have : min (|r - n46_r0 a| ^ 2) |r - n46_r0 a| ≤ (r - n46_r0 a) ^ 2 := by
    rw [sq_abs]; exact min_le_left _ _
  linarith

end MockTheta.N77
