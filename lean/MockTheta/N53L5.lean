module

public import MockTheta.N53L4
import Mathlib.Tactic

/-!
# v258 Lemma P351 (1): the decaying state integral, uniformly for `a ∈ [a₁, a₂] ⊂ (0, 1)`

Notation of v258 §2 and v19 §1, §4 at real `x > 0`: `b = √x` (`z9_b x`), `t = −2πix`,
`I(u) = n29_FI δ x u` (the state integral along `e^{−iδ}ℝ`, any `0 < δ < π/2`),
`V = n53_Va a`, `V(w) = −w²/2 − 2πiaw + Li₂(−e^w)` (`Li₂ = V189.Li2c`), `W₁ = N46.n46_W1 a` the
root of `W² + W = e^{−2πia}` with `Im W₁ < 0`, `w₁ = Log W₁ = n53_w1 a`.

* `n53_lemmaP351_one`: there are `x_K > 0`, `C_K` such that for all `a ∈ [a₁, a₂]`, all
  `0 < x ≤ x_K` and all `δ`,
  `I(a/b) = (1/(2πb))·(2πt(1 + W₁)/(1 + 2W₁))^{1/2}·e^{V(w₁)/t}·(1 + r₁)`, `|r₁| ≤ C_K|t|`.

The constants: `Im W ≥ m > 0` on `[a₁, a₂]` (`n53_l_unif`), so `π + η₁ ≥ m/2`
(`n53_l_eta_le`), (L1) holds with `c = m/294` (`n53_l_L1`, `|W₁| ≤ 2`), `|V″(w₁)| ≤ 10`, and
the Taylor bound holds on `|s| ≤ m/8` with a bound `B` of `V` on the discs of radius `m/4`
(`n53_l_Bunif`, `n53_l_taylor`); `n53_l_core` turns these into one `K` and one `x₁`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.N29 MockTheta.N46 MockTheta.N51 MockTheta.Z9

/-- [formalises: v258 Lemma P351 (1)]

Scope: the compact set `K` is a closed interval `[a₁, a₂]` with `0 < a₁`, `a₂ < 1` (every
compact `K ⊂ (0, 1)` lies in one, so this is equivalent); real `x` only, as in the text.
`I(u) = n29_FI δ x u` along `e^{−iδ}ℝ`; the constants `x_K`, `C_K` do not depend on `δ` either.
`b = z9_b x = √x`, `t = −2πix`, `V = n53_Va a` (so `α = a`), `W₁ = n46_W1 a`, `w₁ = n53_w1 a`,
principal square root, `Li₂ = V189.Li2c`. Proof as in v258 (reading v19 §4 for uniformity): the
fixed-`a` proof of v19 Theorem 7 (`N51.n51_dec_gen`) redone with constants given by hypotheses
(`n53_l_core`), and those constants bounded on `[a₁, a₂]` (`n53_l_unif`, `n53_l_eta_le`,
`n53_l_L1`, `n53_l_taylor`, `n53_l_Bunif`). -/
theorem n53_lemmaP351_one {a₁ a₂ : ℝ} (h0 : 0 < a₁) (h1 : a₂ < 1) :
    ∃ xK : ℝ, 0 < xK ∧ ∃ CK : ℝ, ∀ a ∈ Icc a₁ a₂, ∀ x : ℝ, 0 < x → x ≤ xK →
      ∀ δ : ℝ, 0 < δ → δ < π / 2 → ∃ r₁ : ℂ, ‖r₁‖ ≤ CK * ‖(-2 * π * I * x : ℂ)‖ ∧
        n29_FI δ x (a / z9_b x) = 1 / (2 * π * z9_b x) *
          (2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^ (1 / 2 : ℂ) *
          cexp (n53_Va a (n53_w1 a) / (-2 * π * I * x)) * (1 + r₁) := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, hmK⟩ := n53_l_unif h0 h1
  -- the radius of the discs
  set R : ℝ := m / 4 with hRdef
  have hR : 0 < R := by positivity
  have hRK : ∀ a ∈ Icc a₁ a₂, R ≤ (π + arg (n46_W1 a)) / 2 := by
    intro a ha
    have ha0 : 0 < a := by linarith [ha.1]
    have ha1 : a < 1 := by linarith [ha.2]
    have he := n53_l_eta_le ha0 ha1
    have hm' := hmK a ha
    have := neg_abs_le (n46_W1 a).arg
    simp only [R]; linarith
  obtain ⟨B, hB⟩ := n53_l_Bunif h0 h1 hRK
  set c : ℝ := (1 / 3 * m / 49) / 2 with hcdef
  set C₄ : ℝ := 2 * |B| / R ^ 4 with hC₄
  set Φ3 : ℝ := (2 * |B| / R ^ 4 * (R / 2) ^ 4 + 2 * |B| + 10 / 2 * (R / 2) ^ 2) / (R / 2) ^ 3
  obtain ⟨K, x₁, hx₁, hcore⟩ := n53_l_core (c := c) (r := R / 2) (C₄ := C₄) (Φ3 := Φ3)
    (A := 10) (ε := m / 2) (by positivity) (by positivity) (by positivity) (by positivity)
    (by norm_num) (by positivity)
  refine ⟨x₁, hx₁, |K| / (2 * π), fun a ha x hx hxx δ hδ hδ2 ↦ ?_⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have ha1 : a < 1 := by linarith [ha.2]
  set W := n46_W1 a with hWdef
  have hW : W ^ 2 + W = cexp (-(2 * π * I * a)) := by
    rw [hWdef, n53_l_W1_sq]; congr 1; ring
  have hWi : W.im < 0 := n53_l_W1_im_neg ha0 ha1
  have hm' := hmK a ha
  have hWn : ‖W‖ ≤ 2 := n53_l_norm_W1_le a
  have hεW : m / 2 ≤ π + arg W := by
    have he := n53_l_eta_le ha0 ha1
    have := neg_abs_le (n46_W1 a).arg
    linarith
  have hA2 : ‖-(1 + 2 * W) / (1 + W)‖ ≤ 10 := by
    have h1W : 1 / 2 ≤ ‖1 + W‖ := by rw [hWdef, n53_l_norm_one_add_W1]; exact n53_l_norm_W_ge a
    have h2W : ‖1 + 2 * W‖ ≤ 5 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, Complex.norm_ofNat]; linarith
    rw [norm_div, norm_neg, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨A3, hA3, hTay⟩ := n53_l_taylor ha0 ha1 hW hWi hR (hRK a ha) (hB a ha)
  have hA3' : ‖A3‖ ≤ Φ3 := by
    refine hA3.trans ?_
    simp only [Φ3]
    gcongr
  have hL1 : ∀ s : ℝ, c * min (s ^ 2) |s| ≤
      (n51_dV a (Complex.log W + s)).im - (n51_dV a (Complex.log W)).im := by
    intro s
    refine le_trans ?_ (n53_l_L1 ha0 ha1 hW hWi s)
    have hmin : 0 ≤ min (s ^ 2) |s| := le_min (sq_nonneg s) (abs_nonneg s)
    refine mul_le_mul_of_nonneg_right ?_ hmin
    have hWim : m ≤ -W.im := by rw [hWdef, n53_l_W1_im]; linarith
    have hden : (1 + 3 * ‖W‖) ^ 2 ≤ 49 := by nlinarith [norm_nonneg W]
    have hden0 : 0 < (1 + 3 * ‖W‖) ^ 2 := by positivity
    have hq : 1 / 3 * m / 49 ≤ 1 / 3 * (-W.im) / (1 + 3 * ‖W‖) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) hden0]; nlinarith
    simp only [c]; linarith
  have hmain := hcore a W A3 ha0 ha1 hW hWi hεW hA2 hA3' hL1 hTay δ hδ hδ2 x hx hxx
  -- the relative error
  set M := n51_dM a W x with hMdef
  have hM : M = 1 / (2 * π * z9_b x) *
      (2 * π * (-2 * π * I * x) * (1 + n46_W1 a) / (1 + 2 * n46_W1 a)) ^ (1 / 2 : ℂ) *
      cexp (n53_Va a (n53_w1 a) / (-2 * π * I * x)) := rfl
  have hb0 : z9_b (x : ℂ) ≠ 0 := by
    rw [n29_b_real hx]; exact ofReal_ne_zero.2 (Real.sqrt_pos.2 hx).ne'
  have h1W : 1 + W ≠ 0 := n51_dw_one_ne hWi
  have h2W : 1 + 2 * W ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hM0 : M ≠ 0 := by
    rw [hM]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.exp_ne_zero _)
    · have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
      simp [hb0, this]
    · refine (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 ?_
      have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
      have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      rw [← hWdef]
      simp [this, hxc, I_ne_zero, h1W, h2W]
  refine ⟨(n29_FI δ x (a / z9_b x) - M) / M, ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hM0), n51_dec_norm_t hx]
    refine hmain.trans ?_
    have : K * x ≤ |K| / (2 * π) * (2 * π * x) := by
      rw [show |K| / (2 * π) * (2 * π * x) = |K| * x by field_simp]
      exact mul_le_mul_of_nonneg_right (le_abs_self K) hx.le
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  · rw [← hM]; field_simp; ring

end MockTheta.N53
