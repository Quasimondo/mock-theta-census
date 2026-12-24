module

public import MockTheta.N73BT53
import Mathlib.Tactic

/-!
# v67 Lemma P28: `s^h` at the cusp `1`

For `u = 1 − 1/w`, `Im w ≥ 1` (above the axis, `R = e^{πiu}`): the exact form of `s^h` through
Weber's functions at `w`, the lower bound `|s^h| ≥ ½e^{−π/6}|w|^{1/2}e^{5π·Im w/12}`, and
`Z = −𝔣₂(w)^{−24}`. The lower bound comes from Theorem 55 (c) of v68
(`|y_{−1/6,−1}(1 − 1/w)| = |w|^{1/2}e^{5π·Im w/12}|G(s)|`, `s = e^{πiw}`) and an explicit bound
`|G(s)| ≥ ½` for `|s| ≤ e^{−π}`.
-/

@[expose] public section

open Complex Finset Filter Topology Metric QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N65

/-! ### An explicit bound for `G` -/

lemma n73b_pow_sub_one_le (x : ℂ) (n : ℕ) : ‖x ^ n - 1‖ ≤ (1 + ‖x - 1‖) ^ n - 1 := by
  have hx : ‖x‖ ≤ 1 + ‖x - 1‖ := by
    have := norm_le_norm_add_norm_sub' x 1
    rw [norm_one] at this; linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn : ‖x ^ n‖ ≤ (1 + ‖x - 1‖) ^ n := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx n
    have e : x ^ (n + 1) - 1 = x ^ n * (x - 1) + (x ^ n - 1) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul_of_nonneg_right hxn (norm_nonneg (x - 1))
    calc ‖x ^ n‖ * ‖x - 1‖ + ‖x ^ n - 1‖ ≤ (1 + ‖x - 1‖) ^ n * ‖x - 1‖ +
        ((1 + ‖x - 1‖) ^ n - 1) := add_le_add this ih
      _ = _ := by ring

/-- `G(s) = (s²; s²)∞·[(−s; s²)⁸∞ + (s; s²)⁸∞]/(2(−s²; s²)²∞)` for `λ = −1/6`, `δ = 1`. -/
lemma n73b_G_eq {s : ℂ} (hs : s ∈ ball (0 : ℂ) 1) :
    n65a_G (-1 / 6) 1 s = qPochhammerInf (s ^ 2) (s ^ 2) *
      (qPochhammerInf (-s) (s ^ 2) ^ 8 + qPochhammerInf s (s ^ 2) ^ 8) /
        (2 * n65a_P2 (s ^ 2) ^ 2) := by
  have hs2 := n65a_sq_mem hs
  have hP := n65a_P2_ne_zero hs2
  have h4 : cexp (((-24 * (-1 / 6) : ℝ) : ℂ) * n65a_L2 (s ^ 2)) = n65a_P2 (s ^ 2) ^ 4 := by
    rw [show (((-24 * (-1 / 6) : ℝ) : ℂ)) = ((4 : ℕ) : ℂ) by push_cast; ring,
      Complex.exp_nat_mul, n65a_exp_L2 hs2]
  rw [n65a_G, h4, n65a_H, pow_one]
  field_simp

lemma n73b_exp_pi_ge : 22 ≤ Real.exp π := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.pi_gt_d2
  have h3 : Real.exp π = Real.exp 1 ^ 3 * Real.exp (π - 3) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h4 := Real.add_one_le_exp (π - 3)
  rw [h3]
  have h5 : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
  nlinarith

lemma n73b_exp_small : Real.exp 0.365 ≤ 1.467 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 0.09125) (by norm_num) (by norm_num)
  have e : Real.exp 0.365 = Real.exp 0.09125 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  have h0 := Real.exp_pos 0.09125
  calc Real.exp 0.09125 ^ 4 ≤ (1 / (1 - 0.09125)) ^ 4 := by gcongr
    _ ≤ 1.467 := by norm_num

/-- `|G(s)| ≥ ½` for `|s| ≤ 1/22` (`λ = −1/6`, `δ = 1`). -/
lemma n73b_G_ge {s : ℂ} (hs : ‖s‖ ≤ 1 / 22) : 1 / 2 ≤ ‖n65a_G (-1 / 6) 1 s‖ := by
  have hs1 : s ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  set a := ‖s‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg s
  have ha2 : ‖s ^ 2‖ = a ^ 2 := by rw [norm_pow]
  have ha2' : a ^ 2 ≤ 1 / 484 := by nlinarith
  have hq : ‖s ^ 2‖ < 1 := by rw [ha2]; nlinarith
  set t := a / (1 - a ^ 2) with ht
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have ht8 : 8 * t ≤ 0.365 := by
    rw [ht, ← mul_div_assoc, div_le_iff₀ h1a]; nlinarith
  have hX : ‖qPochhammerInf (-s) (s ^ 2) - 1‖ ≤ Real.exp t - 1 := by
    have := norm_qPochhammerInf_sub_one_le (-s) hq
    rwa [norm_neg, ha2] at this
  have hY : ‖qPochhammerInf s (s ^ 2) - 1‖ ≤ Real.exp t - 1 := by
    have := norm_qPochhammerInf_sub_one_le s hq
    rwa [ha2] at this
  have h8 : ∀ x : ℂ, ‖x - 1‖ ≤ Real.exp t - 1 → ‖x ^ 8 - 1‖ ≤ 0.467 := by
    intro x hx
    refine (n73b_pow_sub_one_le x 8).trans ?_
    have : (1 + ‖x - 1‖) ^ 8 ≤ Real.exp t ^ 8 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 8
    have e : Real.exp t ^ 8 = Real.exp (8 * t) := by rw [← Real.exp_nat_mul]; norm_num
    have := Real.exp_le_exp.2 ht8
    linarith [n73b_exp_small]
  have hAB : 1.066 ≤ ‖qPochhammerInf (-s) (s ^ 2) ^ 8 + qPochhammerInf s (s ^ 2) ^ 8‖ := by
    have e : qPochhammerInf (-s) (s ^ 2) ^ 8 + qPochhammerInf s (s ^ 2) ^ 8 =
        2 + ((qPochhammerInf (-s) (s ^ 2) ^ 8 - 1) + (qPochhammerInf s (s ^ 2) ^ 8 - 1)) := by
      ring
    rw [e]
    have := norm_sub_norm_le (2 : ℂ)
      (-((qPochhammerInf (-s) (s ^ 2) ^ 8 - 1) + (qPochhammerInf s (s ^ 2) ^ 8 - 1)))
    rw [sub_neg_eq_add, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at this
    have h3 := norm_add_le (qPochhammerInf (-s) (s ^ 2) ^ 8 - 1)
      (qPochhammerInf s (s ^ 2) ^ 8 - 1)
    linarith [h8 _ hX, h8 _ hY]
  set α := a ^ 2
  have hJ : Real.exp (-(α / ((1 - α) * (1 - α)))) ≤ ‖qPochhammerInf (s ^ 2) (s ^ 2)‖ :=
    norm_qPochhammerInf_ge_exp_of_le ha2.le (by linarith) ha2.le (by linarith)
  have hP : ‖n65a_P2 (s ^ 2)‖ ≤ Real.exp (α / (1 - α)) := by
    rw [n65a_P2]
    exact norm_qPochhammerInf_le_exp_of_le (by rw [norm_neg, ha2]) ha2.le (by linarith)
  have hP0 : 0 < ‖n65a_P2 (s ^ 2)‖ := norm_pos_iff.2 (n65a_P2_ne_zero (n65a_sq_mem hs1))
  have hδ : α / ((1 - α) * (1 - α)) + 2 * (α / (1 - α)) ≤ 0.007 := by
    have h1 : 0.99 ≤ 1 - α := by linarith
    have hα0 : 0 ≤ α := by positivity
    have e1 : α / ((1 - α) * (1 - α)) ≤ α / 0.98 := by
      apply div_le_div_of_nonneg_left hα0 (by norm_num); nlinarith
    have e2 : α / (1 - α) ≤ α / 0.99 := div_le_div_of_nonneg_left hα0 (by norm_num) h1
    have : α / 0.98 + 2 * (α / 0.99) ≤ 0.007 :=
      calc α / 0.98 + 2 * (α / 0.99) = α * (1 / 0.98 + 2 / 0.99) := by ring
        _ ≤ 1 / 484 * (1 / 0.98 + 2 / 0.99) := by gcongr
        _ ≤ 0.007 := by norm_num
    linarith
  rw [n73b_G_eq hs1, norm_div, norm_mul, norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hP2 : ‖n65a_P2 (s ^ 2)‖ ^ 2 ≤ Real.exp (2 * (α / (1 - α))) := by
    rw [show 2 * (α / (1 - α)) = (α / (1 - α)) + (α / (1 - α)) by ring, Real.exp_add, sq]
    exact mul_le_mul hP hP hP0.le (Real.exp_pos _).le
  have hE : 1 - 0.007 ≤ Real.exp (-(α / ((1 - α) * (1 - α)))) / Real.exp (2 * (α / (1 - α))) := by
    rw [← Real.exp_sub]
    have := Real.add_one_le_exp (-(α / ((1 - α) * (1 - α))) - 2 * (α / (1 - α)))
    linarith
  rw [le_div_iff₀ (by positivity)]
  have hEpos := Real.exp_pos (2 * (α / (1 - α)))
  have hE' : (1 - 0.007) * Real.exp (2 * (α / (1 - α))) ≤
      Real.exp (-(α / ((1 - α) * (1 - α)))) := by
    rwa [le_div_iff₀ hEpos] at hE
  have hJ0 := norm_nonneg (qPochhammerInf (s ^ 2) (s ^ 2))
  nlinarith [mul_le_mul hJ hAB (by norm_num) hJ0]

/-! ### Lemma P28 -/

lemma n73b_im_cusp_le {w : ℂ} (hw : 1 ≤ w.im) : (1 - 1 / w).im ≤ 1 := by
  have hw0 : 0 < w.im := by linarith
  have hn : w.im ^ 2 ≤ Complex.normSq w := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
  have hnpos : 0 < Complex.normSq w := lt_of_lt_of_le (by positivity) hn
  have e : (1 - 1 / w).im = w.im / Complex.normSq w := by
    simp; ring
  rw [e, div_le_one hnpos]
  nlinarith

/-- **Lemma P28** (v67). For `u = 1 − 1/w` with `Im w ≥ 1`:
`s^h(R) = R^{1/6}·e^{−πi/6}·(−iw)^{1/2}·θ₂(w)·[𝔣(w)⁸ + 𝔣₁(w)⁸]/𝔣₂(w)⁴`,
`|s^h(R)| ≥ ½·e^{−π/6}·|w|^{1/2}·e^{5π·Im w/12}`, and
`Z = −𝔣₂(w)^{−24} = −2^{−12}e^{−2πiw}·(−q_w; q_w)^{−24}_∞`, `q_w = e^{2πiw}`.

Scope: above the axis, `R = e^{πiu}`, `R^{1/6} = e^{πiu/6}`, `(−iw)^{1/2}` the principal value;
`s^h` as a function of `u` is `n65a_sh` (`= n18_sh (e^{πiu})`, `n73b_sh_eq`); `θ₂(w)` is written
`η(w)·𝔣₂(w)²` (the classical product `2q_w^{1/8}(q_w; q_w)∞(−q_w; q_w)²∞`); `Z = 𝔣^{−24}`
(`weberZ`); the factor `1 + O(e^{2πiw})` of the text is the explicit `(−q_w; q_w)^{−24}_∞`. The
proof of the bound uses Theorem 55 (c) of v68 and `|G(s)| ≥ ½` for `|s| ≤ e^{−π}`
(`n73b_G_ge`), not the text's comparison of the three products separately.
[formalises: v67 Lemma P28] -/
theorem n73b_lemmaP28 {w : ℂ} (hw : 1 ≤ w.im) :
    n65a_sh (1 - 1 / w) = cexp (π * I * (1 - 1 / w) / 6) * cexp (-(π * I / 6)) *
      (-I * w) ^ (1 / 2 : ℂ) * (ModularForm.eta w * weberF2 w ^ 2) *
        (weberF w ^ 8 + weberF1 w ^ 8) / weberF2 w ^ 4 ∧
    1 / 2 * Real.exp (-(π / 6)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) ≤
      ‖n65a_sh (1 - 1 / w)‖ ∧
    weberZ (1 - 1 / w) = -(weberF2 w ^ 24)⁻¹ ∧
    weberZ (1 - 1 / w) = -(2 ^ 12 * qOf w * qPochhammerInf (-qOf w) (qOf w) ^ 24)⁻¹ := by
  have hw0 : 0 < w.im := by linarith
  have hu := n65a_im_cusp_pos hw0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [n65a_sh_eq_weber, jacobiTheta_eq_eta_mul_weberF_sq hu, eta_cusp_one hw0,
      weberF_cusp_one hw0, weberF1_cusp_one hw0, weberF2_cusp_one hw0]
    have hc8 : cexp (π * I / 12) ^ 8 = -cexp (-(π * I / 24)) ^ 8 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← neg_one_mul, ← Complex.exp_pi_mul_I,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    have hd : cexp (π * I / 12) * cexp (-(π * I / 24)) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h6 : cexp (-(π * I / 6)) = cexp (-(π * I / 24)) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hF2 := weberF2_ne_zero hw0
    have hc0 := Complex.exp_ne_zero (-(π * I / 24))
    simp only [mul_pow]
    rw [hc8, h6]
    field_simp
    linear_combination (norm := ring_nf) ((-I * w) ^ (1 / 2 : ℂ) * ModularForm.eta w *
      (weberF w ^ 8 + weberF1 w ^ 8)) * hd
  · have hy := n65a_norm_y_cusp (-1 / 6) 1 hw0
    rw [n73b_y_eq hu] at hy
    rw [← n73b_sh_eq hu]
    have hs : ‖cexp (π * I * w)‖ ≤ 1 / 22 := by
      rw [Complex.norm_exp]
      have : (π * I * w).re = -(π * w.im) := by simp
      rw [this]
      have h1 : Real.exp (-(π * w.im)) ≤ Real.exp (-π) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have := n73b_exp_pi_ge
      calc Real.exp (-(π * w.im)) ≤ Real.exp (-π) := h1
        _ = (Real.exp π)⁻¹ := Real.exp_neg π
        _ ≤ 1 / 22 := by rw [one_div]; exact inv_anti₀ (by norm_num) this
    have hG := n73b_G_ge hs
    have hn6 : ‖cexp (π * I * ((-1 / 6 : ℝ) : ℂ) * (1 - 1 / w))‖ =
        Real.exp (π * (1 - 1 / w).im / 6) := by
      rw [Complex.norm_exp]; congr 1; simp; ring
    rw [norm_mul, hn6] at hy
    have hR : Real.exp (-(π / 6)) ≤ Real.exp (-(π * (1 - 1 / w).im / 6)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, n73b_im_cusp_le hw])
    have e1 : Real.exp (-(π * (1 - 1 / w).im / 6)) * Real.exp (π * (1 - 1 / w).im / 6) = 1 := by
      rw [← Real.exp_add]; simp
    have hc : 2 * (1 / 8 : ℝ) ^ 1 * (2 : ℝ) ^ (-12 * (-1 / 6 : ℝ)) = 1 := by
      rw [show (-12 * (-1 / 6 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have he : Real.exp (π * (((1 : ℕ) : ℝ) - 1 / 4 + 2 * (-1 / 6)) * w.im) =
        Real.exp (5 * π * w.im / 12) := by congr 1; push_cast; ring
    rw [hc, he, one_mul] at hy
    have hsh : ‖n18_sh (cexp (π * I * (1 - 1 / w)))‖ =
        Real.exp (-(π * (1 - 1 / w).im / 6)) * (‖w‖ ^ (1 / 2 : ℝ) *
          Real.exp (5 * π * w.im / 12) * ‖n65a_G (-1 / 6) 1 (cexp (π * I * w))‖) := by
      rw [← hy, ← mul_assoc, e1, one_mul]
    rw [hsh]
    have hw2 : 0 ≤ ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) := by positivity
    calc 1 / 2 * Real.exp (-(π / 6)) * ‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) =
        Real.exp (-(π / 6)) * (‖w‖ ^ (1 / 2 : ℝ) * Real.exp (5 * π * w.im / 12) * (1 / 2)) := by
          ring
      _ ≤ _ := by gcongr
  · rw [weberZ, weberF_cusp_one_pow hw0, inv_neg]
  · rw [n65a_weberZ_cusp hw0, n65a_P2, one_div]
    ring_nf

end MockTheta.N73
