module

public import MockTheta.N77S11A
public import MockTheta.N77P9P382
public import MockTheta.N74FPhi
public import MockTheta.N74DC12
import Mathlib.Tactic

/-!
# v281 Lemma P389 (1b): `Φ_b` on `Γ₋` and `Γ₊` for `0 < arg x ≤ ε_max < 90°`

With `P(w) = Φ_b(w/(2πb))` (`n74_f_P`), `t = −2πix`, on the sector `0 < arg x ≤ ε_max`,
`|x| ≤ min(¼, ½cos ε_max)`:

* `n77_s11_P_right`: for `Re w ≥ 0`, `Im w ≥ 0` with `Re w ≥ π/3` whenever `Im w ≥ π`,
  `|P(w)| ≤ e^{(30κ+3)π}e^{π + Im w}|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|` — the inversion
  relation, `N` shifts `P(z − 2πi) = P(z)(1 − aD(z))` with `|aD| ≤ e^{−2π/3} ≤ ½`, and
  v279 Lemma P382 (3)(i) in the strip;
* `n77_s11_P389_1b` (tagged): on `Γ₋`, `P(w) = exp(−Li₂(−e^w)/t)(1 + O(|t|))` (from v279
  Lemma P382 (3)(ii)), and on `Γ₊ = {w₊ + se^{iπ/4}}`, `|P(w)| ≤ Ce^{Cs}|exp((w²/2 + π²/6 +
  Li₂(−e^{−w}))/t)|`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- The sector `0 < arg x ≤ ε_max < 90°`, `|x| ≤ min(¼, ½cos ε_max)`. -/
lemma n77_s11_sec {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) :
    0 < x.im ∧ 0 < x.re ∧ 2 * ‖x‖ ^ 2 ≤ x.re ∧ |arg x| ≤ εm := by
  have hpi := Real.pi_pos
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  have hca : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hre : ‖x‖ * Real.cos εm ≤ x.re := by
    rw [← Complex.norm_mul_cos_arg x]; exact mul_le_mul_of_nonneg_left hca hxn.le
  have h2 : ‖x‖ ≤ Real.cos εm / 2 := hx.trans (min_le_right _ _)
  have hs : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have him : 0 < x.im := by rw [← Complex.norm_mul_sin_arg x]; positivity
  refine ⟨him, by nlinarith, by nlinarith, by rw [abs_of_pos h0]; exact h1⟩

lemma n77_s11_half_lt_inv_re (hx0 : x ≠ 0) (h : 2 * ‖x‖ ^ 2 ≤ x.re) : (1 / 2 : ℝ) < (x⁻¹).re := by
  have hn := norm_pos_iff.2 hx0
  rw [inv_re, Complex.normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  nlinarith

/-- `Φ_b = e^{Λ}` where `D ≠ 0`, `|Im w| ≤ π`, `½ < Re(1/x)`. -/
lemma n77_s11_P_eq_exp (hxi : 0 < x.im) (hxr : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re)
    {w : ℂ} (hw : |w.im| ≤ π) (hD : fadD x w ≠ 0) :
    n74_f_P x w = cexp (fadInt x w (1 / 2)) := by
  have h := fad_product_upper (w := w) hxi hxr (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (by nlinarith [Real.pi_pos])
  rw [n74_f_P_eq hxi, ← h, mul_div_cancel_right₀ _ hD]

lemma n77_s11_exp_two_pi_three : Real.exp (-(2 * π / 3)) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
  have := Real.add_one_le_exp (2 * π / 3)
  have := Real.pi_gt_three
  linarith

/-- `|aD(v)| ≤ ½` for `Re v ≤ −π/3`, `Im v ≤ π`, `2|x|² ≤ Re x`. -/
lemma n77_s11_norm_aD_le (hxi : 0 < x.im) (hx0 : x ≠ 0) (h : 2 * ‖x‖ ^ 2 ≤ x.re) {v : ℂ}
    (hre : v.re ≤ -(π / 3)) (him : v.im ≤ π) : ‖n74_f_aD x v‖ ≤ 1 / 2 := by
  have hn := norm_pos_iff.2 hx0
  rw [n74_f_norm_aD, n74_f_div_re]
  refine le_trans (Real.exp_le_exp.2 ?_) n77_s11_exp_two_pi_three
  rw [div_le_iff₀ (by positivity)]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, mul_one, add_zero]
  have : (v.im - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hxi.le
  have hpi := Real.pi_pos
  nlinarith

/-- `D(v) ≠ 0` on `Re v ≤ 0`, `Im v ≤ π` (for `Re x, Im x > 0`). -/
lemma n77_s11_fadD_ne (hxi : 0 < x.im) (hxr : 0 < x.re) {v : ℂ} (hre : v.re ≤ 0)
    (him : v.im ≤ π) : fadD x v ≠ 0 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hxi; exact lt_irrefl _ hxi
  have hn := norm_pos_iff.2 hx0
  have hQ := z9_norm_Qt_lt_one hxi
  rw [n74_f_fadD_eq]
  refine qPochhammerInf_ne_zero _ hQ fun i h ↦ ?_
  have hA : ‖n74_f_aD x v‖ ≤ 1 := by
    rw [n74_f_norm_aD, n74_f_div_re, Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero]
    have : (v.im - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hxi.le
    nlinarith
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [pow_zero, mul_one] at h
    -- `|aD| = 1` forces `v = iπ`, where `aD = −1`
    have h1 := congrArg norm h
    rw [norm_one, n74_f_norm_aD, n74_f_div_re] at h1
    have h2 : (v - π * I).re * x.re + (v - π * I).im * x.im = 0 := by
      have := Real.exp_eq_one_iff _ |>.1 h1
      rwa [div_eq_zero_iff, or_iff_left (by positivity)] at this
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero] at h2
    have hv1 : v.re = 0 := by
      have : (v.im - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hxi.le
      have : v.re * x.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hre hxr.le
      nlinarith
    have hv2 : v.im = π := by
      rw [hv1, zero_mul, zero_add] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    have hv : v = π * I := Complex.ext (by simp [hv1]) (by simp [hv2])
    rw [n74_f_aD, hv, neg_mul, ← Complex.exp_add, show -(π * I / x) + π * I / x = 0 by ring,
      Complex.exp_zero] at h
    norm_num at h
  · have h1 := congrArg norm h
    rw [norm_mul, norm_pow, norm_one] at h1
    have : ‖z9_Qt x‖ ^ i < 1 := pow_lt_one₀ (norm_nonneg _) hQ hi.ne'
    have := mul_le_mul hA this.le (by positivity) zero_le_one
    nlinarith [norm_nonneg (n74_f_aD x v), pow_nonneg (norm_nonneg (z9_Qt x)) i]

/-- **The bound to the right of the poles** on `0 < arg x ≤ ε_max`:
`|P(w)| ≤ e^{(30κ+3)π}e^{π + Im w}|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|` for `Re w ≥ 0`,
`Im w ≥ −π`, `Re w ≥ π/3` if `Im w ≥ π`. -/
theorem n77_s11_P_right {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x)
    (h1 : arg x ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {w : ℂ} (hre : 0 ≤ w.re)
    (him : -π ≤ w.im) (hfar : π ≤ w.im → π / 3 ≤ w.re) :
    ‖n74_f_P x w‖ ≤ Real.exp ((30 * n77_p9_kap εm + 3) * π) * Real.exp (π + w.im) *
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ := by
  obtain ⟨hxi, hxr, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
  have hcx := n77_s11_half_lt_inv_re hx0 hx2
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  set K := Real.exp ((30 * n77_p9_kap εm + 3) * π) with hK
  by_cases hD : fadD x w = 0
  · rw [n74_f_P_eq hxi, hD, div_zero, norm_zero]; positivity
  set y := w / (2 * π * z9_b x) with hy
  have hDm : fadD x (-w) ≠ 0 := n77_s11_fadD_ne hxi hxr (by simp; linarith)
    (by simp; linarith)
  have hinv := z9_inversion hxi y
  have hy' : -y = (-w) / (2 * π * z9_b x) := by rw [hy]; ring
  have hDy : z9_D x y ≠ 0 := by rw [← n74_f_D, n74_f_D_eq hxi]; exact hD
  have hDy' : z9_D x (-y) ≠ 0 := by rw [hy', ← n74_f_D, n74_f_D_eq hxi]; exact hDm
  have hprod : n74_f_P x w * n74_f_P x (-w) = z9_K0 x * cexp (π * I * y ^ 2) := by
    rw [n74_f_P, n74_f_P, ← hy, ← hy', z9_Phi, z9_Phi, div_mul_div_comm,
      div_eq_iff (mul_ne_zero hDy hDy'), hinv]
  -- the shift to the strip
  set N : ℕ := ⌊(w.im + π) / (2 * π)⌋₊ with hN
  have hN1 : (N : ℝ) ≤ (w.im + π) / (2 * π) :=
    Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hN2 : (w.im + π) / (2 * π) < N + 1 := Nat.lt_floor_add_one _
  set w₀ := -w + 2 * π * I * N with hw₀
  have hw₀re : w₀.re = -w.re := by simp [hw₀]
  have hw₀im : w₀.im = 2 * π * N - w.im := by simp [hw₀]; ring
  have hw₀1 : w₀.im ≤ π := by
    rw [hw₀im]; rw [le_div_iff₀ (by positivity)] at hN1; linarith
  have hw₀2 : -π < w₀.im := by
    rw [hw₀im]; rw [div_lt_iff₀ (by positivity)] at hN2; linarith
  -- if `N ≥ 1` then `Re w ≥ π/3`
  have hNre : 1 ≤ N → π / 3 ≤ w.re := fun hN0 ↦ hfar (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    rw [le_div_iff₀ (by positivity)] at hN1; nlinarith)
  have hDj : ∀ j : ℕ, fadD x (w₀ - 2 * π * I * j) ≠ 0 := fun j ↦ n77_s11_fadD_ne hxi hxr
    (by simp [hw₀re]; linarith) (by
      simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
        im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
        zero_add]
      have := Nat.cast_nonneg (α := ℝ) j; nlinarith)
  have hiter := n74_f_P_iter hxi hDj N
  have hmw : w₀ - 2 * π * I * N = -w := by rw [hw₀]; ring
  rw [hmw] at hiter
  have hprodN : (1 / 2 : ℝ) ^ N ≤
      ‖∏ j ∈ Finset.range N, (1 - n74_f_aD x (w₀ - 2 * π * I * j))‖ := by
    have e : ∏ _j ∈ Finset.range N, (1 / 2 : ℝ) = (1 / 2) ^ N := by simp
    rw [norm_prod, ← e]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦ ?_
    have hN0 : 1 ≤ N := by
      have := Finset.mem_range.1 hj; omega
    have hb := n77_s11_norm_aD_le hxi hx0 hx2 (v := w₀ - 2 * π * I * j)
      (by simp [hw₀re]; linarith [hNre hN0]) (by
        simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
          im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
          zero_add]
        have := Nat.cast_nonneg (α := ℝ) j; nlinarith)
    have := norm_sub_norm_le (1 : ℂ) (n74_f_aD x (w₀ - 2 * π * I * j))
    rw [norm_one] at this; linarith
  -- the strip bound at `w₀`
  have hP0 := n77_s11_P_eq_exp hxi hxr hcx (w := w₀) (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
    (by simpa using hDj 0)
  have hB := n77_p9_lemmaP382_3i hεm hx0 harg hx (w := w₀) (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
  have hexp0 : cexp w₀ = cexp (-w) := by
    rw [hw₀, Complex.exp_add, show (2 : ℂ) * π * I * N = N * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp0] at hB
  set L := Li2c (-cexp (-w))
  have hlow : ‖cexp (-L / t)‖ * K⁻¹ ≤ ‖n74_f_P x w₀‖ := by
    rw [hP0]
    have hK0 : 0 < K := Real.exp_pos _
    have e1 : ‖cexp (-L / t)‖ = ‖cexp (L / t)‖⁻¹ := by
      rw [← norm_inv, ← Complex.exp_neg, neg_div]
    have e2 : ‖cexp (fadInt x w₀ (1 / 2))‖ = ‖cexp (-fadInt x w₀ (1 / 2))‖⁻¹ := by
      rw [← norm_inv, ← Complex.exp_neg, neg_neg]
    rw [e1, e2]
    have hp1 : 0 < ‖cexp (-fadInt x w₀ (1 / 2))‖ := norm_pos_iff.2 (exp_ne_zero _)
    have hp2 : 0 < ‖cexp (L / t)‖ := norm_pos_iff.2 (exp_ne_zero _)
    rw [← mul_inv, inv_le_inv₀ (by positivity) hp1]
    rw [mul_comm]; exact hB
  -- assemble
  have hK0 := norm_nonneg (z9_K0 x)
  have hKx := n74_f_norm_K0_le hxi
  have hgauss : π * I * y ^ 2 = w ^ 2 / (2 * t) := by
    rw [hy, ht, div_pow, mul_pow, mul_pow, z9_b_sq hxi]
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hmain : ‖n74_f_P x w‖ * ‖n74_f_P x (-w)‖ ≤
      ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ := by
    rw [← norm_mul, hprod, norm_mul, hgauss]
    exact mul_le_mul_of_nonneg_right hKx (norm_nonneg _)
  have hlowPm : ‖cexp (-L / t)‖ * K⁻¹ * (1 / 2 : ℝ) ^ N ≤ ‖n74_f_P x (-w)‖ := by
    rw [hiter, norm_mul]
    exact mul_le_mul hlow hprodN (by positivity) (norm_nonneg _)
  have hcomb : ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ =
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖ * ‖cexp (-L / t)‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; field_simp; ring
  have h2N : (2 : ℝ) ^ N ≤ Real.exp (π + w.im) := by
    calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N :=
          pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) N
      _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (π + w.im) := Real.exp_le_exp.2 (by
          rw [le_div_iff₀ (by positivity)] at hN1
          have := Real.pi_gt_three
          nlinarith)
  set E := ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖
  set M := ‖cexp (-L / t)‖
  have hM : 0 < M := norm_pos_iff.2 (exp_ne_zero _)
  have key : ‖n74_f_P x w‖ * (M * K⁻¹ * (1 / 2 : ℝ) ^ N) ≤ E * M :=
    (mul_le_mul_of_nonneg_left hlowPm (norm_nonneg _)).trans (hmain.trans (le_of_eq hcomb))
  have hpos : 0 < M * K⁻¹ * (1 / 2 : ℝ) ^ N := by positivity
  have h3 : ‖n74_f_P x w‖ ≤ E * M / (M * K⁻¹ * (1 / 2 : ℝ) ^ N) := by
    rw [le_div_iff₀ hpos]; exact key
  have e4 : E * M / (M * K⁻¹ * (1 / 2 : ℝ) ^ N) = K * 2 ^ N * E := by
    rw [one_div, inv_pow]
    field_simp
  rw [e4] at h3
  calc ‖n74_f_P x w‖ ≤ K * 2 ^ N * E := h3
    _ ≤ K * Real.exp (π + w.im) * E := by gcongr

/-- `‖B⁻¹ − A⁻¹‖ ≤ 2δ‖A⁻¹‖` from `‖B − A‖ ≤ δ‖A‖`, `δ ≤ ½`. -/
lemma n77_s11_inv_sub {A B : ℂ} {δ : ℝ} (hA : A ≠ 0) (hδ : δ ≤ 1 / 2)
    (h : ‖B - A‖ ≤ δ * ‖A‖) : ‖B⁻¹ - A⁻¹‖ ≤ 2 * δ * ‖A⁻¹‖ := by
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hδ0 : 0 ≤ δ := by
    by_contra hn; push_neg at hn
    have := mul_neg_of_neg_of_pos hn hAn; linarith [norm_nonneg (B - A)]
  have hBn : ‖A‖ / 2 ≤ ‖B‖ := by
    have := norm_sub_norm_le A B
    rw [← norm_neg (A - B), neg_sub] at this
    nlinarith
  have hB : B ≠ 0 := fun e ↦ by rw [e, norm_zero] at hBn; linarith
  have hBn0 : 0 < ‖B‖ := norm_pos_iff.2 hB
  have e : B⁻¹ - A⁻¹ = (A - B) / (A * B) := by field_simp
  rw [e, norm_div, norm_mul, norm_inv, ← norm_neg (A - B), neg_sub, div_le_iff₀ (by positivity)]
  calc ‖B - A‖ ≤ δ * ‖A‖ := h
    _ = 2 * δ * ‖A‖⁻¹ * (‖A‖ * (‖A‖ / 2)) := by field_simp
    _ ≤ 2 * δ * ‖A‖⁻¹ * (‖A‖ * ‖B‖) := by gcongr

/-- **Lemma P389 (1b)**: for `0 < ε_max < 90°` there are `C`, `r₀ > 0` such that for
`0 < arg x ≤ ε_max`, `0 < |x| ≤ r₀` (`t = −2πix`, `P(w) = Φ_b(w/(2πb))`): on
`Γ₋ = {r + 2πi/3 : r ≤ 0}`, `P(w) = exp(−Li₂(−e^w)/t)(1 + O(|t|))`, i.e.
`|P(w) − exp(−Li₂(−e^w)/t)| ≤ C|t||exp(−Li₂(−e^w)/t)|`; on `Γ₊ = {2πi/3 + se^{iπ/4} : s ≥ 0}`,
`|P(w)| ≤ Ce^{Cs}|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|`.

Scope: `Li₂` is the continued dilogarithm `Li2c`; `r₀ ≤ min(¼, ½cos ε_max)` (the text:
`|x| ≤ ½cos ε_max`, with `O(|t|)` as `|t| → 0`).
[formalises: v281 Lemma P389 (1b)] -/
theorem n77_s11_P389_1b {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      (∀ r : ℝ, r ≤ 0 → ∀ w : ℂ, w = r + n74_f_ws →
        ‖n74_f_P x w - cexp (-Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
          C * ‖-2 * π * I * x‖ * ‖cexp (-Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
      (∀ s : ℝ, 0 ≤ s → ∀ w : ℂ, w = n74_f_ws + s * cexp ((π / 4 : ℝ) * I) →
        ‖n74_f_P x w‖ ≤ C * Real.exp (C * s) *
          ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖) := by
  have hpi := Real.pi_pos
  obtain ⟨C₁, hC₁, hS⟩ := n77_p9_lemmaP382_3ii hεm (ε := π / 3) (by positivity)
  set K := Real.exp ((30 * n77_p9_kap εm + 3) * π) with hK
  have hc : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set r₀ := min (min (1 / 4) (Real.cos εm / 2)) (1 / (4 * π * C₁)) with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  set C := 2 * C₁ + K * Real.exp (π + 2 * π / 3) + 1 with hC
  refine ⟨C, r₀, hr₀0, fun x hx0 h0 h1 hxr ↦ ⟨fun r hr w hw ↦ ?_, fun s hs w hw ↦ ?_⟩⟩
  · have hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxr.trans (min_le_left _ _)
    obtain ⟨hxi, hxre, hx2, harg⟩ := n77_s11_sec hεm hx0 h0 h1 hx
    have hcx := n77_s11_half_lt_inv_re hx0 hx2
    have hwim : w.im = 2 * π / 3 := by rw [hw]; simp [n74_f_ws_im]
    have hwre : w.re = r := by rw [hw]; simp [n74_f_ws_re]
    have hw1 : |w.im| ≤ π - π / 3 := by rw [hwim, abs_of_pos (by positivity)]; linarith
    have hD : fadD x w ≠ 0 := n74_f_fadD_ne hxi (by
      rw [hwre, hwim]
      have : r * x.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hr hxre.le
      nlinarith)
    have hP := n77_s11_P_eq_exp hxi hxre hcx (hw1.trans (by linarith)) hD
    have hB := hS x hx0 harg hx w hw1
    have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
    have hδ : C₁ * ‖-2 * π * I * x‖ ≤ 1 / 2 := by
      have h2 : ‖x‖ ≤ 1 / (4 * π * C₁) := hxr.trans (min_le_right _ _)
      rw [htn]
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have hA : cexp (Li2c (-cexp w) / (-2 * π * I * x)) ≠ 0 := exp_ne_zero _
    have h := n77_s11_inv_sub hA hδ (by rw [mul_assoc] at hB; linarith [hB])
    have e1 : (cexp (-fadInt x w (1 / 2)))⁻¹ = n74_f_P x w := by
      rw [hP, ← Complex.exp_neg, neg_neg]
    have e2 : (cexp (Li2c (-cexp w) / (-2 * π * I * x)))⁻¹ =
        cexp (-Li2c (-cexp w) / (-2 * π * I * x)) := by
      rw [← Complex.exp_neg, neg_div]
    rw [e1, e2] at h
    refine h.trans ?_
    have hn := norm_nonneg (cexp (-Li2c (-cexp w) / (-2 * π * I * x)))
    have ht := norm_nonneg (-2 * π * I * x)
    have : 2 * C₁ ≤ C := by
      have : 0 ≤ K * Real.exp (π + 2 * π / 3) := by positivity
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ht) hn
  · have hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxr.trans (min_le_left _ _)
    have h2 : 0 ≤ √2 / 2 := by positivity
    have h2' : √2 / 2 ≤ 1 := by
      have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    have hwre : w.re = s * (√2 / 2) := by
      rw [hw, n77_s11_exp_pi_four]; simp [n74_f_ws_re]
    have hwim : w.im = 2 * π / 3 + s * (√2 / 2) := by
      rw [hw, n77_s11_exp_pi_four]; simp [n74_f_ws_im]
    have hb := n77_s11_P_right hεm hx0 h0 h1 hx (w := w) (by rw [hwre]; positivity)
      (by rw [hwim]; have : 0 ≤ s * (√2 / 2) := by positivity
          linarith) (fun h ↦ by rw [hwim] at h; rw [hwre]; linarith)
    refine hb.trans ?_
    have hE := norm_nonneg
      (cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x)))
    refine mul_le_mul_of_nonneg_right ?_ hE
    have hC1 : K * Real.exp (π + 2 * π / 3) ≤ C := by linarith
    have hK0 : 0 ≤ K * Real.exp (π + 2 * π / 3) := by positivity
    have hC2 : 1 ≤ C := by linarith
    have hs2 : s * (√2 / 2) ≤ C * s := by nlinarith
    rw [hwim, show π + (2 * π / 3 + s * (√2 / 2)) = (π + 2 * π / 3) + s * (√2 / 2) by ring,
      Real.exp_add, ← mul_assoc]
    gcongr

end MockTheta.N77
