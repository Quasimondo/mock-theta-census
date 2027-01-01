module

public import MockTheta.N74FPhi
import Mathlib.Tactic

/-!
# Step 4 (b) of v118 for `cos(arg x) ≥ 0.78`

A copy of `MockTheta.N74.n74_f_P_ray_le` (`MockTheta.N74FPhi`) under `0.78·|x| ≤ Re x` in place
of `0.89·|x| ≤ Re x`, for the sector `0 < arg x ≤ arctan(4/5)` (`α ≥ 0.896` in v116):

* `n77_l9_P_ray_le`: for `Re w ≥ 2`, `Im w ≥ 0`, `|x| ≤ ¼`, `cos(arg x) ≥ 0.78`:
  `|P(w)| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|`.

The only change is `|Q̃^{1/2}e^{v/x}| ≤ e^{−6}` (instead of `e^{−7}`) for `Re v ≤ −2`, `Im v ≤ π`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N47 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7
  MockTheta.V118C MockTheta.N74

variable {x : ℂ}

lemma n77_l9_norm_aD_le (hx : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcos : 0.78 * ‖x‖ ≤ x.re)
    {v : ℂ} (hre : v.re ≤ -2) (him : v.im ≤ π) : ‖n74_f_aD x v‖ ≤ 1 / 2 := by
  have hx0 := z9_ne_zero hx
  have hn := norm_pos_iff.2 hx0
  rw [n74_f_norm_aD, n74_f_div_re]
  have h1 : ((v - π * I).re * x.re + (v - π * I).im * x.im) / ‖x‖ ^ 2 ≤ -6 := by
    rw [div_le_iff₀ (by positivity)]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero]
    have : (v.im - π) * x.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le
    nlinarith
  calc Real.exp _ ≤ Real.exp (-6) := Real.exp_le_exp.2 h1
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
      have := Real.add_one_le_exp 6; linarith

/-- **Step 4 (b) of v118**: `|Φ_b(w/(2πb))| ≤ C·e^{Im w}·|exp((w²/2 + π²/6 + Li₂(−e^{−w}))/t)|`
for `Re w ≥ 2`, `Im w ≥ 0`, uniformly for `|x| ≤ ¼`, `cos(arg x) ≥ 0.78`. -/
theorem n77_l9_P_ray_le (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcos : 0.78 * ‖x‖ ≤ x.re)
    (harg : |arg x| ≤ π / 3) {w : ℂ} (hre : 2 ≤ w.re) (him : 0 ≤ w.im) :
    ‖n74_f_P x w‖ ≤ Real.exp (21 * π + 1) * Real.exp w.im *
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ := by
  have hx0 := z9_ne_zero hxi
  have hxn := norm_pos_iff.2 hx0
  have hcone : ‖x‖ ≤ 2 * x.re := by linarith
  have hpi := Real.pi_pos
  set t : ℂ := -2 * π * I * x with ht
  have ht0 : t ≠ 0 := by rw [ht]; simp [hx0, Real.pi_ne_zero]
  by_cases hD : fadD x w = 0
  · rw [n74_f_P_eq hxi, hD, div_zero, norm_zero]; positivity
  -- the inversion relation
  set y := w / (2 * π * z9_b x) with hy
  have hDm : fadD x (-w) ≠ 0 := n74_f_fadD_ne hxi (by
    simp only [neg_re, neg_im]
    have : 0 ≤ w.im * x.im := mul_nonneg him hxi.le
    nlinarith)
  have hinv := z9_inversion hxi y
  have hy' : -y = (-w) / (2 * π * z9_b x) := by rw [hy]; ring
  have hDy : z9_D x y ≠ 0 := by rw [← n74_f_D, n74_f_D_eq hxi]; exact hD
  have hDy' : z9_D x (-y) ≠ 0 := by rw [hy', ← n74_f_D, n74_f_D_eq hxi]; exact hDm
  have hprod : n74_f_P x w * n74_f_P x (-w) = z9_K0 x * cexp (π * I * y ^ 2) := by
    rw [n74_f_P, n74_f_P, ← hy, ← hy', z9_Phi, z9_Phi, div_mul_div_comm,
      div_eq_iff (mul_ne_zero hDy hDy'), hinv]
  -- the shift to the strip
  set N : ℕ := ⌊(w.im + π) / (2 * π)⌋₊ with hN
  have hN1 : (N : ℝ) ≤ (w.im + π) / (2 * π) := Nat.floor_le (by positivity)
  have hN2 : (w.im + π) / (2 * π) < N + 1 := Nat.lt_floor_add_one _
  set w₀ := -w + 2 * π * I * N with hw₀
  have hw₀re : w₀.re = -w.re := by simp [hw₀]
  have hw₀im : w₀.im = 2 * π * N - w.im := by simp [hw₀]; ring
  have hw₀1 : w₀.im ≤ π := by
    rw [hw₀im]; rw [le_div_iff₀ (by positivity)] at hN1; linarith
  have hw₀2 : -π < w₀.im := by
    rw [hw₀im]; rw [div_lt_iff₀ (by positivity)] at hN2; linarith
  have hDj : ∀ j : ℕ, fadD x (w₀ - 2 * π * I * j) ≠ 0 := fun j ↦ n74_f_fadD_ne hxi (by
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
      hw₀re]
    have : (w₀.im - 2 * π * j) * x.im ≤ π * x.im :=
      mul_le_mul_of_nonneg_right (by have := Nat.cast_nonneg (α := ℝ) j; nlinarith) hxi.le
    nlinarith)
  have hiter := n74_f_P_iter hxi hDj N
  have hmw : w₀ - 2 * π * I * N = -w := by rw [hw₀]; ring
  rw [hmw] at hiter
  have hprodN : (1 / 2 : ℝ) ^ N ≤
      ‖∏ j ∈ Finset.range N, (1 - n74_f_aD x (w₀ - 2 * π * I * j))‖ := by
    have e : ∏ _j ∈ Finset.range N, (1 / 2 : ℝ) = (1 / 2) ^ N := by simp
    rw [norm_prod, ← e]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
    have hb := n77_l9_norm_aD_le hxi hx4 hcos (v := w₀ - 2 * π * I * j)
      (by simp [hw₀re]; linarith) (by
        simp only [sub_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
          im_ofNat, natCast_re, natCast_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero,
          zero_add]
        have := Nat.cast_nonneg (α := ℝ) j; nlinarith)
    have := norm_sub_norm_le (1 : ℂ) (n74_f_aD x (w₀ - 2 * π * I * j))
    rw [norm_one] at this; linarith
  -- Lemma F at `w₀`
  have hP0 := n74_f_P_eq_exp hxi hx4 hcone (w := w₀) (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
    (by rw [n74_f_D_eq hxi]; simpa using hDj 0)
  have hF := n49_lemmaF hx0 hx4 harg (w := w₀) (by rw [hw₀re]; linarith)
    (abs_le.2 ⟨hw₀2.le, hw₀1⟩)
  have hexp0 : cexp w₀ = cexp (-w) := by
    rw [hw₀, Complex.exp_add, show (2 : ℂ) * π * I * N = N * (2 * π * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  rw [hexp0, n74_f_Li2_eq w hre] at hF
  set L := Li2c (-cexp (-w))
  have hF' : ‖fadInt x w₀ (1 / 2) - (-L / t)‖ ≤ 21 * π := by
    refine le_trans (le_of_eq ?_) (hF.trans ?_)
    · congr 1; rw [ht]; ring
    · have : Real.exp (w₀.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hw₀re]; linarith)
      nlinarith
  have hlow : ‖cexp (-L / t)‖ * Real.exp (-(21 * π)) ≤ ‖n74_f_P x w₀‖ := by
    rw [hP0]
    refine le_trans ?_ (n74_f_norm_exp_ge _ (-L / t))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)
  -- assemble
  have hPm : 0 < ‖n74_f_P x (-w)‖ := by
    rw [hiter]
    refine lt_of_lt_of_le ?_ (norm_mul _ _).symm.le
    refine mul_pos (lt_of_lt_of_le (mul_pos (norm_pos_iff.2 (exp_ne_zero _)) (Real.exp_pos _))
      hlow) (lt_of_lt_of_le (by positivity) hprodN)
  have hK := n74_f_norm_K0_le hxi
  have hgauss : π * I * y ^ 2 = w ^ 2 / (2 * t) := by
    rw [hy, ht, div_pow, mul_pow, mul_pow, z9_b_sq hxi]
    have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [I_sq]; ring
  have hmain : ‖n74_f_P x w‖ * ‖n74_f_P x (-w)‖ ≤
      ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ := by
    rw [← norm_mul, hprod, norm_mul, hgauss]
    exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hlowPm : ‖cexp (-L / t)‖ * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N ≤
      ‖n74_f_P x (-w)‖ := by
    rw [hiter, norm_mul]
    exact mul_le_mul hlow hprodN (by positivity) (norm_nonneg _)
  have hcomb : ‖cexp ((π : ℂ) ^ 2 / (6 * t))‖ * ‖cexp (w ^ 2 / (2 * t))‖ =
      ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖ * ‖cexp (-L / t)‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; field_simp; ring
  have h2N : (2 : ℝ) ^ N ≤ Real.exp (1 + w.im) := by
    calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N :=
          pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) N
      _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (1 + w.im) := Real.exp_le_exp.2 (by
          rw [le_div_iff₀ (by positivity)] at hN1
          have := Real.pi_gt_three
          nlinarith)
  set E := ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + L) / t)‖
  set M := ‖cexp (-L / t)‖
  have hM : 0 < M := norm_pos_iff.2 (exp_ne_zero _)
  have key : ‖n74_f_P x w‖ * (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) ≤ E * M :=
    (mul_le_mul_of_nonneg_left hlowPm (norm_nonneg _)).trans (hmain.trans (le_of_eq hcomb))
  have hpos : 0 < M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N := by positivity
  have h3 : ‖n74_f_P x w‖ ≤ E * M / (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) := by
    rw [le_div_iff₀ hpos]; exact key
  have e4 : E * M / (M * Real.exp (-(21 * π)) * (1 / 2 : ℝ) ^ N) =
      Real.exp (21 * π) * 2 ^ N * E := by
    rw [Real.exp_neg, one_div, inv_pow]
    field_simp
  rw [e4] at h3
  calc ‖n74_f_P x w‖ ≤ Real.exp (21 * π) * 2 ^ N * E := h3
    _ ≤ Real.exp (21 * π) * Real.exp (1 + w.im) * E := by gcongr
    _ = Real.exp (21 * π + 1) * Real.exp w.im * E := by
      rw [Real.exp_add, Real.exp_add]; ring

end MockTheta.N77
