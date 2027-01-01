module

public import MockTheta.N69FP275
import Mathlib.Tactic

/-!
# v221 Lemma P278 (b), (c): `E⁻(Y; σ) ≤ 0.0275` for `|σ| ≥ 20`, `≤ 0.135` for `|σ| ≥ √15`

The method of `MockTheta/N69FP275B.lean` (Lemma P275 (b) of v220) with sharper constants, in place
of the cell certificate of the text. With `s = √(1 + σ²)` and `u = Ys`:

* for `u ≤ 3.8`: `4sinh²(Y/2) + 4sin²(Yσ/2) ≥ u²(1 − u²/24)²` (`sin x ≥ x(1 − x²/6)`), and
  `−log(1 − w) ≤ 3w` for `w ≤ 2/3`, so `E⁻ ≤ K₂(u)/s` with `K₂(u) = ½u(1 − log u) + u³/48 ≤ 0.53`
  (`n75_b1_K2_le`, by `log u ≥ log c + 2(u − c)/(u + c)` on `[1, 2]`, `[2, 3]`, `[3, 3.8]`);
* for `u ≥ 3.8`: the crude bound of `N69FP275B.lean`, decreasing in `Y`, evaluated at `Y = 3.8/s`
  with `log 3.8 ≤ 1.3363`, `log 20 ≥ 2.99`, `log 4 ≥ 1.386`.

Both bounds hold for every `|σ| ≥ 20` resp. `|σ| ≥ √15` (the text: `|σ| ≤ 70` in addition).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.N52 MockTheta.N69

/-- `4sinh²(Y/2) + 4sin²(Yσ/2) ≥ u²(1 − u²/24)²` for `u² = Y²(1 + σ²) ≤ 24`. -/
lemma n75_b1_Q_ge {Y : ℝ} (hY : 0 ≤ Y) (σ : ℝ) (hu : Y ^ 2 * (1 + σ ^ 2) ≤ 24) :
    Y ^ 2 * (1 + σ ^ 2) * (1 - Y ^ 2 * (1 + σ ^ 2) / 24) ^ 2 ≤
      4 * Real.sinh (Y / 2) ^ 2 + 4 * Real.sin (Y * σ / 2) ^ 2 := by
  set w := 1 - Y ^ 2 * (1 + σ ^ 2) / 24 with hw
  have hw0 : 0 ≤ w := by simp only [w]; linarith
  have hw1 : w ≤ 1 := by simp only [w]; nlinarith [sq_nonneg Y, sq_nonneg σ]
  have h1 : Y / 2 ≤ Real.sinh (Y / 2) := Real.self_le_sinh_iff.2 (by linarith)
  have h1' : (Y / 2) ^ 2 ≤ Real.sinh (Y / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  set x := |Y * σ / 2| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  have hx2 : x ^ 2 = (Y * σ) ^ 2 / 4 := by rw [hx, sq_abs]; ring
  have hxw : w ≤ 1 - x ^ 2 / 6 := by
    rw [hx2]; simp only [w]; nlinarith [sq_nonneg Y]
  have hs := Real.sin_ge_sub_cube hx0
  have hs2 : x * w ≤ Real.sin x := by nlinarith [mul_le_mul_of_nonneg_left hxw hx0]
  have hsq : (x * w) ^ 2 ≤ Real.sin (Y * σ / 2) ^ 2 := by
    have : Real.sin (Y * σ / 2) ^ 2 = Real.sin x ^ 2 := by
      rw [hx]; rcases le_total 0 (Y * σ / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    rw [this]; exact pow_le_pow_left₀ (by positivity) hs2 2
  have hw2 : w ^ 2 ≤ 1 := by nlinarith
  have e : Y ^ 2 * (1 + σ ^ 2) * w ^ 2 = Y ^ 2 * w ^ 2 + 4 * (x * w) ^ 2 := by
    rw [mul_pow, hx2]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hw2 (sq_nonneg Y)]

/-- `K₂(u) = ½u(1 − log u) + u³/48`. -/
def n75_b1_K2 (u : ℝ) : ℝ := (u - u * Real.log u) / 2 + u ^ 3 / 48

lemma n75_b1_continuous_K2 : Continuous n75_b1_K2 := by
  unfold n75_b1_K2
  exact ((continuous_id.sub Real.continuous_mul_log).div_const 2).add
    ((continuous_pow 3).div_const 48)

lemma n75_b1_hasDerivAt_K2 {u : ℝ} (hu : 0 < u) :
    HasDerivAt n75_b1_K2 (-Real.log u / 2 + u ^ 2 / 16) u := by
  have h := (((hasDerivAt_id' u).sub (Real.hasDerivAt_mul_log hu.ne')).div_const 2).add
    ((hasDerivAt_pow 3 u).div_const 48)
  refine h.congr_deriv ?_
  push_cast; ring

/-- `log u ≥ log c + 2(u − c)/(u + c)` for `0 < c ≤ u`. -/
lemma n75_b1_log_ge {c u : ℝ} (hc : 0 < c) (hu : c ≤ u) :
    Real.log c + 2 * (u - c) / (u + c) ≤ Real.log u := by
  have h := n69_f_log_ge (u := u / c) (by rw [le_div_iff₀ hc]; linarith)
  rw [Real.log_div (by linarith) hc.ne'] at h
  have e : 2 * (u / c - 1) / (u / c + 1) = 2 * (u - c) / (u + c) := by
    field_simp
  linarith

lemma n75_b1_log2 : 0.6931 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- `K₂(u) ≤ 0.53` for `0 ≤ u ≤ 3.8`. -/
lemma n75_b1_K2_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 3.8) : n75_b1_K2 u ≤ 0.53 := by
  unfold n75_b1_K2
  rcases h0.lt_or_eq with hu | rfl
  swap; · norm_num
  rcases le_or_gt u 1 with h2 | h2
  · have := Real.one_sub_inv_le_log_of_pos hu
    have e : u * (1 - u⁻¹) = u - 1 := by field_simp
    have h3 : u - 1 ≤ u * Real.log u := by
      rw [← e]; exact mul_le_mul_of_nonneg_left this hu.le
    have h4 : u ^ 3 ≤ 1 := pow_le_one₀ hu.le h2
    linarith
  rcases le_or_gt u 2 with h3 | h3
  · have hl := n75_b1_log_ge one_pos h2.le
    rw [Real.log_one, zero_add] at hl
    have h4 : u * (2 * (u - 1) / (u + 1)) ≤ u * Real.log u :=
      mul_le_mul_of_nonneg_left hl hu.le
    have e : u * (2 * (u - 1) / (u + 1)) = 2 * u * (u - 1) / (u + 1) := by ring
    rw [e, div_le_iff₀ (by linarith)] at h4
    nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 h3)) hu.le,
      sq_nonneg (u - 1.25), mul_nonneg (sq_nonneg (u - 1.25)) hu.le]
  rcases le_or_gt u 3 with h4 | h4
  · have hl := n75_b1_log_ge two_pos h3.le
    have hl2 := n75_b1_log2
    have h5 : u * (0.6931 + 2 * (u - 2) / (u + 2)) ≤ u * Real.log u :=
      mul_le_mul_of_nonneg_left (by linarith) hu.le
    have e : u * (0.6931 + 2 * (u - 2) / (u + 2)) =
        (0.6931 * u * (u + 2) + 2 * u * (u - 2)) / (u + 2) := by field_simp
    rw [e, div_le_iff₀ (by linarith)] at h5
    nlinarith [mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h4),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h4)) hu.le]
  · have hl := n75_b1_log_ge (by norm_num : (0 : ℝ) < 3) h4.le
    have hl3 := n75_b1_log_ge (c := 2) (u := 3) two_pos (by norm_num)
    have hl2 := n75_b1_log2
    have h3' : 1.0931 ≤ Real.log 3 := by norm_num at hl3; linarith
    have h5 : u * (1.0931 + 2 * (u - 3) / (u + 3)) ≤ u * Real.log u :=
      mul_le_mul_of_nonneg_left (by linarith) hu.le
    have e : u * (1.0931 + 2 * (u - 3) / (u + 3)) =
        (1.0931 * u * (u + 3) + 2 * u * (u - 3)) / (u + 3) := by field_simp
    rw [e, div_le_iff₀ (by linarith)] at h5
    nlinarith [mul_nonneg (sub_nonneg.2 h4.le) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h4.le) (sub_nonneg.2 h1)) hu.le]

/-- For `u = Ys ≤ 3.8`: `E⁻(Y; σ) ≤ K₂(Ys)/s`. -/
lemma n75_b1_Em_small {Y σ : ℝ} (hY : 0 ≤ Y) (hu : Y * n69_f_s σ ≤ 3.8) :
    n52_ca_Em Y σ ≤ n75_b1_K2 (Y * n69_f_s σ) / n69_f_s σ := by
  set s := n69_f_s σ with hs_def
  have hs : 0 < s := n69_f_s_pos σ
  have hs2 : s ^ 2 = 1 + σ ^ 2 := n69_f_s_sq σ
  have h := n69_f_anti (f := fun y ↦ n52_ca_Em y σ - n75_b1_K2 (y * s) / s)
    (f' := fun y ↦ -(Real.log (4 * Real.sinh (y / 2) ^ 2 + 4 * Real.sin (y * σ / 2) ^ 2)) / 4 -
      (-Real.log (y * s) / 2 + (y * s) ^ 2 / 16)) (p := 0) (q := Y) ?_ ?_ ?_ Y
    ⟨hY, le_refl Y⟩
  · simp only [zero_mul, n69_f_Em_zero] at h
    have hK0 : n75_b1_K2 0 = 0 := by norm_num [n75_b1_K2]
    rw [hK0, zero_div, sub_zero] at h
    linarith
  · refine ((n69_f_contOn_Em σ).mono Icc_subset_Ici_self).sub ?_
    exact ((n75_b1_continuous_K2.comp (continuous_id.mul continuous_const)).div_const
      _).continuousOn
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hE : HasDerivAt (fun y ↦ n52_ca_Em y σ)
        (-(Real.log (4 * Real.sinh (x / 2) ^ 2 + 4 * Real.sin (x * σ / 2) ^ 2)) / 4) x := by
      refine (n69_f_hasDerivAt_Emc hx0 σ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact n69_f_Em_eq hy σ
    have hK := ((n75_b1_hasDerivAt_K2 (mul_pos hx0 hs)).comp x
      ((hasDerivAt_id' x).mul_const s)).div_const s
    refine (hE.sub hK).congr_deriv ?_
    field_simp
  · intro x hx
    have hx0 : 0 < x := hx.1
    have hu0 : 0 < x * s := mul_pos hx0 hs
    have hxu : x * s ≤ 3.8 := le_trans (mul_le_mul_of_nonneg_right hx.2.le hs.le) hu
    have hu2 : (x * s) ^ 2 = x ^ 2 * (1 + σ ^ 2) := by rw [mul_pow, hs2]
    set u := x * s
    have hu24 : u ^ 2 ≤ 14.44 := by nlinarith
    have hQ := n75_b1_Q_ge hx0.le σ (by rw [← hu2]; linarith)
    rw [← hu2] at hQ
    have hpos : 0 < 1 - u ^ 2 / 24 := by nlinarith
    have hlog := Real.log_le_log (by positivity) hQ
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : (1 - u ^ 2 / 24)⁻¹ ≤ 1 + 3 * (u ^ 2 / 24) := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith
    push_cast at hlog
    nlinarith [sq_nonneg u]

/-- The crude bound at `Y ≥ 3.8/s`, as in `N69.n69_f_Em_le`. -/
lemma n75_b1_Em_large {Y σ : ℝ} (hY : 0 ≤ Y) (hu : 3.8 < Y * n69_f_s σ) (hs2 : 2 ≤ n69_f_s σ) :
    n52_ca_Em Y σ ≤ (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log (n69_f_s σ) - 1) + π ^ 2 / 12) /
      n69_f_s σ ^ 2 + π ^ 2 / 12 / n69_f_s σ := by
  set s := n69_f_s σ with hs_def
  have hs0 := n69_f_s_pos σ
  have hss := n69_f_s_sq σ
  set Y₀ := 3.8 / s
  have hY0 : 0 < Y₀ := by positivity
  have hYY : Y₀ ≤ Y := by rw [div_le_iff₀ hs0]; linarith
  have h1 := n69_f_Em_crude hY σ
  have h2 := n69_f_Li2R_le hY
  have h3 := n69_f_crude_mono (s := s) hs2 hY0 hYY
  have e1 : (π ^ 2 / 6 + s * Li2R (Real.exp (-Y))) / (1 + σ ^ 2) / 2 =
      π ^ 2 / (12 * s ^ 2) + Li2R (Real.exp (-Y)) / (2 * s) := by
    rw [← hss]; field_simp; ring
  rw [e1] at h1
  have h4 : Li2R (Real.exp (-Y)) / (2 * s) ≤ (π ^ 2 / 6 - Y + Y * Real.log Y) / (2 * s) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have hlog38 : Real.log 3.8 ≤ 1.3363 := by
    have e : (3.8 : ℝ) = 4 * 0.95 := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.95 by norm_num)
    have := Real.log_two_lt_d9
    push_cast; linarith
  have hlogY0 : Real.log Y₀ ≤ 1.3363 - Real.log s := by
    rw [Real.log_div (by norm_num) hs0.ne']; linarith
  have hv : -Y₀ ^ 2 / 8 + (Y₀ * Real.log Y₀ - Y₀) / (2 * s) =
      (-(1.805 : ℝ) + 1.9 * (Real.log Y₀ - 1)) / s ^ 2 := by
    simp only [Y₀]; field_simp; ring
  have hv2 : (-(1.805 : ℝ) + 1.9 * (Real.log Y₀ - 1)) / s ^ 2 ≤
      (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1)) / s ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e5 : (π ^ 2 / 6 - Y + Y * Real.log Y) / (2 * s) =
      π ^ 2 / 6 / (2 * s) + (Y * Real.log Y - Y) / (2 * s) := by ring
  have e6 : π ^ 2 / (12 * s ^ 2) + π ^ 2 / 6 / (2 * s) = π ^ 2 / 12 / s ^ 2 + π ^ 2 / 12 / s := by
    field_simp; ring
  have e7 : (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1)) / s ^ 2 + π ^ 2 / 12 / s ^ 2 =
      (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1) + π ^ 2 / 12) / s ^ 2 := by ring
  linarith

/-- **Lemma P278 (b)** of v221: `E⁻(Y; σ) ≤ 0.0275` for all `Y ≥ 0` and `|σ| ≥ 20`.

Scope: `E⁻(Y; σ)` by the first form of v220 (`N52.n52_ca_Em`, series `V210.Li2`); the bound holds
for every `|σ| ≥ 20` (the text: also `|σ| ≤ 70`). Instead of the cell certificate of the text the
proof is analytic (the bounds `K₂(u)/s` for `u ≤ 3.8` and the crude bound for `u ≥ 3.8`).
[formalises: v221 Lemma P278 (b)] -/
theorem n75_b1_Em_le_b {Y σ : ℝ} (hY : 0 ≤ Y) (hσ : 20 ≤ |σ|) : n52_ca_Em Y σ ≤ 0.0275 := by
  set s := n69_f_s σ with hs_def
  have hs0 := n69_f_s_pos σ
  have hss := n69_f_s_sq σ
  have hσ2 : 400 ≤ σ ^ 2 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hs20 : 20 ≤ s := by nlinarith
  rcases le_or_gt (Y * s) 3.8 with hu | hu
  · have h1 := n75_b1_Em_small hY hu
    have h2 := n75_b1_K2_le (by positivity) hu
    have : n75_b1_K2 (Y * s) / s ≤ 0.0275 := by rw [div_le_iff₀ hs0]; nlinarith
    linarith
  · have h1 := n75_b1_Em_large hY hu (by linarith)
    have hl20 : 2.99 ≤ Real.log s := by
      have h16 : Real.log 20 = 4 * Real.log 2 + Real.log 1.25 := by
        rw [show (20 : ℝ) = 2 ^ 4 * 1.25 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; push_cast; ring
      have hl := n75_b1_log_ge (c := 1) (u := 1.25) one_pos (by norm_num)
      rw [Real.log_one] at hl
      have := Real.log_le_log (by norm_num) hs20
      have := n75_b1_log2
      norm_num at hl; linarith
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    have hpi : π ^ 2 / 12 ≤ 0.8269 := by nlinarith
    have hn : -(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1) + π ^ 2 / 12 ≤ -5.9 := by linarith
    have h3 : (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1) + π ^ 2 / 12) / s ^ 2 ≤
        -5.9 / s ^ 2 := div_le_div_of_nonneg_right hn (by positivity)
    have h4 : π ^ 2 / 12 / s ≤ 0.8269 / s := div_le_div_of_nonneg_right hpi hs0.le
    have h5 : -5.9 / s ^ 2 + 0.8269 / s ≤ 0.0275 := by
      rw [div_add_div _ _ (by positivity) hs0.ne', div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hs20) hs0.le]
    linarith

/-- **Lemma P278 (c)** of v221: `E⁻(Y; σ) ≤ 0.135` for all `Y ≥ 0` and `|σ| ≥ √15`.

Scope: `E⁻(Y; σ)` as in (b) (`N52.n52_ca_Em`); the bound holds for every `|σ| ≥ √15` (the text:
also `|σ| ≤ 70`). Analytic proof as for (b) instead of the cell certificate of the text.
[formalises: v221 Lemma P278 (c)] -/
theorem n75_b1_Em_le_c {Y σ : ℝ} (hY : 0 ≤ Y) (hσ : √15 ≤ |σ|) : n52_ca_Em Y σ ≤ 0.135 := by
  set s := n69_f_s σ with hs_def
  have hs0 := n69_f_s_pos σ
  have hss := n69_f_s_sq σ
  have hσ2 : 15 ≤ σ ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg 15) hσ 2
    rwa [Real.sq_sqrt (by norm_num), sq_abs] at this
  have hs4 : 4 ≤ s := by nlinarith
  rcases le_or_gt (Y * s) 3.8 with hu | hu
  · have h1 := n75_b1_Em_small hY hu
    have h2 := n75_b1_K2_le (by positivity) hu
    have : n75_b1_K2 (Y * s) / s ≤ 0.135 := by rw [div_le_iff₀ hs0]; nlinarith
    linarith
  · have h1 := n75_b1_Em_large hY hu (by linarith)
    have hl4 : 1.386 ≤ Real.log s := by
      have h4 := Real.log_le_log (by norm_num) hs4
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4
      have := n75_b1_log2
      push_cast at h4; linarith
    have hp := Real.pi_lt_d2
    have hp0 := Real.pi_pos
    have hpi : π ^ 2 / 12 ≤ 0.8269 := by nlinarith
    have hn : -(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1) + π ^ 2 / 12 ≤ -2.97 := by linarith
    have h3 : (-(1.805 : ℝ) + 1.9 * (1.3363 - Real.log s - 1) + π ^ 2 / 12) / s ^ 2 ≤
        -2.97 / s ^ 2 := div_le_div_of_nonneg_right hn (by positivity)
    have h4 : π ^ 2 / 12 / s ≤ 0.8269 / s := div_le_div_of_nonneg_right hpi hs0.le
    have h5 : -2.97 / s ^ 2 + 0.8269 / s ≤ 0.135 := by
      rw [div_add_div _ _ (by positivity) hs0.ne', div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (s - 3.06)]
    linarith

end MockTheta.N75
