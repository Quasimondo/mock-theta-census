module

public import MockTheta.Z10Main
public import MockTheta.Z8Est
import Mathlib.Tactic

/-!
# v231 Theorem 241: the decomposition `F(z; q) = (main contour integral) + O(1)`

See `MockTheta/Z10Main.lean`. Pointwise bounds for `F_z` on the pieces of the contour
(`z10_pw_*`) and the decomposition `z10_main`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.Z10

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 QSeries.Analytic

/-- `e^{−u/T} ≤ T/u`. -/
lemma z10_exp_neg_div_le {u T : ℝ} (hu : 0 < u) (hT : 0 < T) : Real.exp (-(u / T)) ≤ T / u := by
  have h1 := Real.add_one_le_exp (u / T)
  have h2 : 0 < u / T := by positivity
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  linarith

lemma z10_U_real_le (s : ℝ) : (z8_U (s : ℂ)).re ≤ π ^ 2 / 60 := by
  have := z8_re_U_real_le s
  nlinarith [sq_nonneg (s - z8_Xs)]

/-- `−2παY ≤ π|Y|` for `|α| ≤ ½`. -/
lemma z10_alpha_le {α : ℝ} (hα : |α| ≤ 1 / 2) (Y : ℝ) : -(2 * π * α * Y) ≤ π * |Y| := by
  have h1 : |α * Y| ≤ 1 / 2 * |Y| := by rw [abs_mul]; gcongr
  have h2 := neg_abs_le (α * Y)
  have := Real.pi_pos
  nlinarith

/-- The kernel ratio: `e^{(π²/60 + 3/400 + π/10)/T}/(e^{2πη} − 1) ≤ 20T` for `Tη = 1/10`,
`T ≤ ½`. -/
lemma z10_kernel_ratio {T η : ℝ} (hT : 0 < T) (hη : T * η = 1 / 10) (hT2 : T ≤ 1 / 2) :
    Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T) *
      (1 / (Real.exp (2 * π * η) - 1)) ≤ 20 * T := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have hηe : η = 1 / (10 * T) := by field_simp; linarith
  have h1 : 1 ≤ 2 * π * η := by
    rw [hηe, show 2 * π * (1 / (10 * T)) = π / (5 * T) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : 2 ≤ Real.exp (2 * π * η) := by linarith [Real.add_one_le_exp (2 * π * η)]
  have h3 : 1 / (Real.exp (2 * π * η) - 1) ≤ 2 / Real.exp (2 * π * η) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have h4 : (π ^ 2 / 60 + 3 / 400 + π / 10) / T - 2 * π * η ≤ -((1 / 10) / T) := by
    rw [hηe, show 2 * π * (1 / (10 * T)) = π / 5 / T by field_simp; ring, ← sub_div,
      ← neg_div]
    gcongr
    nlinarith
  calc Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T) * (1 / (Real.exp (2 * π * η) - 1)) ≤
        Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T) * (2 / Real.exp (2 * π * η)) := by
        gcongr
    _ = 2 * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T - 2 * π * η) := by
        rw [Real.exp_sub]; ring
    _ ≤ 2 * Real.exp (-((1 / 10) / T)) := by gcongr
    _ ≤ 2 * (T / (1 / 10)) := by gcongr; exact z10_exp_neg_div_le (by norm_num) hT
    _ = 20 * T := by ring

section pw

variable {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hb : z10_HB m ζ K t₁) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁)
  (hT : 0 < (m : ℝ) ^ 2 * t) {z : ℂ} (hz : ‖z‖ = 1) {α : ℝ} (hα : |α| ≤ 1 / 2)
include hb ht ht1 hT hz hα

/-- Near the real axis: `|F_z(x)| ≤ K e^{(π²/60 + 3/400 + π/10)/T}` for `|T Im x| ≤ 1/10`. -/
lemma z10_pw_near (hK : 0 < K) {x : ℂ} (hx : 0 ≤ x.re)
    (hxi : |(m : ℝ) ^ 2 * t * x.im| ≤ 1 / 10) :
    ‖z10_F m ζ t z α x‖ ≤
      K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / ((m : ℝ) ^ 2 * t)) := by
  refine (hb t ht ht1 z hz α x hx (by linarith)).trans ?_
  gcongr
  set Y := (m : ℝ) ^ 2 * t * x.im
  have h1 := z10_U_real_le ((m : ℝ) ^ 2 * t * x.re)
  have h2 := z10_alpha_le hα Y
  have h3 : Y ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]; nlinarith [abs_nonneg Y]
  have := Real.pi_pos
  nlinarith

/-- Far to the right: `|F_z(x)| ≤ K e^{−4/T}` for `T Re x ≥ 7`, `|T Im x| ≤ 3`. -/
lemma z10_pw_far (hK : 0 < K) {x : ℂ} (hx : 7 ≤ (m : ℝ) ^ 2 * t * x.re)
    (hxi : |(m : ℝ) ^ 2 * t * x.im| ≤ 3) :
    ‖z10_F m ζ t z α x‖ ≤ K * Real.exp (-(4 / ((m : ℝ) ^ 2 * t))) := by
  have hx0 : 0 ≤ x.re := by
    by_contra h; replace h := not_le.1 h
    have : (m : ℝ) ^ 2 * t * x.re < 0 := mul_neg_of_pos_of_neg hT h
    linarith
  refine (hb t ht ht1 z hz α x hx0 hxi).trans ?_
  gcongr
  rw [div_le_iff₀ hT, neg_mul, div_mul_cancel₀ _ hT.ne']
  set Y := (m : ℝ) ^ 2 * t * x.im
  set s := (m : ℝ) ^ 2 * t * x.re
  have h1 := z8_re_U_real_le s
  have h2 := z10_alpha_le hα Y
  have hX := z8_Xs_bounds
  have h3 : Y ^ 2 ≤ 9 := by rw [← sq_abs]; nlinarith [abs_nonneg Y]
  have h4 : 13 / 2 ≤ s - z8_Xs := by linarith
  have h5 : (13 / 2 : ℝ) ^ 2 ≤ (s - z8_Xs) ^ 2 := by gcongr
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- On the left side `Re x = ½`: `|F_z(x)| ≤ K e^{1/2}e^{(π + 1/10)|Im x|}` (`T ≤ 1`,
`|T Im x| ≤ 1/10`). -/
lemma z10_pw_left (hK : 0 < K) {x : ℂ} (hx : x.re = 1 / 2)
    (hxi : |(m : ℝ) ^ 2 * t * x.im| ≤ 1 / 10) :
    ‖z10_F m ζ t z α x‖ ≤ K * (Real.exp (1 / 2) * Real.exp ((π + 1 / 10) * |x.im|)) := by
  refine (hb t ht ht1 z hz α x (by rw [hx]; norm_num) (by linarith)).trans ?_
  rw [← Real.exp_add]
  gcongr
  rw [div_le_iff₀ hT, hx]
  set T := (m : ℝ) ^ 2 * t
  have h1 := z10_U_le_self (s := T * x.re) (by rw [hx]; positivity)
  have h2 := z10_alpha_le hα (T * x.im)
  rw [hx] at h1
  have h3 : |T * x.im| = T * |x.im| := by rw [abs_mul, abs_of_pos hT]
  rw [h3] at h2 hxi
  have h4 : (T * x.im) ^ 2 ≤ T * |x.im| * (1 / 10) := by
    rw [← sq_abs, h3, sq]; gcongr
  nlinarith [abs_nonneg x.im]

omit hα in
/-- On the real axis: `|F_z(x)| ≤ K e^{−x/4}` for `Tx ≥ 2`. -/
lemma z10_pw_real (hK : 0 < K) {x : ℝ} (hx : 2 ≤ (m : ℝ) ^ 2 * t * x) :
    ‖z10_F m ζ t z α x‖ ≤ K * Real.exp (-(x / 4)) := by
  have hx0 : 0 ≤ x := by
    by_contra h; replace h := not_le.1 h
    have : (m : ℝ) ^ 2 * t * x < 0 := mul_neg_of_pos_of_neg hT h
    linarith
  refine (hb t ht ht1 z hz α x (by simpa using hx0) (by simp)).trans ?_
  gcongr
  simp only [ofReal_re, ofReal_im, mul_zero, zero_pow two_ne_zero, zero_div, add_zero,
    sub_zero]
  rw [div_le_iff₀ hT]
  set s := (m : ℝ) ^ 2 * t * x
  have h1 := z8_re_U_real_le s
  have hX := z8_Xs_bounds
  have h4 : 3 / 2 ≤ s - z8_Xs := by linarith
  have := Real.pi_lt_d2
  have e : -(x / 4) * ((m : ℝ) ^ 2 * t) = -(s / 4) := by simp only [s]; ring
  rw [e]
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hd : 3 / 2 * (s - z8_Xs) ≤ (s - z8_Xs) ^ 2 := by nlinarith
  linarith

/-- The bottom side `Im x = −η`. -/
lemma z10_E1 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10)
    (hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2) {J : ℕ} (hJ : (m : ℝ) ^ 2 * t * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), z10_F m ζ t z α (x + (-η : ℝ) * I) *
      sumKer (x + (-η : ℝ) * I)‖ ≤ 160 * K := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K * (20 * ((m : ℝ) ^ 2 * t))) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
    rw [norm_mul]
    have hF := z10_pw_near hb ht ht1 hT hz hα hK (x := (x : ℂ) + ((-η : ℝ) : ℂ) * I)
      (by simp; linarith [hx.1]) (by
        rw [show ((x : ℂ) + ((-η : ℝ) : ℂ) * I).im = -η by simp, mul_neg, abs_neg,
          abs_of_pos (by positivity)]
        linarith)
    have hk := norm_sumKer_le_of_im_neg (x := (x : ℂ) + ((-η : ℝ) : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mul_neg, neg_neg] at hk
    calc _ ≤ (K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / ((m : ℝ) ^ 2 * t))) *
          (1 / (Real.exp (2 * π * η) - 1)) := by gcongr
      _ ≤ _ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (z10_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    nlinarith

/-- The top side `Im x = η` with the kernel `K + 1`. -/
lemma z10_E2 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10)
    (hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2) {J : ℕ} (hJ : (m : ℝ) ^ 2 * t * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), z10_F m ζ t z α (x + η * I) *
      (sumKer (x + η * I) + 1)‖ ≤ 160 * K := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K * (20 * ((m : ℝ) ^ 2 * t))) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
    rw [norm_mul]
    have hF := z10_pw_near hb ht ht1 hT hz hα hK (x := (x : ℂ) + (η : ℂ) * I)
      (by simp; linarith [hx.1]) (by
        rw [show ((x : ℂ) + (η : ℂ) * I).im = η by simp, abs_of_pos (by positivity)]
        linarith)
    have hk := norm_sumKer_add_one_le_of_im_pos (x := (x : ℂ) + (η : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hk
    calc _ ≤ (K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / ((m : ℝ) ^ 2 * t))) *
          (1 / (Real.exp (2 * π * η) - 1)) := by gcongr
      _ ≤ _ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (z10_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    nlinarith

/-- The right side, `Re x = b`, `Tb ≥ 7`, between heights `y₀`, `y₁` with `|Ty| ≤ 3`, against a
kernel of size `≤ 1`. -/
lemma z10_E_right (hK : 0 < K) {b : ℝ} (hb7 : 7 ≤ (m : ℝ) ^ 2 * t * b) {y₀ y₁ : ℝ}
    (hy₀ : |(m : ℝ) ^ 2 * t * y₀| ≤ 3) (hy₁ : |(m : ℝ) ^ 2 * t * y₁| ≤ 3) {g : ℂ → ℂ}
    (hg : ∀ y : ℝ, ‖g ((b : ℂ) + (y : ℂ) * I)‖ ≤ 1) :
    ‖∫ y : ℝ in y₀..y₁, z10_F m ζ t z α ((b : ℂ) + y * I) * g ((b : ℂ) + y * I)‖ ≤
      3 / 2 * K := by
  set T := (m : ℝ) ^ 2 * t
  have hl : |y₁ - y₀| ≤ 6 / T := by
    rw [abs_mul, abs_of_pos hT] at hy₀ hy₁
    have := abs_sub y₁ y₀
    rw [le_div_iff₀ hT]; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (T / 4)) ?_).trans ?_
  · intro y hy
    have hy' : |T * y| ≤ 3 := by
      rw [abs_mul, abs_of_pos hT] at hy₀ hy₁ ⊢
      rcases le_total y₀ y₁ with h | h
      · rw [uIoc_of_le h] at hy
        have : |y| ≤ max |y₀| |y₁| := abs_le_max_abs_abs hy.1.le hy.2
        rcases le_total |y₀| |y₁| with h' | h'
        · rw [max_eq_right h'] at this; nlinarith
        · rw [max_eq_left h'] at this; nlinarith
      · rw [uIoc_of_ge h] at hy
        have : |y| ≤ max |y₁| |y₀| := abs_le_max_abs_abs hy.1.le hy.2
        rcases le_total |y₀| |y₁| with h' | h'
        · rw [max_eq_left h'] at this; nlinarith
        · rw [max_eq_right h'] at this; nlinarith
    rw [norm_mul]
    have hF := z10_pw_far hb ht ht1 hT hz hα hK (x := (b : ℂ) + (y : ℂ) * I)
      (by rw [show ((b : ℂ) + (y : ℂ) * I).re = b by simp]; exact hb7)
      (by rw [show ((b : ℂ) + (y : ℂ) * I).im = y by simp]; exact hy')
    calc _ ≤ K * Real.exp (-(4 / T)) * 1 := by gcongr; exact hg y
      _ ≤ _ := by rw [mul_one]; gcongr; exact z10_exp_neg_div_le (by norm_num) hT
  · calc K * (T / 4) * |y₁ - y₀| ≤ K * (T / 4) * (6 / T) := by gcongr
      _ = 3 / 2 * K := by field_simp; ring

/-- The left side below the axis, `Re x = ½`, `−η ≤ y ≤ 0`. -/
lemma z10_E4 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10) :
    ‖∫ y : ℝ in (-η)..0, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ K * Real.exp (1 / 2) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦
    K * Real.exp (1 / 2) * Real.exp y)
    (by linarith) (Eventually.of_forall fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · have hyabs : |y| = -y := abs_of_nonpos hy.2
    have hTy : |(m : ℝ) ^ 2 * t * y| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hT, hyabs]; nlinarith [hy.1]
    have hF := z10_pw_left hb ht ht1 hT hz hα hK (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp) (by simpa using hTy)
    have hk := norm_sumKer_le_of_re_half (k := 0) (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hF hk
    rw [norm_mul, hyabs] at *
    calc _ ≤ K * (Real.exp (1 / 2) * Real.exp ((π + 1 / 10) * -y)) * Real.exp (2 * π * y) := by
          gcongr
      _ = K * Real.exp (1 / 2) * Real.exp ((π - 1 / 10) * y) := by
          rw [mul_assoc K, mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          nlinarith [hy.2, Real.pi_gt_three]
  · rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    have := Real.exp_pos (-η)
    nlinarith [mul_pos hK (Real.exp_pos (1 / 2))]

/-- The left side above the axis with the kernel `K + 1`, `0 ≤ y ≤ η`. -/
lemma z10_E5 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10) :
    ‖∫ y : ℝ in (0 : ℝ)..η, z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)‖ ≤ K * Real.exp (1 / 2) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦
    K * Real.exp (1 / 2) * Real.exp (-y))
    hη0.le (Eventually.of_forall fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · have hyabs : |y| = y := abs_of_pos hy.1
    have hTy : |(m : ℝ) ^ 2 * t * y| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hT, hyabs]; nlinarith [hy.2]
    have hF := z10_pw_left hb ht ht1 hT hz hα hK (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp) (by simpa using hTy)
    have hk := norm_sumKer_add_one_le_of_re_half (k := 0)
      (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hF hk
    rw [norm_mul, hyabs] at *
    calc _ ≤ K * (Real.exp (1 / 2) * Real.exp ((π + 1 / 10) * y)) *
          Real.exp (-(2 * π * y)) := by gcongr
      _ = K * Real.exp (1 / 2) * Real.exp (-((π - 1 / 10) * y)) := by
          rw [mul_assoc K, mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          nlinarith [hy.1, Real.pi_gt_three]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg
      (fun y ↦ Real.exp y), integral_exp, neg_zero, Real.exp_zero]
    have := Real.exp_pos (-η)
    nlinarith [mul_pos hK (Real.exp_pos (1 / 2))]

omit hα in
/-- The tail `j ≥ J` with `TJ ≥ 2`. -/
lemma z10_tail (hK : 0 < K) {J : ℕ} (hJ : 2 ≤ (m : ℝ) ^ 2 * t * J) :
    ‖∑' j : ℕ, z10_F m ζ t z α ((j + J : ℕ) : ℂ)‖ ≤ K / (1 - Real.exp (-(1 / 4))) := by
  have hr0 : 0 ≤ Real.exp (-(1 / 4)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left K
  rw [← div_eq_mul_inv] at hg
  refine tsum_of_norm_bounded hg fun j ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : 2 ≤ (m : ℝ) ^ 2 * t * ((j + J : ℕ) : ℝ) := by
    push_cast; nlinarith [mul_nonneg hT.le hj]
  have h := z10_pw_real hb ht ht1 hT hz (α := α) hK hx
  rw [Complex.ofReal_natCast] at h
  refine h.trans ?_
  gcongr K * ?_
  rw [← Real.exp_nat_mul]
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]

end pw

/-- The block `j = 0`. -/
lemma z10_norm_F0 {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : ζ ^ m = 1) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (hz : ‖z‖ = 1) (α : ℝ) : ‖z10_F m ζ t z α ((0 : ℕ) : ℂ)‖ ≤ m * 2 ^ m := by
  have hq := (z8_norm_q hodd.pos hζ ht).le
  rw [z10_F, Nat.cast_zero, mul_zero, Complex.exp_zero, one_mul]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ r ∈ range m, ‖z ^ r * z8_f m ζ t r ((0 : ℕ) : ℂ)‖ ≤ 2 ^ m := fun r hr ↦ by
    have hr' := mem_range.1 hr
    rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    rw [z8_f_nat hodd hζ ht hr' 0, zero_mul, zero_add, norm_mul, norm_pow]
    calc ‖ζ * cexp (-(t : ℂ))‖ ^ (r * (r + 1) / 2) * ‖pochN (ζ * cexp (-(t : ℂ))) r‖ ≤
          1 * 2 ^ r := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg _) hq
          · exact z8_norm_pochN hq r
      _ ≤ 2 ^ m := by rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) hr'.le
  rw [Nat.cast_zero] at this
  refine (sum_le_sum this).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]

lemma z10_norm8 (a b c d e f g h : ℂ) :
    ‖a + b + c - d + I * e - I * f - I * g + I * h‖ ≤
      ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := by
  have h1 := norm_add_le (a + b + c - d + I * e - I * f - I * g) (I * h)
  have h2 := norm_sub_le (a + b + c - d + I * e - I * f) (I * g)
  have h3 := norm_sub_le (a + b + c - d + I * e) (I * f)
  have h4 := norm_add_le (a + b + c - d) (I * e)
  have h5 := norm_sub_le (a + b + c) d
  have h6 := norm_add_le (a + b) c
  have h7 := norm_add_le a b
  simp only [norm_mul, norm_I, one_mul] at *
  linarith

lemma z10_norm_main (H V e1 e2 e3 e4 e5 e6 f0 tl : ℂ) :
    ‖H + V + (e1 - e2 + I * e3 - I * e4 - I * e5 + I * e6) + f0 + tl - (H + V)‖ ≤
      ‖f0‖ + ‖tl‖ + ‖e1‖ + ‖e2‖ + ‖e3‖ + ‖e4‖ + ‖e5‖ + ‖e6‖ := by
  rw [show H + V + (e1 - e2 + I * e3 - I * e4 - I * e5 + I * e6) + f0 + tl - (H + V) =
    f0 + tl + e1 - e2 + I * e3 - I * e4 - I * e5 + I * e6 by ring]
  exact z10_norm8 _ _ _ _ _ _ _ _

/-- **The decomposition.** For `|α| ≤ ½`, `z^m = e^{2πiα}`, `|c| ≤ 3`, `T = m²t`,
`J = ⌈7/T⌉`: `F(z; q) = ∫_{1/2}^{J+1/2} F_z(x + ic/T) dx + i∫_0^{c/T} F_z(½ + iy) dy + O(1)`,
uniformly in `z`, `α`, `c`. -/
theorem z10_main {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C t₀, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, |α| ≤ 1 / 2 →
      z ^ m = cexp (2 * π * I * α) → ∀ c : ℝ, |c| ≤ 3 →
      ‖Fz z (ζ * cexp (-(t : ℂ))) -
        ((∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2),
          z10_F m ζ t z α (x + ((c / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) +
          I * ∫ y : ℝ in (0 : ℝ)..(c / ((m : ℝ) ^ 2 * t)),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I))‖ ≤ C := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_F hodd hζ
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  refine ⟨m * 2 ^ m + K / (1 - Real.exp (-(1 / 4))) + 160 * K + 160 * K + 3 / 2 * K +
    K * Real.exp (1 / 2) + K * Real.exp (1 / 2) + 3 / 2 * K, min t₁ (1 / (2 * (m : ℝ) ^ 2)),
    lt_min ht₁ (by positivity), fun t ht htt z hz α hα hzm c hc ↦ ?_⟩
  have ht1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  set T := (m : ℝ) ^ 2 * t with hTd
  have hT : 0 < T := by positivity
  have hT2 : T ≤ 1 / 2 := by
    have := htt.trans (min_le_right _ _)
    rw [hTd]; rw [le_div_iff₀ (by positivity)] at this; linarith
  set η := 1 / (10 * T) with hηd
  have hη : T * η = 1 / 10 := by rw [hηd]; field_simp
  have hη0 : 0 < η := by positivity
  set J := ⌈7 / T⌉₊ with hJd
  have hJ7 : 7 ≤ T * J := by
    have := Nat.le_ceil (7 / T); rw [← hJd, div_le_iff₀ hT] at this; linarith
  have hJ8 : T * J ≤ 8 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 7 / T by positivity)
    rw [← hJd] at this
    have h2 : T * J < T * (7 / T + 1) := mul_lt_mul_of_pos_left this hT
    rw [mul_add, mul_div_cancel₀ _ hT.ne', mul_one] at h2
    linarith
  set h := c / T with hhd
  have hTh : T * h = c := by rw [hhd]; field_simp
  have hhM : |h| ≤ 3 / T := by
    rw [hhd, abs_div, abs_of_pos hT]; gcongr
  have hηM : η ≤ 3 / T := by
    rw [hηd, div_le_div_iff₀ (by positivity) hT]; nlinarith
  -- the sum over the blocks
  have hs := z10_hasSum_blocks hodd hζ.pow_eq_one ht hz hzm
  have e0 := (hs.summable.sum_add_tsum_nat_add (J + 1)).symm
  rw [hs.tsum_eq, sum_range_succ'] at e0
  have hsum := sum_eq_shifted_contour (z8_isOpen_Om m)
    (z10_differentiableOn_F hm hζ.pow_eq_one ht z α) hη0 J hηM hhM
    (fun x hx _ _ ↦ by
      change -(1 / (2 * (m : ℝ))) < x.re
      have : 0 < 1 / (2 * (m : ℝ)) := by positivity
      linarith)
  have e1 : ∑ j ∈ range J, z10_F m ζ t z α ((j + 1 : ℕ) : ℂ) =
      ∑ j ∈ range J, z10_F m ζ t z α ((j : ℂ) + 1) := by
    push_cast; rfl
  rw [e1, hsum] at e0
  rw [e0]
  set b : ℝ := (J : ℝ) + 1 / 2 with hbd
  have hb7 : 7 ≤ T * b := by rw [hbd]; nlinarith
  -- the pieces
  have b0 := z10_norm_F0 hodd hζ.pow_eq_one ht hz α
  have bt := z10_tail hb ht ht1 hT hz (α := α) hK (J := J + 1) (by push_cast; nlinarith)
  have b1 := z10_E1 hb ht ht1 hT hz hα hK hη hT2 hJ8
  have b2 := z10_E2 hb ht ht1 hT hz hα hK hη hT2 hJ8
  have b3 := z10_E_right hb ht ht1 hT hz hα hK hb7 (y₀ := -η) (y₁ := η)
    (by rw [mul_neg, abs_neg, hη]; norm_num) (by rw [hη]; norm_num) (g := sumKer)
    (fun y ↦ norm_sumKer_le_one_of_re_half (k := J) (x := (b : ℂ) + (y : ℂ) * I)
      (by simp [hbd]))
  have b4 := z10_E4 hb ht ht1 hT hz hα hK hη
  have b5 := z10_E5 hb ht ht1 hT hz hα hK hη
  have b6 := z10_E_right hb ht ht1 hT hz hα hK hb7 (y₀ := h) (y₁ := η)
    (by rw [hTh]; exact hc) (by rw [hη]; norm_num) (g := fun _ ↦ 1) (fun y ↦ by simp)
  simp only [mul_one] at b6
  rw [← hbd] at b1 b2
  refine (z10_norm_main _ _ _ _ _ _ _ _ _ _).trans ?_
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add b0 bt) b1) b2) b3) b4) b5) b6

end MockTheta.Z10
