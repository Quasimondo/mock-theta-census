module

public import MockTheta.Z10Dec
import Mathlib.Tactic

/-!
# v237 Theorem 249: a sum over the integers as an integral plus `O(1)`, for a general summand

The decomposition `z10_main` of `MockTheta/Z10Dec.lean` (in place of the summation formula,
Lemma P301 of v231) at height `0`, for an arbitrary function `G` holomorphic on
`Re x > −1/(2m)` with the bound of Lemma P300 (b) of v231 at `α = 0`,
`|G(x)| ≤ K e^{(U(s) + 2Y²)/T}` for `Tx = s + iY`, `s ≥ 0`, `|Y| ≤ 1/10` (`n9_HB`):
`Σ_{j≥0} G(j) = ∫_{1/2}^{J+1/2} G(x) dx + O(K)`, `J = ⌈7/T⌉` (`n9_sum_main`). The proofs are
those of `z10_pw_*`, `z10_E*`, `z10_tail` with `F_z` replaced by `G`.
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N9

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- The bound `|G(x)| ≤ K e^{(U(s) + 2Y²)/T}`, `Tx = s + iY`, `s ≥ 0`, `|Y| ≤ 1/10`. -/
def n9_HB (T K : ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ x : ℂ, 0 ≤ x.re → |T * x.im| ≤ 1 / 10 →
    ‖G x‖ ≤ K * Real.exp (((z8_U ((T * x.re : ℝ) : ℂ)).re + 2 * (T * x.im) ^ 2) / T)

section pw

variable {T K : ℝ} {G : ℂ → ℂ} (hb : n9_HB T K G) (hT : 0 < T) (hK : 0 < K)
include hb hT hK

/-- Near the real axis: `|G(x)| ≤ K e^{(π²/60 + 3/400 + π/10)/T}`. -/
lemma n9_pw_near {x : ℂ} (hx : 0 ≤ x.re) (hxi : |T * x.im| ≤ 1 / 10) :
    ‖G x‖ ≤ K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T) := by
  refine (hb x hx hxi).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right ?_ hT.le)) hK.le)
  set Y := T * x.im
  have h1 := z10_U_real_le (T * x.re)
  have h3 : Y ^ 2 ≤ 1 / 100 := by
    rw [← sq_abs]; nlinarith [abs_nonneg Y]
  have := Real.pi_gt_three
  nlinarith

/-- Far to the right: `|G(x)| ≤ K e^{−4/T}` for `T Re x ≥ 7`. -/
lemma n9_pw_far {x : ℂ} (hx : 7 ≤ T * x.re) (hxi : |T * x.im| ≤ 1 / 10) :
    ‖G x‖ ≤ K * Real.exp (-(4 / T)) := by
  have hx0 : 0 ≤ x.re := by
    by_contra h; replace h := not_le.1 h
    have : T * x.re < 0 := mul_neg_of_pos_of_neg hT h
    linarith
  refine (hb x hx0 hxi).trans ?_
  gcongr
  rw [div_le_iff₀ hT, neg_mul, div_mul_cancel₀ _ hT.ne']
  set Y := T * x.im
  set s := T * x.re
  have h1 := z8_re_U_real_le s
  have hX := z8_Xs_bounds
  have h3 : Y ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg Y]
  have h4 : 13 / 2 ≤ s - z8_Xs := by linarith
  have h5 : (13 / 2 : ℝ) ^ 2 ≤ (s - z8_Xs) ^ 2 := by gcongr
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith

/-- On the left side `Re x = ½`: `|G(x)| ≤ K e^{1/2}e^{|Im x|/5}`. -/
lemma n9_pw_left {x : ℂ} (hx : x.re = 1 / 2) (hxi : |T * x.im| ≤ 1 / 10) :
    ‖G x‖ ≤ K * (Real.exp (1 / 2) * Real.exp (1 / 5 * |x.im|)) := by
  refine (hb x (by rw [hx]; norm_num) hxi).trans ?_
  rw [← Real.exp_add]
  gcongr
  rw [div_le_iff₀ hT, hx]
  have h1 := z10_U_le_self (s := T * (1 / 2)) (by positivity)
  have h3 : |T * x.im| = T * |x.im| := by rw [abs_mul, abs_of_pos hT]
  rw [h3] at hxi
  have h4 : (T * x.im) ^ 2 ≤ T * |x.im| * (1 / 10) := by
    rw [← sq_abs, h3, sq]; gcongr
  nlinarith [abs_nonneg x.im]

/-- On the real axis: `|G(x)| ≤ K e^{−x/4}` for `Tx ≥ 2`. -/
lemma n9_pw_real {x : ℝ} (hx : 2 ≤ T * x) : ‖G x‖ ≤ K * Real.exp (-(x / 4)) := by
  have hx0 : 0 ≤ x := by
    by_contra h; replace h := not_le.1 h
    have : T * x < 0 := mul_neg_of_pos_of_neg hT h
    linarith
  refine (hb x (by simpa using hx0) (by simp)).trans ?_
  gcongr
  simp only [ofReal_re, ofReal_im, mul_zero, zero_pow two_ne_zero, add_zero]
  rw [div_le_iff₀ hT]
  set s := T * x
  have h1 := z8_re_U_real_le s
  have hX := z8_Xs_bounds
  have h4 : 3 / 2 ≤ s - z8_Xs := by linarith
  have := Real.pi_lt_d2
  have e : -(x / 4) * T = -(s / 4) := by simp only [s]; ring
  rw [e]
  have hπ2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
  have hd : 3 / 2 * (s - z8_Xs) ≤ (s - z8_Xs) ^ 2 := by nlinarith
  linarith

/-- The bottom side `Im x = −η`. -/
lemma n9_E1 {η : ℝ} (hη : T * η = 1 / 10) (hT2 : T ≤ 1 / 2) {J : ℕ} (hJ : T * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), G (x + (-η : ℝ) * I) *
      sumKer (x + (-η : ℝ) * I)‖ ≤ 160 * K := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (20 * T)) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
    rw [norm_mul]
    have hF := n9_pw_near hb hT hK (x := (x : ℂ) + ((-η : ℝ) : ℂ) * I)
      (by simp; linarith [hx.1]) (by
        rw [show ((x : ℂ) + ((-η : ℝ) : ℂ) * I).im = -η by simp, mul_neg, abs_neg,
          abs_of_pos (by positivity)]
        linarith)
    have hk := norm_sumKer_le_of_im_neg (x := (x : ℂ) + ((-η : ℝ) : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, mul_neg, neg_neg] at hk
    calc _ ≤ (K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T)) *
          (1 / (Real.exp (2 * π * η) - 1)) := by gcongr
      _ ≤ _ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (z10_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    nlinarith

/-- The top side `Im x = η` with the kernel `K + 1`. -/
lemma n9_E2 {η : ℝ} (hη : T * η = 1 / 10) (hT2 : T ≤ 1 / 2) {J : ℕ} (hJ : T * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), G (x + η * I) * (sumKer (x + η * I) + 1)‖ ≤
      160 * K := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (20 * T)) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])] at hx
    rw [norm_mul]
    have hF := n9_pw_near hb hT hK (x := (x : ℂ) + (η : ℂ) * I)
      (by simp; linarith [hx.1]) (by
        rw [show ((x : ℂ) + (η : ℂ) * I).im = η by simp, abs_of_pos (by positivity)]
        linarith)
    have hk := norm_sumKer_add_one_le_of_im_pos (x := (x : ℂ) + (η : ℂ) * I) (by simpa using hη0)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hk
    calc _ ≤ (K * Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T)) *
          (1 / (Real.exp (2 * π * η) - 1)) := by gcongr
      _ ≤ _ := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (z10_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    nlinarith

/-- The right side, `Re x = b`, `Tb ≥ 7`, between heights `y₀`, `y₁` with `|Ty| ≤ 1/10`, against
a kernel of size `≤ 1`. -/
lemma n9_E_right {b : ℝ} (hb7 : 7 ≤ T * b) {y₀ y₁ : ℝ}
    (hy₀ : |T * y₀| ≤ 1 / 10) (hy₁ : |T * y₁| ≤ 1 / 10) {g : ℂ → ℂ}
    (hg : ∀ y : ℝ, ‖g ((b : ℂ) + (y : ℂ) * I)‖ ≤ 1) :
    ‖∫ y : ℝ in y₀..y₁, G ((b : ℂ) + y * I) * g ((b : ℂ) + y * I)‖ ≤ K := by
  have hl : |y₁ - y₀| ≤ 1 / T := by
    rw [abs_mul, abs_of_pos hT] at hy₀ hy₁
    have := abs_sub y₁ y₀
    rw [le_div_iff₀ hT]; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (T / 4)) ?_).trans ?_
  · intro y hy
    have hy' : |T * y| ≤ 1 / 10 := by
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
    have hF := n9_pw_far hb hT hK (x := (b : ℂ) + (y : ℂ) * I)
      (by rw [show ((b : ℂ) + (y : ℂ) * I).re = b by simp]; exact hb7)
      (by rw [show ((b : ℂ) + (y : ℂ) * I).im = y by simp]; exact hy')
    calc _ ≤ K * Real.exp (-(4 / T)) * 1 := by gcongr; exact hg y
      _ ≤ _ := by rw [mul_one]; gcongr; exact z10_exp_neg_div_le (by norm_num) hT
  · calc K * (T / 4) * |y₁ - y₀| ≤ K * (T / 4) * (1 / T) := by gcongr
      _ ≤ K := by
          rw [show K * (T / 4) * (1 / T) = K / 4 by field_simp]
          linarith

/-- The left side below the axis, `Re x = ½`, `−η ≤ y ≤ 0`. -/
lemma n9_E4 {η : ℝ} (hη : T * η = 1 / 10) :
    ‖∫ y : ℝ in (-η)..0, G (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ K * Real.exp (1 / 2) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦
    K * Real.exp (1 / 2) * Real.exp y)
    (by linarith) (Eventually.of_forall fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · have hyabs : |y| = -y := abs_of_nonpos hy.2
    have hTy : |T * y| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hT, hyabs]; nlinarith [hy.1]
    have hF := n9_pw_left hb hT hK (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp) (by simpa using hTy)
    have hk := norm_sumKer_le_of_re_half (k := 0) (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hF hk
    rw [norm_mul, hyabs] at *
    calc _ ≤ K * (Real.exp (1 / 2) * Real.exp (1 / 5 * -y)) * Real.exp (2 * π * y) := by
          gcongr
      _ = K * Real.exp (1 / 2) * Real.exp ((2 * π - 1 / 5) * y) := by
          rw [mul_assoc K, mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          nlinarith [hy.2, Real.pi_gt_three]
  · rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero]
    have := Real.exp_pos (-η)
    nlinarith [mul_pos hK (Real.exp_pos (1 / 2))]

/-- The left side above the axis with the kernel `K + 1`, `0 ≤ y ≤ η`. -/
lemma n9_E5 {η : ℝ} (hη : T * η = 1 / 10) :
    ‖∫ y : ℝ in (0 : ℝ)..η, G (((1 / 2 : ℝ) : ℂ) + y * I) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)‖ ≤ K * Real.exp (1 / 2) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun y ↦
    K * Real.exp (1 / 2) * Real.exp (-y))
    hη0.le (Eventually.of_forall fun y hy ↦ ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans ?_
  · have hyabs : |y| = y := abs_of_pos hy.1
    have hTy : |T * y| ≤ 1 / 10 := by
      rw [abs_mul, abs_of_pos hT, hyabs]; nlinarith [hy.2]
    have hF := n9_pw_left hb hT hK (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      (by simp) (by simpa using hTy)
    have hk := norm_sumKer_add_one_le_of_re_half (k := 0)
      (x := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) (by simp)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hF hk
    rw [norm_mul, hyabs] at *
    calc _ ≤ K * (Real.exp (1 / 2) * Real.exp (1 / 5 * y)) *
          Real.exp (-(2 * π * y)) := by gcongr
      _ = K * Real.exp (1 / 2) * Real.exp (-((2 * π - 1 / 5) * y)) := by
          rw [mul_assoc K, mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
          gcongr
          nlinarith [hy.1, Real.pi_gt_three]
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg
      (fun y ↦ Real.exp y), integral_exp, neg_zero, Real.exp_zero]
    have := Real.exp_pos (-η)
    nlinarith [mul_pos hK (Real.exp_pos (1 / 2))]

/-- The tail `j ≥ J` with `TJ ≥ 2`. -/
lemma n9_tail {J : ℕ} (hJ : 2 ≤ T * J) :
    ‖∑' j : ℕ, G ((j + J : ℕ) : ℂ)‖ ≤ K / (1 - Real.exp (-(1 / 4))) := by
  have hr0 : 0 ≤ Real.exp (-(1 / 4)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left K
  rw [← div_eq_mul_inv] at hg
  refine tsum_of_norm_bounded hg fun j ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : 2 ≤ T * ((j + J : ℕ) : ℝ) := by
    push_cast; nlinarith [mul_nonneg hT.le hj]
  have h := n9_pw_real hb hT hK hx
  rw [Complex.ofReal_natCast] at h
  refine h.trans ?_
  gcongr K * ?_
  rw [← Real.exp_nat_mul]
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]

omit hT hK in
/-- The term `j = 0`: `|G(0)| ≤ K`. -/
lemma n9_norm_G0 : ‖G ((0 : ℕ) : ℂ)‖ ≤ K := by
  have h := hb 0 (by simp) (by simp)
  simpa [z8_U_zero] using h

end pw

/-- **The decomposition.** For `G` holomorphic on `Re x > −1/(2m)` with the bound `n9_HB`,
`0 < T ≤ ½`, `J = ⌈7/T⌉`: `Σ_{j≥0} G(j) = ∫_{1/2}^{J+1/2} G(x) dx + O(K)`. -/
theorem n9_sum_main {m : ℕ} (hm : 0 < m) {T K : ℝ} (hT : 0 < T) (hT2 : T ≤ 1 / 2)
    (hK : 0 < K) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (z8_Om m)) (hb : n9_HB T K G) {S : ℂ}
    (hs : HasSum (fun j : ℕ ↦ G j) S) :
    ‖S - ∫ x : ℝ in (1 / 2)..(⌈7 / T⌉₊ + 1 / 2), G x‖ ≤
      (1 + 1 / (1 - Real.exp (-(1 / 4))) + 160 + 160 + 1 + Real.exp (1 / 2) +
        Real.exp (1 / 2) + 1) * K := by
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
  -- the sum
  have e0 := (hs.summable.sum_add_tsum_nat_add (J + 1)).symm
  rw [hs.tsum_eq, sum_range_succ'] at e0
  have hsum := sum_eq_shifted_contour (z8_isOpen_Om m) hG hη0 J (h := 0) (M := η) le_rfl
    (by rw [abs_zero]; exact hη0.le)
    (fun x hx _ _ ↦ by
      change -(1 / (2 * (m : ℝ))) < x.re
      have : 0 < 1 / (2 * (m : ℝ)) := by positivity
      linarith)
  have e1 : ∑ j ∈ range J, G ((j + 1 : ℕ) : ℂ) = ∑ j ∈ range J, G ((j : ℂ) + 1) := by
    push_cast; rfl
  rw [e1, hsum] at e0
  simp only [ofReal_zero, zero_mul, add_zero, intervalIntegral.integral_same, mul_zero] at e0
  rw [e0]
  set b : ℝ := (J : ℝ) + 1 / 2 with hbd
  have hb7 : 7 ≤ T * b := by rw [hbd]; nlinarith
  have b0 := n9_norm_G0 hb
  have bt := n9_tail hb hT hK (J := J + 1) (by push_cast; nlinarith)
  have b1 := n9_E1 hb hT hK hη hT2 hJ8
  have b2 := n9_E2 hb hT hK hη hT2 hJ8
  have b3 := n9_E_right hb hT hK hb7 (y₀ := -η) (y₁ := η)
    (by rw [mul_neg, abs_neg, hη]; norm_num) (by rw [hη]; norm_num) (g := sumKer)
    (fun y ↦ norm_sumKer_le_one_of_re_half (k := J) (x := (b : ℂ) + (y : ℂ) * I)
      (by simp [hbd]))
  have b4 := n9_E4 hb hT hK hη
  have b5 := n9_E5 hb hT hK hη
  have b6 := n9_E_right hb hT hK hb7 (y₀ := 0) (y₁ := η)
    (by simp) (by rw [hη]; norm_num) (g := fun _ ↦ 1) (fun y ↦ by simp)
  simp only [mul_one] at b6
  rw [← hbd] at b1 b2
  have hmain := z10_norm_main (∫ x : ℝ in (1 / 2)..b, G x) 0
    (∫ x : ℝ in (1 / 2)..b, G (x + (-η : ℝ) * I) * sumKer (x + (-η : ℝ) * I))
    (∫ x : ℝ in (1 / 2)..b, G (x + η * I) * (sumKer (x + η * I) + 1))
    (∫ y : ℝ in (-η)..η, G ((b : ℂ) + y * I) * sumKer ((b : ℂ) + y * I))
    (∫ y : ℝ in (-η)..0, G (((1 / 2 : ℝ) : ℂ) + y * I) *
      sumKer (((1 / 2 : ℝ) : ℂ) + y * I))
    (∫ y : ℝ in (0 : ℝ)..η, G (((1 / 2 : ℝ) : ℂ) + y * I) *
      (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1))
    (∫ y : ℝ in (0 : ℝ)..η, G ((b : ℂ) + y * I))
    (G ((0 : ℕ) : ℂ)) (∑' j : ℕ, G ((j + (J + 1) : ℕ) : ℂ))
  simp only [add_zero] at hmain
  refine (le_of_eq_of_le ?_ hmain).trans ?_
  · congr 1
  · have := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add b0 bt) b1) b2) b3) b4) b5) b6
    refine this.trans_eq ?_
    ring

end MockTheta.N9
