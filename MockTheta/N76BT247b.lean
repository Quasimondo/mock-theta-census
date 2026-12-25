module

public import MockTheta.Z10Thm241a
import Mathlib.Tactic

/-!
# v236 Theorem 247: the decomposition with `O(t)` error

A sharpening of `MockTheta.Z10.z10_main`: the two vertical pieces on `Re x = ½` with the
kernels (`|Im x| ≤ η = 1/(10T)`) and the block `F_z(0)` are kept, and all other boundary pieces
and the tail are `O(T)`, `T = m²t`:
`F(z; q) = H + iV + F_z(0) − iE₄ − iE₅ + O(T)` (`n76_dec`).
-/

@[expose] public section

open Complex Finset Set Filter Topology MeasureTheory intervalIntegral
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 MockTheta.Z10 QSeries.Analytic

/-- The kernel ratio: `e^{(π²/60 + 3/400 + π/10)/T}/(e^{2πη} − 1) ≤ 800T²` for `Tη = 1/10`,
`T ≤ ½`. -/
lemma n76_kernel_ratio {T η : ℝ} (hT : 0 < T) (hη : T * η = 1 / 10) (hT2 : T ≤ 1 / 2) :
    Real.exp ((π ^ 2 / 60 + 3 / 400 + π / 10) / T) *
      (1 / (Real.exp (2 * π * η) - 1)) ≤ 800 * T ^ 2 := by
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
    _ ≤ 2 * (4 / ((1 / 10) / T) ^ 2) := by gcongr; exact z10_exp_neg_le_sq (by positivity)
    _ = 800 * T ^ 2 := by field_simp; ring

section pw

variable {m : ℕ} {ζ : ℂ} {K t₁ : ℝ} (hb : z10_HB m ζ K t₁) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ t₁)
  (hT : 0 < (m : ℝ) ^ 2 * t) {z : ℂ} (hz : ‖z‖ = 1) {α : ℝ} (hα : |α| ≤ 1 / 2)
include hb ht ht1 hT hz hα

/-- The bottom side `Im x = −η`: `O(T)`. -/
lemma n76_E1 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10)
    (hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2) {J : ℕ} (hJ : (m : ℝ) ^ 2 * t * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), z10_F m ζ t z α (x + (-η : ℝ) * I) *
      sumKer (x + (-η : ℝ) * I)‖ ≤ 6400 * K * ((m : ℝ) ^ 2 * t) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K * (800 * ((m : ℝ) ^ 2 * t) ^ 2)) ?_).trans ?_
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
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (n76_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    have : K * (800 * ((m : ℝ) ^ 2 * t) ^ 2) * J =
        800 * K * ((m : ℝ) ^ 2 * t) * ((m : ℝ) ^ 2 * t * J) := by ring
    rw [this]
    have h0 : 0 ≤ 800 * K * ((m : ℝ) ^ 2 * t) := by positivity
    nlinarith

/-- The top side `Im x = η` with the kernel `K + 1`: `O(T)`. -/
lemma n76_E2 (hK : 0 < K) {η : ℝ} (hη : (m : ℝ) ^ 2 * t * η = 1 / 10)
    (hT2 : (m : ℝ) ^ 2 * t ≤ 1 / 2) {J : ℕ} (hJ : (m : ℝ) ^ 2 * t * J ≤ 8) :
    ‖∫ x : ℝ in (1 / 2)..(J + 1 / 2), z10_F m ζ t z α (x + η * I) *
      (sumKer (x + η * I) + 1)‖ ≤ 6400 * K * ((m : ℝ) ^ 2 * t) := by
  have hη0 : 0 < η := by
    by_contra h; replace h := not_lt.1 h; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := K * (800 * ((m : ℝ) ^ 2 * t) ^ 2)) ?_).trans ?_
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
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (n76_kernel_ratio hT hη hT2) hK.le
  · rw [show (J : ℝ) + 1 / 2 - 1 / 2 = J by ring, abs_of_nonneg (Nat.cast_nonneg J)]
    have : K * (800 * ((m : ℝ) ^ 2 * t) ^ 2) * J =
        800 * K * ((m : ℝ) ^ 2 * t) * ((m : ℝ) ^ 2 * t * J) := by ring
    rw [this]
    have h0 : 0 ≤ 800 * K * ((m : ℝ) ^ 2 * t) := by positivity
    nlinarith

/-- The right side, `Re x = b`, `Tb ≥ 7`, between heights `y₀`, `y₁` with `|Ty| ≤ 3`, against a
kernel of size `≤ 1`: `O(T)`. -/
lemma n76_E_right (hK : 0 < K) {b : ℝ} (hb7 : 7 ≤ (m : ℝ) ^ 2 * t * b) {y₀ y₁ : ℝ}
    (hy₀ : |(m : ℝ) ^ 2 * t * y₀| ≤ 3) (hy₁ : |(m : ℝ) ^ 2 * t * y₁| ≤ 3) {g : ℂ → ℂ}
    (hg : ∀ y : ℝ, ‖g ((b : ℂ) + (y : ℂ) * I)‖ ≤ 1) :
    ‖∫ y : ℝ in y₀..y₁, z10_F m ζ t z α ((b : ℂ) + y * I) * g ((b : ℂ) + y * I)‖ ≤
      3 / 2 * K * ((m : ℝ) ^ 2 * t) := by
  set T := (m : ℝ) ^ 2 * t
  have hl : |y₁ - y₀| ≤ 6 / T := by
    rw [abs_mul, abs_of_pos hT] at hy₀ hy₁
    have := abs_sub y₁ y₀
    rw [le_div_iff₀ hT]; nlinarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K * (T ^ 2 / 4)) ?_).trans ?_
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
      _ ≤ _ := by
          rw [mul_one]; gcongr
          calc Real.exp (-(4 / T)) ≤ 4 / (4 / T) ^ 2 := z10_exp_neg_le_sq (by positivity)
            _ = T ^ 2 / 4 := by field_simp
  · calc K * (T ^ 2 / 4) * |y₁ - y₀| ≤ K * (T ^ 2 / 4) * (6 / T) := by gcongr
      _ = 3 / 2 * K * T := by field_simp; ring

omit hα in
/-- The tail `j ≥ J` with `TJ ≥ 2`. -/
lemma n76_tail (hK : 0 < K) {J : ℕ} (hJ : 2 ≤ (m : ℝ) ^ 2 * t * J) :
    ‖∑' j : ℕ, z10_F m ζ t z α ((j + J : ℕ) : ℂ)‖ ≤
      K * Real.exp (-(J / 4 : ℝ)) / (1 - Real.exp (-(1 / 4))) := by
  have hr0 : 0 ≤ Real.exp (-(1 / 4)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (K * Real.exp (-(J / 4 : ℝ)))
  rw [← div_eq_mul_inv] at hg
  refine tsum_of_norm_bounded hg fun j ↦ ?_
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hx : 2 ≤ (m : ℝ) ^ 2 * t * ((j + J : ℕ) : ℝ) := by
    push_cast; nlinarith [mul_nonneg hT.le hj]
  have h := z10_pw_real hb ht ht1 hT hz (α := α) hK hx
  rw [Complex.ofReal_natCast] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  push_cast; ring

end pw

lemma n76_norm_dec (H V e1 e2 e3 e4 e5 e6 f0 tl : ℂ) :
    ‖H + I * V + (e1 - e2 + I * e3 - I * e4 - I * e5 + I * e6) + f0 + tl -
        (H + I * V + f0 - I * e4 - I * e5)‖ ≤ ‖tl‖ + ‖e1‖ + ‖e2‖ + ‖e3‖ + ‖e6‖ := by
  rw [show H + I * V + (e1 - e2 + I * e3 - I * e4 - I * e5 + I * e6) + f0 + tl -
      (H + I * V + f0 - I * e4 - I * e5) = tl + e1 - e2 + I * e3 + I * e6 by ring]
  have h1 := norm_add_le (tl + e1 - e2 + I * e3) (I * e6)
  have h2 := norm_add_le (tl + e1 - e2) (I * e3)
  have h3 := norm_sub_le (tl + e1) e2
  have h4 := norm_add_le tl e1
  simp only [norm_mul, norm_I, one_mul] at *
  linarith

/-- **The decomposition with `O(T)` error.** For `|α| ≤ ½`, `z^m = e^{2πiα}`, `|c| ≤ 3`,
`T = m²t`, `η = 1/(10T)`, `J = ⌈7/T⌉`:
`F(z; q) = ∫_{1/2}^{J+1/2} F_z(x + ic/T) dx + i∫_0^{c/T} F_z(½ + iy) dy + F_z(0)
  − i∫_{−η}^0 F_z(½ + iy)K dy − i∫_0^η F_z(½ + iy)(K + 1) dy + O(T)`, uniformly. -/
theorem n76_dec {m : ℕ} (hodd : Odd m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    ∃ C t₀, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ z : ℂ, ‖z‖ = 1 → ∀ α : ℝ, |α| ≤ 1 / 2 →
      z ^ m = cexp (2 * π * I * α) → ∀ c : ℝ, |c| ≤ 3 →
      ‖Fz z (ζ * cexp (-(t : ℂ))) -
        ((∫ x : ℝ in (1 / 2)..(⌈7 / ((m : ℝ) ^ 2 * t)⌉₊ + 1 / 2),
          z10_F m ζ t z α (x + ((c / ((m : ℝ) ^ 2 * t) : ℝ) : ℂ) * I)) +
          I * (∫ y : ℝ in (0 : ℝ)..(c / ((m : ℝ) ^ 2 * t)),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I)) +
          z10_F m ζ t z α ((0 : ℕ) : ℂ) -
          I * (∫ y : ℝ in (-(1 / (10 * ((m : ℝ) ^ 2 * t))))..0,
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) * sumKer (((1 / 2 : ℝ) : ℂ) + y * I)) -
          I * (∫ y : ℝ in (0 : ℝ)..(1 / (10 * ((m : ℝ) ^ 2 * t))),
            z10_F m ζ t z α (((1 / 2 : ℝ) : ℂ) + y * I) *
              (sumKer (((1 / 2 : ℝ) : ℂ) + y * I) + 1)))‖ ≤ C * ((m : ℝ) ^ 2 * t) := by
  obtain ⟨K, t₁, hK, ht₁, hb⟩ := z10_bound_F hodd hζ
  have hm := hodd.pos
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  set Ct := K / (1 - Real.exp (-(1 / 4))) with hCt
  have hCt0 : 0 < Ct := by
    have : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rw [hCt]; exact div_pos hK (by linarith)
  refine ⟨Ct + 6400 * K + 6400 * K + 3 / 2 * K + 3 / 2 * K, min t₁ (1 / (2 * (m : ℝ) ^ 2)),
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
  have bt := n76_tail hb ht ht1 hT hz (α := α) hK (J := J + 1) (by push_cast; nlinarith)
  have bt' : K * Real.exp (-(((J + 1 : ℕ) : ℝ) / 4)) / (1 - Real.exp (-(1 / 4))) ≤ Ct * T := by
    rw [show K * Real.exp (-(((J + 1 : ℕ) : ℝ) / 4)) / (1 - Real.exp (-(1 / 4))) =
      Ct * Real.exp (-(((J + 1 : ℕ) : ℝ) / 4)) by rw [hCt]; ring]
    refine mul_le_mul_of_nonneg_left ?_ hCt0.le
    have hJ1 : 7 / (4 * T) ≤ ((J + 1 : ℕ) : ℝ) / 4 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    calc Real.exp (-(((J + 1 : ℕ) : ℝ) / 4)) ≤ Real.exp (-(7 / (4 * T))) := by gcongr
      _ ≤ 4 / (7 / (4 * T)) ^ 2 := z10_exp_neg_le_sq (by positivity)
      _ = 64 / 49 * T * T := by field_simp; ring
      _ ≤ T := by nlinarith
  have b1 := n76_E1 hb ht ht1 hT hz hα hK hη hT2 hJ8
  have b2 := n76_E2 hb ht ht1 hT hz hα hK hη hT2 hJ8
  have b3 := n76_E_right hb ht ht1 hT hz hα hK hb7 (y₀ := -η) (y₁ := η)
    (by rw [mul_neg, abs_neg, hη]; norm_num) (by rw [hη]; norm_num) (g := sumKer)
    (fun y ↦ norm_sumKer_le_one_of_re_half (k := J) (x := (b : ℂ) + (y : ℂ) * I)
      (by simp [hbd]))
  have b6 := n76_E_right hb ht ht1 hT hz hα hK hb7 (y₀ := h) (y₁ := η)
    (by rw [hTh]; exact hc) (by rw [hη]; norm_num) (g := fun _ ↦ 1) (fun y ↦ by simp)
  simp only [mul_one] at b6
  rw [← hbd] at b1 b2
  refine (n76_norm_dec _ _ _ _ _ _ _ _ _ _).trans ?_
  have := add_le_add (add_le_add (add_le_add (add_le_add (bt.trans bt') b1) b2) b3) b6
  refine this.trans (le_of_eq ?_)
  ring

end MockTheta.N76
