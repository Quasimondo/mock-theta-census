module

public import MockTheta.N71Defs
public import MockTheta.N48FP245
public import MockTheta.N69FP275A
public import MockTheta.N49F
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Elementary facts (i), (ii) after Lemma P269 of v218: `f = f_i` on the real axis

`f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))` (`x₀ = −π/6`, `x̂ = x + π/2`, Lemma P245 (b) of
v211, here `N48.n48_fform`). The bounds behind the angles: `(√3/4)δ² ≤ V − Cl₂(π/3 − δ)` for
`0 ≤ δ ≤ π/3`, `V − Cl₂(π/3 − δ) < (3/4)δ²` for `0 < δ ≤ π/3 − 0.15`, and
`0 < V − Cl₂(π/3 + δ) ≤ (√3/4)δ²` for `0 < δ ≤ 1.08`. Instead of the integral formula of the
text, they come from `Cl₂″(x) = −½cot(x/2)`: a function with `g(0) = g′(0) = 0` and `g″ ≥ 0` is
`≥ 0` (`n71_c2_two_step`); for `π/3 − δ ≤ 2/3` the upper bound uses `Cl₂(a) ≥ a − a log a`
and the convexity of `V − a + a log a − (3/4)(π/3 − a)²`. Hence `π/6 ≤ arg f(x) < π/4` for
`x < x₀` and `0 < arg f(x) ≤ π/6` for `x > x₀` (`x` real in `G_i`). Fact (ii): the derivative
`(3/4)(x − x₀) + (i/2)log(2 sin(x̂/2))` of `f` along the real axis, `−f′` in the open first
quadrant for `−π/2 < x < x₀`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-! ### Two derivatives -/

/-- `g(0) = g′(0) = 0` and `g″ ≥ 0` on `(0, D)` give `g ≥ 0` on `[0, D]`. -/
lemma n71_c2_two_step {g g1 g2 : ℝ → ℝ} {D : ℝ}
    (hg : ∀ x ∈ Icc 0 D, HasDerivAt g (g1 x) x) (hg1 : ∀ x ∈ Icc 0 D, HasDerivAt g1 (g2 x) x)
    (h0 : g 0 = 0) (h1 : g1 0 = 0) (h2 : ∀ x ∈ Ioo 0 D, 0 ≤ g2 x) :
    ∀ x ∈ Icc 0 D, 0 ≤ g x := by
  intro x hx
  have hD : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hx.1.trans hx.2⟩
  have hm1 : MonotoneOn g1 (Icc 0 D) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun y hy ↦ (hg1 y hy).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun y hy ↦ (hg1 y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy; rw [(hg1 y (Ioo_subset_Icc_self hy)).deriv]; exact h2 y hy
  have hm : MonotoneOn g (Icc 0 D) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Icc]
    · exact fun y hy ↦ (hg y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · intro y hy; rw [(hg y (Ioo_subset_Icc_self hy)).deriv, ← h1]
      exact hm1 hD (Ioo_subset_Icc_self hy) hy.1.le
  have := hm hD hx hx.1; rwa [h0] at this

/-- `g(0) = g′(0) = 0` and `g″ > 0` on `(0, D)` give `g > 0` on `(0, D]`. -/
lemma n71_c2_two_step_strict {g g1 g2 : ℝ → ℝ} {D : ℝ}
    (hg : ∀ x ∈ Icc 0 D, HasDerivAt g (g1 x) x) (hg1 : ∀ x ∈ Icc 0 D, HasDerivAt g1 (g2 x) x)
    (h0 : g 0 = 0) (h1 : g1 0 = 0) (h2 : ∀ x ∈ Ioo 0 D, 0 < g2 x) :
    ∀ x ∈ Ioc 0 D, 0 < g x := by
  intro x hx
  have hD : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hx.1.le.trans hx.2⟩
  have hm1 : StrictMonoOn g1 (Icc 0 D) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 D)
      (fun y hy ↦ (hg1 y hy).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro y hy; rw [(hg1 y (Ioo_subset_Icc_self hy)).deriv]; exact h2 y hy
  have hm : StrictMonoOn g (Icc 0 D) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 D)
      (fun y hy ↦ (hg y hy).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro y hy; rw [(hg y (Ioo_subset_Icc_self hy)).deriv, ← h1]
    exact hm1 hD (Ioo_subset_Icc_self hy) hy.1
  have := hm hD (Ioc_subset_Icc_self hx) hx.1; rwa [h0] at this

lemma n71_c2_hd_lin (c s x : ℝ) : HasDerivAt (fun y : ℝ ↦ c + s * y) s x := by
  simpa using ((hasDerivAt_id x).const_mul s).const_add c

lemma n71_c2_hd_Cl2 (c s x : ℝ) (h0 : 0 < c + s * x) (h2 : c + s * x < 2 * π) :
    HasDerivAt (fun y ↦ Cl2 (c + s * y)) (-Real.log (2 * Real.sin ((c + s * x) / 2)) * s) x := by
  have := (hasDerivAt_Cl2 h0 h2).comp x (n71_c2_hd_lin c s x)
  exact this

lemma n71_c2_hd_log (c s x : ℝ) (h0 : 0 < c + s * x) (h2 : c + s * x < 2 * π) :
    HasDerivAt (fun y ↦ Real.log (2 * Real.sin ((c + s * y) / 2)))
      (Real.cos ((c + s * x) / 2) * s / (2 * Real.sin ((c + s * x) / 2))) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * Real.sin ((c + s * y) / 2)) (Real.cos ((c + s * x) / 2) * s)
      x := by
    have := (hasDerivAt_two_sin_half (c + s * x)).comp x (n71_c2_hd_lin c s x)
    exact this
  exact h1.log (two_sin_half_pos h0 h2).ne'

lemma n71_c2_hd_lin2 (k x : ℝ) : HasDerivAt (fun y : ℝ ↦ k * (2 * y)) (k * (2 * 1)) x :=
  ((hasDerivAt_id' x).const_mul 2).const_mul k

lemma n71_c2_hd_sq (k x : ℝ) : HasDerivAt (fun y : ℝ ↦ k * y ^ 2) (k * (2 * x)) x := by
  have := (hasDerivAt_pow 2 x).const_mul k
  refine this.congr_deriv ?_; push_cast; ring

/-! ### The bounds for `V − Cl₂` -/

/-- `(√3/4)δ² ≤ V − Cl₂(π/3 − δ)` for `0 ≤ δ ≤ π/3`. -/
theorem n71_c2_left_lower {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ π / 3) :
    √3 / 4 * δ ^ 2 ≤ V210.Vcl - Cl2 (π / 3 - δ) := by
  have hp := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  have hs : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; rw [sub_self, Cl2_zero, sub_zero]
    have := V210.Vcl_ge
    have h3 : (π / 3) ^ 2 ≤ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg 3]
  · have key := n71_c2_two_step (D := δ)
      (g := fun y ↦ V210.Vcl - Cl2 (π / 3 + (-1) * y) - √3 / 4 * y ^ 2)
      (g1 := fun y ↦ -(-Real.log (2 * Real.sin ((π / 3 + (-1) * y) / 2)) * (-1)) -
        √3 / 4 * (2 * y))
      (g2 := fun y ↦ -(-(Real.cos ((π / 3 + (-1) * y) / 2) * (-1) /
        (2 * Real.sin ((π / 3 + (-1) * y) / 2))) * (-1)) - √3 / 4 * (2 * 1)) ?_ ?_ ?_ ?_ ?_ δ
      ⟨h0, le_rfl⟩
    · rw [show π / 3 + (-1) * δ = π / 3 - δ by ring] at key; linarith
    · intro y hy
      exact ((n71_c2_hd_Cl2 (π / 3) (-1) y (by linarith [hy.2]) (by linarith [hy.1])).const_sub
        _).sub (n71_c2_hd_sq _ y)
    · intro y hy
      have := (n71_c2_hd_log (π / 3) (-1) y (by linarith [hy.2]) (by linarith [hy.1]))
      exact (this.neg.mul_const (-1)).neg.sub (n71_c2_hd_lin2 _ y)
    · simp [V210.Vcl_eq]
    · simp only [mul_zero, add_zero, mul_neg, mul_one, neg_neg]
      rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num
    · intro y hy
      set b := (π / 3 + (-1) * y) / 2
      have hb0 : 0 < b := by simp only [b]; linarith [hy.2]
      have hb1 : b ≤ π / 6 := by simp only [b]; linarith [hy.1]
      have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
      have hsb2 : Real.sin b ≤ 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hb1
      have hcb : √3 / 2 ≤ Real.cos b := by
        rw [← Real.cos_pi_div_six]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hb0.le (by linarith) hb1
      have : √3 / 2 ≤ Real.cos b / (2 * Real.sin b) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg 3]
      have e : -(-(Real.cos b * (-1) / (2 * Real.sin b)) * (-1)) =
          Real.cos b / (2 * Real.sin b) := by ring
      rw [e]; linarith

/-- `V − Cl₂(π/3 − δ) < (3/4)δ²` for `0 < δ ≤ π/3 − 2/3` (concavity). -/
lemma n71_c2_left_upper_a {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π / 3 - 2 / 3) :
    V210.Vcl - Cl2 (π / 3 - δ) < 3 / 4 * δ ^ 2 := by
  have hp := Real.pi_gt_three
  have key := n71_c2_two_step_strict (D := δ)
    (g := fun y ↦ 3 / 4 * y ^ 2 - (V210.Vcl - Cl2 (π / 3 + (-1) * y)))
    (g1 := fun y ↦ 3 / 4 * (2 * y) -
      -(-Real.log (2 * Real.sin ((π / 3 + (-1) * y) / 2)) * (-1)))
    (g2 := fun y ↦ 3 / 4 * (2 * 1) - -(-(Real.cos ((π / 3 + (-1) * y) / 2) * (-1) /
        (2 * Real.sin ((π / 3 + (-1) * y) / 2))) * (-1))) ?_ ?_ ?_ ?_ ?_ δ ⟨h0, le_rfl⟩
  · rw [show π / 3 + (-1) * δ = π / 3 - δ by ring] at key; linarith
  · intro y hy
    exact (n71_c2_hd_sq _ y).sub ((n71_c2_hd_Cl2 (π / 3) (-1) y (by linarith [hy.2])
      (by linarith [hy.1])).const_sub _)
  · intro y hy
    have := (n71_c2_hd_log (π / 3) (-1) y (by linarith [hy.2]) (by linarith [hy.1]))
    exact (n71_c2_hd_lin2 _ y).sub (this.neg.mul_const (-1)).neg
  · simp [V210.Vcl_eq]
  · simp only [mul_zero, add_zero, mul_neg, mul_one, neg_neg]
    rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num
  · intro y hy
    set b := (π / 3 + (-1) * y) / 2
    have hb0 : 1 / 3 ≤ b := by simp only [b]; linarith [hy.2]
    have hb1 : b ≤ π / 6 := by simp only [b]; linarith [hy.1]
    have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have ht := Real.lt_tan (x := b) (by linarith) (by linarith)
    rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcb] at ht
    have : Real.cos b / (2 * Real.sin b) < 3 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have e : -(-(Real.cos b * (-1) / (2 * Real.sin b)) * (-1)) =
        Real.cos b / (2 * Real.sin b) := by ring
    rw [e]; linarith

/-- `log(20/3) ≥ 1.786`. -/
lemma n71_c2_log_twenty_thirds : 1.786 ≤ Real.log (20 / 3) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (x := 5 / 4) (by norm_num)
  have h4 := Real.one_sub_inv_le_log_of_pos (x := 4 / 3) (by norm_num)
  have e : Real.log (20 / 3) = 2 * Real.log 2 + Real.log (5 / 4) + Real.log (4 / 3) := by
    rw [show (20 / 3 : ℝ) = 2 * 2 * (5 / 4) * (4 / 3) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  norm_num at h3 h4
  linarith

/-- `log(3/2) ≥ 0.402`. -/
lemma n71_c2_log_three_halves : 0.402 ≤ Real.log (3 / 2) := by
  have h2 := Real.log_two_gt_d9
  have h3 := Real.one_sub_inv_le_log_of_pos (x := 9 / 8) (by norm_num)
  have e : 2 * Real.log (3 / 2) = Real.log 2 + Real.log (9 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), two_mul,
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  norm_num at h3
  linarith

/-- `V − a + a·log a < (3/4)(π/3 − a)²` for `0.15 ≤ a ≤ 2/3` (convexity). -/
lemma n71_c2_conv_part {a : ℝ} (h0 : 0.15 ≤ a) (h1 : a ≤ 2 / 3) :
    V210.Vcl - a + a * Real.log a - 3 / 4 * (π / 3 - a) ^ 2 < 0 := by
  have hp := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hV := V210.Vcl_le'
  set h : ℝ → ℝ := fun a ↦ V210.Vcl - a + a * Real.log a - 3 / 4 * (π / 3 - a) ^ 2 with hh
  have hd : ∀ x, 0 < x → HasDerivAt h (-1 + (Real.log x + 1) - 3 / 4 * (2 * (π / 3 - x) * (-1)))
      x := by
    intro x hx
    have hq : HasDerivAt (fun y : ℝ ↦ (π / 3 - y) ^ 2) (2 * (π / 3 - x) * (-1)) x := by
      have := (hasDerivAt_pow 2 (π / 3 - x)).comp x ((hasDerivAt_id' x).const_sub (π / 3))
      refine this.congr_deriv ?_; push_cast; ring
    exact (((hasDerivAt_id' x).const_sub _).add (Real.hasDerivAt_mul_log hx.ne')).sub
      (hq.const_mul _) |>.congr_deriv (by ring)
  have hd2 : ∀ x, 0 < x → HasDerivAt (fun x ↦ -1 + (Real.log x + 1) -
      3 / 4 * (2 * (π / 3 - x) * (-1))) (x⁻¹ - 3 / 4 * 2) x := by
    intro x hx
    have := (((Real.hasDerivAt_log hx.ne').add_const 1).const_add (-1)).sub
      ((((hasDerivAt_id' x).const_sub (π / 3)).const_mul 2).mul_const (-1) |>.const_mul (3 / 4))
    exact this.congr_deriv (by ring)
  have hconv : ConvexOn ℝ (Icc 0.15 (2 / 3)) h := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (f' := fun x ↦ -1 + (Real.log x + 1) - 3 / 4 * (2 * (π / 3 - x) * (-1)))
      (f'' := fun x ↦ x⁻¹ - 3 / 4 * 2)
      (fun x hx ↦ (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Icc] at hx
    · exact (hd x (by linarith [hx.1])).hasDerivWithinAt
    · exact (hd2 x (by linarith [hx.1])).hasDerivWithinAt
    · have : x⁻¹ ≥ 3 / 2 := by
        rw [ge_iff_le, le_inv_comm₀ (by norm_num) (by linarith [hx.1])]; linarith [hx.2]
      linarith
  have hm := hconv.le_max_of_mem_Icc (x := 0.15) (y := 2 / 3) ⟨le_rfl, by norm_num⟩
    ⟨by norm_num, le_rfl⟩ ⟨h0, h1⟩
  have hl1 : Real.log 0.15 ≤ -1.786 := by
    have := n71_c2_log_twenty_thirds
    rw [show (0.15 : ℝ) = (20 / 3)⁻¹ by norm_num, Real.log_inv]; linarith
  have hl2 : Real.log (2 / 3) ≤ -0.402 := by
    have := n71_c2_log_three_halves
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]; linarith
  have e1 : h 0.15 < 0 := by
    simp only [hh]; nlinarith
  have e2 : h (2 / 3) < 0 := by
    simp only [hh]; nlinarith
  exact lt_of_le_of_lt hm (max_lt e1 e2)

/-- `V − Cl₂(π/3 − δ) < (3/4)δ²` for `0 < δ ≤ π/3 − 0.15`. -/
theorem n71_c2_left_upper {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ π / 3 - 0.15) :
    V210.Vcl - Cl2 (π / 3 - δ) < 3 / 4 * δ ^ 2 := by
  have hp := Real.pi_gt_three
  have hp2 := Real.pi_lt_d2
  rcases le_or_gt δ (π / 3 - 2 / 3) with h | h
  · exact n71_c2_left_upper_a h0 h
  · set a := π / 3 - δ with ha
    have hcl := N69.n69_f_Cl2_ge (x := a) (by linarith) (by linarith)
    have := n71_c2_conv_part (a := a) (by linarith) (by linarith)
    have e : δ = π / 3 - a := by linarith
    rw [e]; linarith

/-- `Cl₂` decreases strictly on `[π/3, π]`. -/
lemma n71_c2_Cl2_strictAntiOn : StrictAntiOn Cl2 (Icc (π / 3) π) := by
  have hp := Real.pi_pos
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_Cl2.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_Cl2 (by linarith [hx.1]) (by linarith [hx.2])).deriv, neg_lt_zero]
  apply Real.log_pos
  have : Real.sin (π / 6) < Real.sin (x / 2) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
  rw [Real.sin_pi_div_six] at this; linarith

/-- `0 < V − Cl₂(π/3 + δ) ≤ (√3/4)δ²` for `0 < δ ≤ 1.08`. -/
theorem n71_c2_right {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1.08) :
    0 < V210.Vcl - Cl2 (π / 3 + δ) ∧ V210.Vcl - Cl2 (π / 3 + δ) ≤ √3 / 4 * δ ^ 2 := by
  have hp := Real.pi_gt_three
  refine ⟨?_, ?_⟩
  · have := n71_c2_Cl2_strictAntiOn ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
      (by linarith : π / 3 < π / 3 + δ)
    rw [V210.Vcl_eq]; linarith
  have key := n71_c2_two_step (D := δ)
    (g := fun y ↦ √3 / 4 * y ^ 2 - (V210.Vcl - Cl2 (π / 3 + 1 * y)))
    (g1 := fun y ↦ √3 / 4 * (2 * y) -
      -(-Real.log (2 * Real.sin ((π / 3 + 1 * y) / 2)) * 1))
    (g2 := fun y ↦ √3 / 4 * (2 * 1) - -(-(Real.cos ((π / 3 + 1 * y) / 2) * 1 /
        (2 * Real.sin ((π / 3 + 1 * y) / 2))) * 1)) ?_ ?_ ?_ ?_ ?_ δ ⟨h0.le, le_rfl⟩
  · rw [one_mul] at key; linarith
  · intro y hy
    exact (n71_c2_hd_sq _ y).sub ((n71_c2_hd_Cl2 (π / 3) 1 y (by linarith [hy.1])
      (by linarith [hy.2])).const_sub _)
  · intro y hy
    have := (n71_c2_hd_log (π / 3) 1 y (by linarith [hy.1]) (by linarith [hy.2]))
    exact (n71_c2_hd_lin2 _ y).sub (this.neg.mul_const 1).neg
  · simp [V210.Vcl_eq]
  · simp only [mul_zero, add_zero, mul_one, neg_neg]
    rw [show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six]; norm_num
  · intro y hy
    set b := (π / 3 + 1 * y) / 2
    have hb0 : π / 6 ≤ b := by simp only [b]; linarith [hy.1]
    have hb1 : b ≤ π / 2 := by simp only [b]; linarith [hy.2]
    have hsb2 : 1 / 2 ≤ Real.sin b := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hb1 hb0
    have hcb : Real.cos b ≤ √3 / 2 := by
      rw [← Real.cos_pi_div_six]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hb0
    have : Real.cos b / (2 * Real.sin b) ≤ √3 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.sqrt_nonneg 3]
    have e : -(-(Real.cos b * 1 / (2 * Real.sin b)) * 1) =
        Real.cos b / (2 * Real.sin b) := by ring
    rw [e]; linarith

/-! ### Fact (i) -/

lemma n71_c2_arg_le_iff {z : ℂ} (hre : 0 < z.re) {β : ℝ} (h0 : -(π / 2) < β)
    (h1 : β < π / 2) : arg z ≤ β ↔ z.im / z.re ≤ Real.tan β := by
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  rw [← tan_arg]
  exact (Real.strictMonoOn_tan.le_iff_le ⟨ha.1, ha.2⟩ ⟨h0, h1⟩).symm

lemma n71_c2_le_arg_iff {z : ℂ} (hre : 0 < z.re) {β : ℝ} (h0 : -(π / 2) < β)
    (h1 : β < π / 2) : β ≤ arg z ↔ Real.tan β ≤ z.im / z.re := by
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  rw [← tan_arg]
  exact (Real.strictMonoOn_tan.le_iff_le ⟨h0, h1⟩ ⟨ha.1, ha.2⟩).symm

lemma n71_c2_arg_lt_iff {z : ℂ} (hre : 0 < z.re) {β : ℝ} (h0 : -(π / 2) < β)
    (h1 : β < π / 2) : arg z < β ↔ z.im / z.re < Real.tan β := by
  rw [← not_le, n71_c2_le_arg_iff hre h0 h1, not_le]

lemma n71_c2_lt_arg_iff {z : ℂ} (hre : 0 < z.re) {β : ℝ} (h0 : -(π / 2) < β)
    (h1 : β < π / 2) : β < arg z ↔ Real.tan β < z.im / z.re := by
  rw [← not_le, n71_c2_arg_le_iff hre h0 h1, not_le]

lemma n71_c2_mem_Gi {x : ℝ} (hx : (x : ℂ) ∈ n71_Gi) : -1.42 < x ∧ x < 0.55 := by
  obtain ⟨h1, h2, -, -⟩ := hx
  simp only [ofReal_re] at h1 h2
  exact ⟨h1, h2⟩

/-- Fact (i), the formula: `f(x) = (3/8)(x − x₀)² + (i/2)(V − Cl₂(x̂))` for real `x ∈ G_i`. -/
theorem n71_c2_fi_real {x : ℝ} (hx : (x : ℂ) ∈ n71_Gi) :
    n71_fi x = ((3 / 8 * (x + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - Cl2 (x + π / 2)) / 2 : ℝ) : ℂ) * I := by
  have hp := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := n71_c2_mem_Gi hx
  exact N48.n48_fform (by linarith) (by linarith)

lemma n71_c2_fi_re_im {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    (n71_fi x).re = 3 / 8 * (x + π / 6) ^ 2 ∧
      (n71_fi x).im = (V210.Vcl - Cl2 (x + π / 2)) / 2 := by
  rw [n71_fi, N48.n48_fform h1 h2]
  refine ⟨?_, ?_⟩ <;> simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
    I_im] <;> ring

/-- Fact (i), `x < x₀`: `π/6 ≤ arg f(x) < π/4` (real `x ∈ G_i`). -/
theorem n71_c2_arg_left {x : ℝ} (hx : (x : ℂ) ∈ n71_Gi) (hlt : x < -(π / 6)) :
    π / 6 ≤ arg (n71_fi x) ∧ arg (n71_fi x) < π / 4 := by
  have hp := Real.pi_gt_d2
  obtain ⟨h1, h2⟩ := n71_c2_mem_Gi hx
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  set δ := -(π / 6) - x with hδ
  have hδ0 : 0 < δ := by linarith
  have ex : x + π / 2 = π / 3 - δ := by rw [hδ]; ring
  have ex2 : (x + π / 6) ^ 2 = δ ^ 2 := by rw [hδ]; ring
  rw [ex] at him; rw [ex2] at hre
  have hre0 : 0 < (n71_fi x).re := by rw [hre]; positivity
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [n71_c2_le_arg_iff hre0 (by linarith) (by linarith), Real.tan_pi_div_six,
      div_le_div_iff₀ hs0 hre0, him, hre]
    have := n71_c2_left_lower hδ0.le (by linarith)
    nlinarith
  · rw [n71_c2_arg_lt_iff hre0 (by linarith) (by linarith), Real.tan_pi_div_four,
      div_lt_one hre0, him, hre]
    have := n71_c2_left_upper hδ0 (by linarith)
    linarith

/-- Fact (i), `x > x₀`: `0 < arg f(x) ≤ π/6` (real `x ∈ G_i`). -/
theorem n71_c2_arg_right {x : ℝ} (hx : (x : ℂ) ∈ n71_Gi) (hgt : -(π / 6) < x) :
    0 < arg (n71_fi x) ∧ arg (n71_fi x) ≤ π / 6 := by
  have hp := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  obtain ⟨h1, h2⟩ := n71_c2_mem_Gi hx
  obtain ⟨hre, him⟩ := n71_c2_fi_re_im (x := x) (by linarith) (by linarith)
  set δ := x + π / 6 with hδ
  have hδ0 : 0 < δ := by linarith
  have ex : x + π / 2 = π / 3 + δ := by rw [hδ]; ring
  rw [ex] at him
  have hre0 : 0 < (n71_fi x).re := by rw [hre]; positivity
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < √3 := by positivity
  obtain ⟨hr1, hr2⟩ := n71_c2_right hδ0 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [n71_c2_lt_arg_iff hre0 (by linarith) (by linarith), Real.tan_zero, him]
    exact div_pos (by linarith) hre0
  · rw [n71_c2_arg_le_iff hre0 (by linarith) (by linarith), Real.tan_pi_div_six,
      div_le_div_iff₀ hre0 hs0, him, hre]
    nlinarith

/-! ### Fact (ii) -/

/-- Fact (ii): the derivative of `f` along the real axis, `(3/4)(x − x₀) + (i/2)log(2 sin(x̂/2))`,
for `−π/2 < x < 3π/2`. -/
theorem n71_c2_hasDerivAt_real {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < 3 * π / 2) :
    HasDerivAt (fun t : ℝ ↦ n71_fi t) (((3 / 4 * (x + π / 6) : ℝ) : ℂ) +
      ((Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2 : ℝ) : ℂ) * I) x := by
  have hev : (fun t : ℝ ↦ ((3 / 8 * (t + π / 6) ^ 2 : ℝ) : ℂ) +
      (((V210.Vcl - Cl2 (t + π / 2)) / 2 : ℝ) : ℂ) * I) =ᶠ[nhds x] (fun t : ℝ ↦ n71_fi t) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with t ht
    exact (N48.n48_fform ht.1 ht.2).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hre : HasDerivAt (fun t : ℝ ↦ 3 / 8 * (t + π / 6) ^ 2) (3 / 4 * (x + π / 6)) x := by
    have := ((hasDerivAt_pow 2 (x + π / 6)).comp x ((hasDerivAt_id' x).add_const (π / 6))).const_mul
      (3 / 8)
    refine this.congr_deriv ?_; push_cast; ring
  have him : HasDerivAt (fun t : ℝ ↦ (V210.Vcl - Cl2 (t + π / 2)) / 2)
      (Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2) x := by
    have := ((n71_c2_hd_Cl2 (π / 2) 1 x (by linarith) (by linarith)).const_sub V210.Vcl).div_const 2
    have e : (fun t : ℝ ↦ (V210.Vcl - Cl2 (t + π / 2)) / 2) =
        (fun t ↦ (V210.Vcl - Cl2 (π / 2 + 1 * t)) / 2) := by
      ext t; rw [add_comm, one_mul]
    rw [e, show x + π / 2 = π / 2 + 1 * x by ring]
    exact this.congr_deriv (by ring)
  exact hre.ofReal_comp.add (him.ofReal_comp.mul_const I)

/-- Fact (ii), the sign: for `−π/2 < x < x₀` the derivative in the direction of decreasing `x`
is in the open first quadrant. -/
theorem n71_c2_deriv_quadrant {x : ℝ} (h1 : -(π / 2) < x) (h2 : x < -(π / 6)) :
    0 < (-(((3 / 4 * (x + π / 6) : ℝ) : ℂ) +
      ((Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2 : ℝ) : ℂ) * I)).re ∧
    0 < (-(((3 / 4 * (x + π / 6) : ℝ) : ℂ) +
      ((Real.log (2 * Real.sin ((x + π / 2) / 2)) / 2 : ℝ) : ℂ) * I)).im := by
  have hp := Real.pi_pos
  simp only [neg_re, neg_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, zero_add, add_zero]
  refine ⟨by linarith, ?_⟩
  have hs := two_sin_half_pos (x := x + π / 2) (by linarith) (by linarith)
  have hs1 := two_sin_half_le_one (x := x + π / 2) (by linarith) (by linarith)
  have hlt : 2 * Real.sin ((x + π / 2) / 2) < 1 := by
    have : Real.sin ((x + π / 2) / 2) < Real.sin (π / 6) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at this; linarith
  have := Real.log_neg hs hlt
  linarith

end MockTheta.N71
