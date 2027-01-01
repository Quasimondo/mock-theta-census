module

public import MockTheta.Theorem196
import Mathlib.Tactic

/-!
# v190: Lemma P194 (b), (c), the Bessel terms and the segments

`B_j(A, n) = (1/2πi)∮ e^{A/τ+nτ}τ^j dτ` (Theorem 221). The circle `|τ| = R` through the end
points `t(1 ± iμ)` of a vertical segment splits into the segment and an arc on which
`Re τ ≤ t` (`circle_split_gen`, Theorem 221's `circle_split` with a general chord). On the arc
`|e^{A/τ+nτ}| ≤ e^{a+nt}` when `Re(A/τ) ≤ a`: for `A₁ = iV/2` on `|τ| = 4t_n`,
`a = V/(8t_n)` and `a + nt_n = 0.75√(Vn)` (part (b)); for `A₀ = π²/20` on `|τ| = √2·t₁`,
`a = A₀/(2t₁)` and `a + nt₁ = (3/2)nt₁ ≤ 1.054√n` (part (c)). The text completes the
segments with rays to `−∞` and uses Hankel's formula; here `B_j` is the circle integral.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.V210

/-! ### The circle through the ends of a segment -/

lemma cos_le_of_mem_arc {θ₀ θ : ℝ} (h0 : 0 ≤ θ₀) (h : θ ∈ Icc θ₀ (2 * π - θ₀)) :
    Real.cos θ ≤ Real.cos θ₀ := by
  rcases le_total θ π with h1 | h1
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h1 h.1
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [h.2])

/-- `∮_{|τ|=R} f = ∫_{−μ}^{μ} f(t(1 + iσ))·it dσ + ∫_{θ₀}^{2π−θ₀} f` for `f` holomorphic on
`Re τ > 0`, when `Re^{iθ₀} = t(1 + iμ)` and `R ≤ 4t`. -/
lemma circle_split_gen {f : ℂ → ℂ} {t μ R θ₀ : ℝ} (ht : 0 < t) (hR : 0 < R) (hR4 : R ≤ 4 * t)
    (hc0 : R * Real.cos θ₀ = t) (hs0 : R * Real.sin θ₀ = μ * t) (h0 : 0 ≤ θ₀) (hπ : θ₀ ≤ π)
    (hd : DifferentiableOn ℂ f {z | 0 < z.re}) (hc : ContinuousOn f (sphere 0 R)) :
    (∮ z in C(0, R), f z) =
      (∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) +
        ∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * f (circleMap 0 R θ) := by
  have hR2 : R ^ 2 = t ^ 2 * (1 + μ ^ 2) := by
    linear_combination (R * Real.sin θ₀ + μ * t) * hs0 + (R * Real.cos θ₀ + t) * hc0 -
      R ^ 2 * Real.sin_sq_add_cos_sq θ₀
  have hμ : 0 ≤ μ := by
    have : 0 ≤ R * Real.sin θ₀ := mul_nonneg hR.le (Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ)
    rw [hs0] at this; exact nonneg_of_mul_nonneg_left this ht
  set g : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 R) θ • f (circleMap 0 R θ)
  have hgc : Continuous g := by
    simp only [g, deriv_circleMap, smul_eq_mul]
    exact (continuous_circleMap 0 R).mul continuous_const |>.mul
      (hc.comp_continuous (continuous_circleMap 0 R) fun θ ↦ circleMap_mem_sphere 0 hR.le θ)
  have hper : Function.Periodic g (2 * π) := fun θ ↦ by
    simp only [g, deriv_circleMap, periodic_circleMap 0 R θ]
  have h1 : (∮ z in C(0, R), f z) = ∫ θ in (-θ₀)..(-θ₀ + 2 * π), g θ := by
    rw [circleIntegral]
    have := hper.intervalIntegral_add_eq 0 (-θ₀)
    rw [zero_add] at this
    exact this
  have hgi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦ hgc.intervalIntegrable a b
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hgi _ θ₀) (hgi _ _),
    show -θ₀ + 2 * π = 2 * π - θ₀ by ring]
  have hpos : circleMap 0 R θ₀ = (t : ℂ) * (1 + μ * I) := by
    rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      show (t : ℂ) * (1 + μ * I) = ((R * Real.cos θ₀ : ℝ) : ℂ) + ((R * Real.sin θ₀ : ℝ) : ℂ) * I by
        rw [hc0, hs0]; push_cast; ring]
    push_cast; ring
  have hneg : circleMap 0 R (-θ₀) = (t : ℂ) * (1 + (-μ : ℝ) * I) := by
    rw [circleMap, zero_add, ofReal_neg, Complex.exp_mul_I, ← ofReal_neg, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (t : ℂ) * (1 + (-μ : ℝ) * I) =
        ((R * Real.cos θ₀ : ℝ) : ℂ) - ((R * Real.sin θ₀ : ℝ) : ℂ) * I by
        rw [hc0, hs0]; push_cast; ring]
    push_cast; ring
  congr 1
  · obtain ⟨P, hP⟩ := (hd.mono fun z hz ↦ Dt_re hz : DifferentiableOn ℂ f (Dt t)).isExactOn_ball
    have harc : ∫ θ in (-θ₀)..θ₀, g θ = P (circleMap 0 R θ₀) - P (circleMap 0 R (-θ₀)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ ↦ P (circleMap 0 R θ)) (fun θ hθ ↦ ?_) (hgi _ _)
      have hθ' : |θ| ≤ θ₀ := by
        rw [uIcc_of_le (by linarith)] at hθ; exact abs_le.2 hθ
      have hmem : circleMap 0 R θ ∈ Dt t := by
        refine mem_Dt ht ?_ ?_
        · rw [norm_circleMap_zero, abs_of_pos hR]; exact hR4
        · rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
          simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
          have hc : Real.cos θ₀ ≤ Real.cos θ := by
            rw [← Real.cos_abs θ]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ hθ'
          nlinarith
      have h := (hP _ hmem).comp θ (hasDerivAt_circleMap 0 R θ)
      simp only [g, deriv_circleMap, smul_eq_mul]
      exact h.congr_deriv (by ring)
    have hseg : ∫ σ in (-μ)..μ, f ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I) =
        P ((t : ℂ) * (1 + μ * I)) - P ((t : ℂ) * (1 + (-μ : ℝ) * I)) := by
      have hmem : ∀ σ ∈ [[-μ, μ]], (t : ℂ) * (1 + σ * I) ∈ Dt t := fun σ hσ ↦ by
        rw [uIcc_of_le (by linarith)] at hσ
        refine mem_Dt ht ?_ (by simp)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hn : ‖(1 : ℂ) + σ * I‖ ^ 2 = 1 + σ ^ 2 := by
          rw [Complex.sq_norm, normSq_apply]; simp; ring
        have hσ2 : σ ^ 2 ≤ μ ^ 2 := by nlinarith [hσ.1, hσ.2]
        have h4 : t ^ 2 * (1 + μ ^ 2) ≤ (4 * t) ^ 2 := by
          rw [← hR2]; exact pow_le_pow_left₀ hR.le hR4 2
        have : (t * ‖(1 : ℂ) + σ * I‖) ^ 2 ≤ (4 * t) ^ 2 := by
          rw [mul_pow, hn]; nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ : ℝ ↦ P ((t : ℂ) * (1 + (σ : ℂ) * I))) (fun σ hσ ↦ ?_) ?_
      · have hl : HasDerivAt (fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I)) ((t : ℂ) * I) σ := by
          have := ((hasDerivAt_id (σ : ℂ)).mul_const I).const_add 1 |>.const_mul (t : ℂ)
          simpa using this.comp_ofReal
        exact (hP _ (hmem σ hσ)).comp σ hl
      · refine ContinuousOn.intervalIntegrable fun σ hσ ↦ ?_
        have hfz : ContinuousAt f ((t : ℂ) * (1 + σ * I)) :=
          (hd.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
            (Dt_re (hmem σ hσ)))).continuousAt
        exact ((hfz.comp (f := fun σ : ℝ ↦ (t : ℂ) * (1 + (σ : ℂ) * I))
          (by fun_prop)).mul continuousAt_const).continuousWithinAt
    rw [harc, hseg, hpos, hneg]
  · simp only [g, deriv_circleMap, smul_eq_mul]

/-! ### `B_j` as the segment plus the arc -/

/-- The integrand of `B_j`. -/
def bI (A : ℂ) (n : ℝ) (j : ℕ) (z : ℂ) : ℂ := cexp (A / z + n * z) * z ^ j

lemma Bj_seg (A : ℂ) (n : ℝ) (j : ℕ) {t μ R θ₀ : ℝ} (ht : 0 < t) (hR : 0 < R) (hR4 : R ≤ 4 * t)
    (hc0 : R * Real.cos θ₀ = t) (hs0 : R * Real.sin θ₀ = μ * t) (h0 : 0 ≤ θ₀) (hπ : θ₀ ≤ π) :
    Bj A n j = (2 * π * I)⁻¹ * ((∫ σ in (-μ)..μ, bI A n j ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) +
      ∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * bI A n j (circleMap 0 R θ)) := by
  have hd := differentiableOn_Bj_integrand A n j
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [← circle_split_gen ht hR hR4 hc0 hs0 h0 hπ (f := bI A n j)
    (hd.mono fun z hz h ↦ by rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz)
    (hd.continuousOn.mono fun z hz h ↦ by
      rw [Set.mem_singleton_iff] at h; rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
      linarith)]
  unfold bI
  rw [Bj_radius A n j hR, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- The arc: `|∫| ≤ 2πR^{j+1}e^{a+nt}` when `Re(A/τ) ≤ a` on it. -/
lemma arc_bound {A : ℂ} {n : ℝ} (hn : 0 ≤ n) (j : ℕ) {R θ₀ t a : ℝ} (hR : 0 < R) (h0 : 0 ≤ θ₀)
    (hπ : θ₀ ≤ π) (hc0 : R * Real.cos θ₀ = t)
    (hA : ∀ θ ∈ Icc θ₀ (2 * π - θ₀), (A / circleMap 0 R θ).re ≤ a) :
    ‖∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * bI A n j (circleMap 0 R θ)‖ ≤
      2 * π * (R ^ (j + 1) * Real.exp (a + n * t)) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := R ^ (j + 1) * Real.exp (a + n * t)) fun θ hθ ↦ ?_).trans ?_
  · rw [uIoc_of_le (by linarith)] at hθ
    have hθ' : θ ∈ Icc θ₀ (2 * π - θ₀) := ⟨hθ.1.le, hθ.2⟩
    have hnc : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
    rw [bI, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, hnc, norm_pow, hnc,
      Complex.norm_exp, pow_succ]
    have hre : (circleMap 0 R θ).re = R * Real.cos θ := by
      rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]; ring
    have hcos := cos_le_of_mem_arc h0 hθ'
    have : (A / circleMap 0 R θ + n * circleMap 0 R θ).re ≤ a + n * t := by
      rw [add_re, re_ofReal_mul, hre]
      have := hA θ hθ'
      have : n * (R * Real.cos θ) ≤ n * t := by
        rw [← hc0]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos hR.le) hn
      linarith
    calc R * (Real.exp _ * R ^ j) ≤ R * (Real.exp (a + n * t) * R ^ j) := by gcongr
      _ = R ^ j * R * Real.exp (a + n * t) := by ring
  · rw [mul_comm (2 * π)]
    gcongr
    rw [abs_of_nonneg (by linarith)]; linarith

lemma norm_two_pi_I_inv : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- The segment integral minus `B_j`. -/
lemma seg_sub_Bj {A : ℂ} {n : ℝ} (hn : 0 ≤ n) (j : ℕ) {t μ R θ₀ a : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hR4 : R ≤ 4 * t) (hc0 : R * Real.cos θ₀ = t) (hs0 : R * Real.sin θ₀ = μ * t) (h0 : 0 ≤ θ₀)
    (hπ : θ₀ ≤ π) (hA : ∀ θ ∈ Icc θ₀ (2 * π - θ₀), (A / circleMap 0 R θ).re ≤ a) :
    ‖(2 * π * I)⁻¹ * (∫ σ in (-μ)..μ, bI A n j ((t : ℂ) * (1 + σ * I)) * ((t : ℂ) * I)) -
      Bj A n j‖ ≤ R ^ (j + 1) * Real.exp (a + n * t) := by
  rw [Bj_seg A n j ht hR hR4 hc0 hs0 h0 hπ, ← mul_sub, sub_add_cancel_left, norm_mul, norm_neg,
    norm_two_pi_I_inv]
  have h := arc_bound hn j hR h0 hπ hc0 hA
  have hpi : 0 < 2 * π := by positivity
  calc (2 * π)⁻¹ * ‖∫ θ in θ₀..(2 * π - θ₀), (circleMap 0 R θ * I) * bI A n j (circleMap 0 R θ)‖
      ≤ (2 * π)⁻¹ * (2 * π * (R ^ (j + 1) * Real.exp (a + n * t))) := by gcongr
    _ = _ := by field_simp

lemma re_div_circle (A : ℂ) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    (A / circleMap 0 R θ).re =
      (A.re * (circleMap 0 R θ).re + A.im * (circleMap 0 R θ).im) / R ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, norm_circleMap_zero, abs_of_pos hR]; ring

/-- **Lemma P194 (b)** of v190.

[formalises: v190 Lemma P194 (b)]

Scope: with `t = t_n`, `V = Vcl`, `A₁ = iV/2`, `λ = √15`:
`(1/2πi)∫ e^{A₁/τ+nτ}τ^j dτ` over the segment from `t(1 − iλ)` to `t(1 + iλ)` is
`B_j(A₁, n) + O(e^{0.75√(Vn)})`, with the constant `4^{j+1}`. Here `B_j` is the circle integral
of Theorem 221 (not the Bessel series), and the segment is the whole segment `𝔖` instead of its
upper half `Γ⁺` (on the lower half `|e^{A₁/τ}| ≤ 1`). The circle `|τ| = 4t` through the ends of
the segment replaces the text's rays; on its arc `Re(A₁/τ) ≤ V/(8t)`, so the exponent is
`0.75√(Vn)` in place of `0.7421√(Vn)`. -/
theorem lemmaP194_b (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(2 * π * I)⁻¹ * (∫ σ in (-lamB)..lamB, bI (I * (Vcl / 2 : ℝ)) n j
        ((tn Vcl n : ℂ) * (1 + σ * I)) * ((tn Vcl n : ℂ) * I)) - Bj (I * (Vcl / 2 : ℝ)) n j‖ ≤
      4 ^ (j + 1) * Real.exp (0.75 * √(Vcl * n)) := by
  have hV : (0 : ℝ) < Vcl := by linarith [Vcl_ge]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := tn Vcl n
  have ht : 0 < t := tn_pos hV hn0
  have ht1 : t ≤ 1 := by
    have h := tn_le_inv_sqrt (V := Vcl) (by linarith [Vcl_le']) hn0
    have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact h.trans (by rw [div_le_one (by linarith)]; exact this)
  have hR : 0 < 4 * t := by linarith
  have hA : ∀ θ ∈ Icc th0 (2 * π - th0), (I * ((Vcl / 2 : ℝ) : ℂ) / circleMap 0 (4 * t) θ).re ≤
      Vcl / (8 * t) := fun θ _ ↦ by
    rw [re_div_circle _ hR]
    have him : (circleMap 0 (4 * t) θ).im ≤ 4 * t := by
      have := Complex.abs_im_le_norm (circleMap 0 (4 * t) θ)
      rw [norm_circleMap_zero, abs_of_pos hR] at this
      exact (le_abs_self _).trans this
    simp only [mul_re, I_re, ofReal_re, I_im, ofReal_im, zero_mul, sub_zero, mul_im, one_mul,
      zero_add]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left him (by positivity : (0 : ℝ) ≤ 4 * Vcl * t)]
  have h := seg_sub_Bj (A := I * ((Vcl / 2 : ℝ) : ℂ)) (μ := lamB) (a := Vcl / (8 * t)) hn0.le j
    ht hR le_rfl
    (by rw [cos_th0]; ring) (by rw [sin_th0]; ring) th0_nonneg th0_le_pi hA
  refine h.trans ?_
  have hsq : √(Vcl * n) = Vcl / (2 * t) := sqrt_Vn hV hn0
  have hnt : (n : ℝ) * t = Vcl / (4 * t) := by
    have := tn_sq hV hn0; field_simp; linarith
  have e : Vcl / (8 * t) + n * t = 0.75 * √(Vcl * n) := by
    rw [hnt, hsq]; field_simp; ring
  rw [e]
  gcongr
  linarith

/-- **Lemma P194 (c)** of v190.

[formalises: v190 Lemma P194 (c)]

Scope: with `t₁ = π/(20n)^{1/2}`, `A₀ = π²/20`: `(1/2πi)∫ e^{A₀/τ+nτ}τ^j dτ` over the segment
from `t₁(1 − i)` to `t₁(1 + i)` is `B_j(A₀, n) + O(e^{1.054√n})`, with the constant `2^{j+1}`, for
`n ≥ 1`. `B_j` is the circle integral of Theorem 221; the circle `|τ| = √2·t₁` through the ends of
the segment replaces the text's rays, with the same exponent `(3/2)nt₁ = 1.05372√n`. -/
theorem lemmaP194_c (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(2 * π * I)⁻¹ * (∫ σ in (-1 : ℝ)..1, bI (A0 : ℂ) n j
        ((t1 n : ℂ) * (1 + σ * I)) * ((t1 n : ℂ) * I)) - Bj A0 n j‖ ≤
      2 ^ (j + 1) * Real.exp (1.054 * √(n : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := t1 n
  have ht : 0 < t := t1_pos hn0
  have ht1 : t ≤ 1 := by
    have h := t1_le hn0
    have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    exact h.trans (by rw [div_le_one (by linarith)]; exact this)
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hR : 0 < √2 * t := by positivity
  have hcos : √2 * t * Real.cos (π / 4) = t := by
    rw [Real.cos_pi_div_four]; field_simp; nlinarith
  have hsin : √2 * t * Real.sin (π / 4) = 1 * t := by
    rw [Real.sin_pi_div_four]; field_simp; nlinarith
  have hA0 : 0 ≤ A0 := by unfold A0; positivity
  have hA : ∀ θ ∈ Icc (π / 4) (2 * π - π / 4), ((A0 : ℂ) / circleMap 0 (√2 * t) θ).re ≤
      A0 / (2 * t) := fun θ hθ ↦ by
    rw [re_div_circle _ hR, ofReal_re, ofReal_im, zero_mul, add_zero]
    have hre : (circleMap 0 (√2 * t) θ).re ≤ t := by
      have : (circleMap 0 (√2 * t) θ).re = √2 * t * Real.cos θ := by
        rw [circleMap, zero_add, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
        simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]; ring
      rw [this]
      calc √2 * t * Real.cos θ ≤ √2 * t * Real.cos (π / 4) :=
            mul_le_mul_of_nonneg_left (cos_le_of_mem_arc (by positivity) hθ) hR.le
        _ = t := hcos
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_pow, sq √2, h22]
    nlinarith [mul_le_mul_of_nonneg_left hre (by positivity : (0 : ℝ) ≤ A0 * (2 * t))]
  have h24 : √2 ≤ 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h := seg_sub_Bj (A := (A0 : ℂ)) (μ := 1) (a := A0 / (2 * t)) hn0.le j ht hR
    (by nlinarith) hcos hsin (by positivity) (by linarith [Real.pi_pos]) hA
  refine h.trans ?_
  have hsq := t1_sq hn0
  have hnt := nt1 hn0
  have e : A0 / (2 * t) + n * t = 3 / 2 * (π / (2 * √5)) * √(n : ℝ) := by
    have : A0 / (2 * t) = (n * t) / 2 := by
      unfold A0; field_simp; linarith
    rw [this, hnt]; ring
  rw [e]
  have h5 : 2.236 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hk : 3 / 2 * (π / (2 * √5)) ≤ 1.054 := by
    have : π / (2 * √5) ≤ 0.7026 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d6]
    linarith
  have h2' : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  gcongr
  nlinarith

end MockTheta.V210
