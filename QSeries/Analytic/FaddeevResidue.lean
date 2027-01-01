module

public import QSeries.Analytic.Faddeev
public import QSeries.Analytic.LineStripExp
import Mathlib.Tactic

/-!
# Faddeev's integral at real `x`: shifting the line upward across the poles `σ = in`

For real `x > 0` and `|Im u| ≤ π`, the integrand `e^{−iuσ}/(4σ·sinh(πσ)·sinh(πxσ))` of
`fadInt x u c` (`fadF x u σ`) is holomorphic for `0 < Im σ < 1/x` except at the simple poles
`σ = in` of `1/sinh(πσ)`, and decays like `e^{−πx|Re σ|}` on horizontal strips.

* `fadInt_sub_fadInt_succ`: moving the line `Im σ = n + ½` to `Im σ = n + 3/2`
  (`(n + 3/2)x < 1`) picks up `2πi·Res_{σ = i(n+1)} = fadRes x u (n + 1)`, where
  `fadRes x u m = −i(−e^u)^m/(2m·sin(πmx))` (`integral_line_sub_strip_exp`);
* `fadInt_half_eq_sum`: `fadInt x u ½ = fadInt x u (M + ½) + Σ_{m=1}^{M} fadRes x u m` for
  `(M + ½)x < 1`;
* `norm_fadInt_le_of_sin`: on a line `Im σ = h` with `sin²(πh) = 1` and `|sin(πxh)| ≥ s > 0`,
  `‖fadInt x u h‖ ≤ e^{h·Re u}·2/(πxhs)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- Faddeev's integrand `e^{−iuσ}/(4σ·sinh(πσ)·sinh(πxσ))` as a function of `σ`. -/
noncomputable def fadF (x u σ : ℂ) : ℂ :=
  cexp (-(I * u * σ)) / (4 * σ * Complex.sinh (π * σ) * Complex.sinh (π * x * σ))

/-- `2πi` times the residue of `fadF x u` at `σ = im`: `−i(−e^u)^m/(2m·sin(πmx))`. -/
noncomputable def fadRes (x : ℝ) (u : ℂ) (m : ℕ) : ℂ :=
  -(I * (-cexp u) ^ m / (2 * (m : ℂ) * (Real.sin (π * m * x) : ℂ)))

lemma fadInt_eq_line (x u : ℂ) (c : ℝ) :
    fadInt x u c = ∫ r : ℝ, fadF x u ((c : ℂ) * I + r * 1) * 1 := by
  unfold fadInt fadF fadDen
  congr 1; funext r
  rw [mul_one, mul_one, show (c : ℂ) * I + r = r + c * I by ring]

lemma exp_abs_le_two_cosh (y : ℝ) : Real.exp |y| ≤ 2 * Real.cosh y := by
  rw [Real.cosh_eq]
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [Real.exp_pos y,
    Real.exp_pos (-y)]

/-- `‖sinh(a + ib)‖² = sinh²a + sin²b`. -/
lemma norm_sinh_add_mul_I_sq (a b : ℝ) :
    ‖Complex.sinh (a + b * I)‖ ^ 2 = Real.sinh a ^ 2 + Real.sin b ^ 2 := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
    ← ofReal_cos, ← ofReal_sin,
    show (Real.sinh a : ℂ) * (Real.cos b : ℂ) + (Real.cosh a : ℂ) * ((Real.sin b : ℂ) * I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * I by
      push_cast; ring, Complex.sq_norm, normSq_add_mul_I]
  have h1 := Real.cosh_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  linear_combination (Real.sin b ^ 2) * h1 + Real.sinh a ^ 2 * h2

/-- A zero of `sinh(πz)` is an integer multiple of `i`. -/
lemma exists_int_of_sinh_pi_mul_eq_zero {z : ℂ} (h : Complex.sinh (π * z) = 0) :
    ∃ k : ℤ, z = k * I := by
  by_contra hk
  push Not at hk
  refine sinh_ne_zero_of (fun k hz ↦ hk (-k) ?_) h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ hpi
  rw [hz]; push_cast; ring

/-- `fadF x u` is holomorphic at `σ` if `0 < Im σ < 1/x` and `σ ∉ iℤ`. -/
lemma differentiableAt_fadF {x : ℝ} (hx : 0 < x) (u : ℂ) {σ : ℂ} (h0 : 0 < σ.im)
    (h1 : σ.im * x < 1) (h2 : ∀ k : ℤ, σ ≠ k * I) : DifferentiableAt ℂ (fadF x u) σ := by
  have hσ : σ ≠ 0 := fun h ↦ by rw [h] at h0; simp at h0
  have hs1 : Complex.sinh (π * σ) ≠ 0 := fun h ↦ by
    obtain ⟨k, hk⟩ := exists_int_of_sinh_pi_mul_eq_zero h; exact h2 k hk
  have hs2 : Complex.sinh (π * x * σ) ≠ 0 := fun h ↦ by
    rw [mul_assoc] at h
    obtain ⟨k, hk⟩ := exists_int_of_sinh_pi_mul_eq_zero h
    have him := congrArg Complex.im hk
    simp at him
    have a1 : (0 : ℝ) < k := by rw [← him]; positivity
    have a2 : (k : ℝ) < 1 := by rw [← him]; linarith
    have b1 : (0 : ℤ) < k := by exact_mod_cast a1
    have b2 : k < 1 := by exact_mod_cast a2
    omega
  have hd : Differentiable ℂ fun σ : ℂ ↦ cexp (-(I * u * σ)) := by fun_prop
  have hD : Differentiable ℂ fun σ : ℂ ↦
      4 * σ * Complex.sinh (π * σ) * Complex.sinh (π * x * σ) := by fun_prop
  exact (hd σ).div (hD σ) (by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) hs1) hs2)

/-- The decay of `fadF x u` far out on horizontal strips: for `σ = r + iη`, `0 ≤ η ≤ H`,
`|r| ≥ 1`, `x|r| ≥ 1`, `‖fadF x u σ‖ ≤ 4e^{H|Re u|}·e^{−πx|r|}`. -/
lemma norm_fadF_le_far {x : ℝ} (hx : 0 < x) {u : ℂ} (hu : |u.im| ≤ π) {H r η : ℝ}
    (hr1 : 1 ≤ |r|) (hrx : 1 ≤ x * |r|) (hη0 : 0 ≤ η) (hηH : η ≤ H) :
    ‖fadF x u (r + η * I)‖ ≤ 4 * Real.exp (H * |u.re|) * Real.exp (-(π * x * |r|)) := by
  have hpi := Real.pi_pos
  set σ : ℂ := r + η * I
  have hn : ‖cexp (-(I * u * σ))‖ ≤ Real.exp (H * |u.re|) * Real.exp (π * |r|) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : (-(I * u * σ)).re = u.re * η + u.im * r := by simp [σ, mul_re, mul_im]
    rw [e]
    have a1 : u.re * η ≤ H * |u.re| := by
      nlinarith [le_abs_self u.re, abs_nonneg u.re]
    have a2 : u.im * r ≤ π * |r| := by
      have := abs_mul u.im r
      nlinarith [le_abs_self (u.im * r), abs_nonneg r]
    linarith
  have hσ : 1 ≤ ‖σ‖ := by
    have := abs_re_le_norm σ
    simp only [σ, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
      add_zero] at this
    linarith
  have hs1 : Real.exp (π * |r|) / 4 ≤ ‖Complex.sinh (π * σ)‖ := by
    have h := norm_sinh_ge (π * σ)
    have e : (↑π * σ).re = π * r := by simp [σ]
    rw [e, abs_mul, abs_of_pos hpi] at h
    have := exp_sub_exp_neg_ge (y := π * |r|) (by nlinarith [Real.two_le_pi])
    linarith
  have hs2 : Real.exp (π * x * |r|) / 4 ≤ ‖Complex.sinh (π * x * σ)‖ := by
    have h := norm_sinh_ge (π * x * σ)
    have e : (↑π * ↑x * σ).re = π * x * r := by simp [σ]
    rw [e, abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hx] at h
    have := exp_sub_exp_neg_ge (y := π * x * |r|) (by nlinarith [Real.two_le_pi])
    linarith
  have hden : Real.exp (π * |r|) * Real.exp (π * x * |r|) / 4 ≤
      ‖4 * σ * Complex.sinh (π * σ) * Complex.sinh (π * x * σ)‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have := mul_le_mul hs1 hs2 (by positivity) (norm_nonneg _)
    have h4 : 4 ≤ 4 * ‖σ‖ := by linarith
    calc Real.exp (π * |r|) * Real.exp (π * x * |r|) / 4
        = 4 * (Real.exp (π * |r|) / 4 * (Real.exp (π * x * |r|) / 4)) := by ring
      _ ≤ 4 * ‖σ‖ * (‖Complex.sinh (π * σ)‖ * ‖Complex.sinh (π * x * σ)‖) :=
          mul_le_mul h4 this (by positivity) (by positivity)
      _ = _ := by ring
  have hd0 : 0 < Real.exp (π * |r|) * Real.exp (π * x * |r|) / 4 := by positivity
  rw [fadF, norm_div, div_le_iff₀ (hd0.trans_le hden)]
  calc ‖cexp (-(I * u * σ))‖ ≤ Real.exp (H * |u.re|) * Real.exp (π * |r|) := hn
    _ = 4 * Real.exp (H * |u.re|) * Real.exp (-(π * x * |r|)) *
        (Real.exp (π * |r|) * Real.exp (π * x * |r|) / 4) := by
          rw [Real.exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The residue of `fadF x u` at `σ = im` (`m ≥ 1`, `mx < 1`):
`(σ − im)·fadF x u σ → −(−e^u)^m/(4πm·sin(πmx))`. -/
lemma tendsto_fadF_residue {x : ℝ} (hx : 0 < x) (u : ℂ) {m : ℕ} (hm : 1 ≤ m)
    (hmx : (m : ℝ) * x < 1) :
    Tendsto (fun σ ↦ (σ - m * I) * fadF x u σ) (𝓝[≠] ((m : ℂ) * I))
      (𝓝 (-(-cexp u) ^ m / (4 * π * m * (Real.sin (π * m * x) : ℂ)))) := by
  have hpi := Real.pi_pos
  set p : ℂ := (m : ℂ) * I
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD : HasDerivAt (fun σ : ℂ ↦ Complex.sinh (π * σ)) (π * (-1) ^ m) p := by
    have h : HasDerivAt (fun σ : ℂ ↦ Complex.sinh (π * σ)) (Complex.cosh (π * p) * (π * 1)) p :=
      (Complex.hasDerivAt_sinh (π * p)).comp p ((hasDerivAt_id p).const_mul (π : ℂ))
    have e : Complex.cosh (π * p) = (-1) ^ m := by
      rw [show (π : ℂ) * p = ((π * m : ℝ) : ℂ) * I by simp [p]; ring, Complex.cosh_mul_I,
        ← ofReal_cos, mul_comm, Real.cos_nat_mul_pi]; push_cast; ring
    rw [e] at h; exact h.congr_deriv (by ring)
  have hD0 : Complex.sinh (π * p) = 0 := by
    rw [show (π : ℂ) * p = ((m * π : ℝ) : ℂ) * I by simp [p]; ring, Complex.sinh_mul_I,
      ← ofReal_sin, Real.sin_nat_mul_pi]; simp
  have hsx : Complex.sinh (π * x * p) = (Real.sin (π * m * x) : ℂ) * I := by
    rw [show (π : ℂ) * x * p = ((π * m * x : ℝ) : ℂ) * I by simp [p]; ring, Complex.sinh_mul_I,
      ← ofReal_sin]
  have hsin : 0 < Real.sin (π * m * x) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith)
  have hp0 : p ≠ 0 := by simp [p]; omega
  have hpm1 : ((-1 : ℂ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have hsl : Tendsto (fun σ ↦ Complex.sinh (π * σ) / (σ - p)) (𝓝[≠] p)
      (𝓝 (π * (-1) ^ m)) := by
    refine hD.tendsto_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]; simp only [hD0, sub_zero]
  have hinv := hsl.inv₀ (by simp [hpi.ne'])
  have hG : ContinuousAt (fun σ : ℂ ↦ cexp (-(I * u * σ)) / (4 * σ * Complex.sinh (π * x * σ)))
      p := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [hsx]
    refine mul_ne_zero (mul_ne_zero (by norm_num) hp0) (mul_ne_zero ?_ I_ne_zero)
    exact_mod_cast hsin.ne'
  have := (hG.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  convert this.congr' ?_ using 2
  · rw [hsx]
    have e1 : cexp (-(I * u * p)) = cexp u ^ m := by
      rw [← Complex.exp_nat_mul]; congr 1; simp only [p]; ring_nf; rw [I_sq]; ring
    rw [e1, neg_pow]
    have hs0 : (Real.sin (π * m * x) : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    simp only [p]
    field_simp
    simp only [I_sq]
    linear_combination hpm1
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs3 : s - p ≠ 0 := sub_ne_zero.2 hs
    unfold fadF
    by_cases h0 : Complex.sinh (π * s) = 0
    · simp [h0]
    field_simp

/-- **Moving the line up by one**: for real `x > 0`, `|Im u| ≤ π` and `(n + 3/2)x < 1`, the line
`Im σ = n + ½` minus the line `Im σ = n + 3/2` is `2πi·Res_{σ = i(n+1)} = fadRes x u (n + 1)`. -/
theorem fadInt_sub_fadInt_succ {x : ℝ} (hx : 0 < x) {u : ℂ} (hu : |u.im| ≤ π) (n : ℕ)
    (hn : ((n : ℝ) + 3 / 2) * x < 1) :
    fadInt x u ((n : ℝ) + 1 / 2) - fadInt x u ((n : ℝ) + 3 / 2) = fadRes x u (n + 1) := by
  have hpi := Real.pi_pos
  set g : ℂ := (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I
  set p : ℂ := g + ((0 : ℝ) : ℂ) * 1 + ((1 / 2 : ℝ) : ℂ) * I
  have hp : p = ((n + 1 : ℕ) : ℂ) * I := by simp only [p, g]; push_cast; ring
  have hstrip : ∀ r t : ℝ, g + r * 1 + t * I = (r : ℂ) + (((n : ℝ) + 1 / 2 + t : ℝ) : ℂ) * I := by
    intro r t; simp only [g]; push_cast; ring
  have hres := tendsto_fadF_residue hx u (m := n + 1) (by omega) (by push_cast; nlinarith)
  rw [← hp] at hres
  have hd : ∀ r : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, g + r * 1 + t * I ≠ p →
      DifferentiableAt ℂ (fadF x u) (g + r * 1 + t * I) := by
    intro r t ht hne
    rw [hp, hstrip] at hne
    rw [hstrip]
    have him : ((r : ℂ) + (((n : ℝ) + 1 / 2 + t : ℝ) : ℂ) * I).im = n + 1 / 2 + t := by simp
    refine differentiableAt_fadF hx u (by rw [him]; linarith [ht.1])
      (by rw [him]; nlinarith [ht.2]) fun k hk ↦ ?_
    have h1 := congrArg Complex.re hk
    have h2 := congrArg Complex.im hk
    simp at h1 h2
    have b1 : (n : ℤ) < k := by
      have : (n : ℝ) < k := by linarith [ht.1]
      exact_mod_cast this
    have b2 : k < (n : ℤ) + 2 := by
      have : (k : ℝ) < n + 2 := by linarith [ht.2]
      exact_mod_cast this
    have hk1 : k = (n : ℤ) + 1 := by omega
    rw [hk1] at h2
    push_cast at h2
    refine hne ?_
    rw [h1]
    have ht2 : t = 1 / 2 := by linarith
    rw [ht2]; push_cast; ring
  have hloc : ∀ᶠ y in 𝓝[≠] p, DifferentiableAt ℂ (fadF x u) y := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with y hy1 hy2
    rw [mem_ball, dist_eq_norm, hp] at hy1
    have him := abs_im_le_norm (y - ((n + 1 : ℕ) : ℂ) * I)
    rw [sub_im] at him
    simp only [mul_im, natCast_re, I_im, natCast_im, I_re, mul_zero, add_zero, mul_one] at him
    have a1 := (abs_lt.1 (him.trans_lt hy1))
    push_cast at a1
    refine differentiableAt_fadF hx u (by linarith) (by nlinarith) fun k hk ↦ ?_
    rw [hk] at a1
    simp at a1
    have b1 : (n : ℤ) < k := by
      have : (n : ℝ) < k := by linarith
      exact_mod_cast this
    have b2 : k < (n : ℤ) + 2 := by
      have : (k : ℝ) < n + 2 := by linarith
      exact_mod_cast this
    have hk1 : k = (n : ℤ) + 1 := by omega
    refine hy2 ?_
    rw [Set.mem_singleton_iff, hk, hp, hk1]; push_cast; ring
  have hb : ∀ r : ℝ, max 1 (1 / x) ≤ |r| → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fadF x u (g + r * 1 + t * I)‖ ≤
        4 * Real.exp (((n : ℝ) + 3 / 2) * |u.re|) * Real.exp (-(π * x * |r|)) := by
    intro r hr t ht
    rw [hstrip]
    have hr1 : 1 ≤ |r| := (le_max_left _ _).trans hr
    have hrx : 1 ≤ x * |r| := by
      have h := (le_max_right _ _).trans hr
      rw [div_le_iff₀ hx] at h; linarith
    exact norm_fadF_le_far hx hu hr1 hrx (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨-, -, h⟩ := integral_line_sub_strip_exp (f := fadF x u) (g := g) (e := 1) (w := I)
    (T := 1) (rp := 0) (tp := 1 / 2) (κ := π * x) (by simp) (by norm_num) (by norm_num)
    (by positivity) hd hloc hres hb
  have eT : g + ((1 : ℝ) : ℂ) * I = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) * I := by
    simp only [g]; push_cast; ring
  rw [eT] at h
  simp only [g] at h
  rw [fadInt_eq_line, fadInt_eq_line]
  push_cast at h ⊢
  rw [h, fadRes]
  have hs : (Real.sin (π * ((n + 1 : ℕ) : ℝ) * x) : ℂ) ≠ 0 := by
    have : 0 < Real.sin (π * ((n + 1 : ℕ) : ℝ) * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by push_cast; nlinarith)
    exact_mod_cast this.ne'
  push_cast at hs ⊢
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp
  ring

/-- **Moving the line up across `M` poles**: for real `x > 0`, `|Im u| ≤ π` and `(M + ½)x < 1`,
`fadInt x u ½ = fadInt x u (M + ½) + Σ_{m=1}^{M} fadRes x u m`. -/
theorem fadInt_half_eq_sum {x : ℝ} (hx : 0 < x) {u : ℂ} (hu : |u.im| ≤ π) (M : ℕ)
    (hM : ((M : ℝ) + 1 / 2) * x < 1) :
    fadInt x u (1 / 2) =
      fadInt x u ((M : ℝ) + 1 / 2) + ∑ n ∈ Finset.range M, fadRes x u (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : ((M : ℝ) + 1 / 2) * x < 1 := by push_cast at hM; nlinarith
    have h2 : ((M : ℝ) + 3 / 2) * x < 1 := by push_cast at hM; linarith
    have hs := fadInt_sub_fadInt_succ hx hu M h2
    rw [ih h1, Finset.sum_range_succ,
      show (((M + 1 : ℕ) : ℝ) + 1 / 2) = (M : ℝ) + 3 / 2 by push_cast; ring]
    linear_combination hs

/-- **The line `Im σ = h` far up**: for real `x > 0`, `|Im u| ≤ π`, `h > 0` with `sin²(πh) = 1`
(e.g. `h ∈ ℕ + ½`) and `0 < s ≤ |sin(πxh)|`, `‖fadInt x u h‖ ≤ e^{h·Re u}·2/(πxhs)`. -/
theorem norm_fadInt_le_of_sin {x : ℝ} (hx : 0 < x) {u : ℂ} (hu : |u.im| ≤ π) {h s : ℝ}
    (hh : 0 < h) (hsin : Real.sin (π * h) ^ 2 = 1) (hs : 0 < s)
    (hsx : s ≤ |Real.sin (π * x * h)|) :
    ‖fadInt x u h‖ ≤ Real.exp (h * u.re) * (2 / (π * x * h * s)) := by
  have hpi := Real.pi_pos
  have hs1 : s ≤ 1 := hsx.trans (Real.abs_sin_le_one _)
  have hb : ∀ t : ℝ, ‖cexp (-(I * u * (t + h * I))) / fadDen x h t‖ ≤
      Real.exp (h * u.re) / (h * s) * Real.exp (-((π * x) * |t|)) := by
    intro t
    have hn : ‖cexp (-(I * u * (t + h * I)))‖ ≤ Real.exp (h * u.re) * Real.exp (π * |t|) := by
      rw [norm_cexp_fad, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := abs_mul u.im t
      nlinarith [le_abs_self (u.im * t), abs_nonneg t]
    have hσ : h ≤ ‖(t : ℂ) + h * I‖ := by
      have := abs_im_le_norm ((t : ℂ) + h * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero,
        add_zero, zero_add] at this
      rwa [abs_of_pos hh] at this
    have hc1 : Real.exp (π * |t|) / 2 ≤ ‖Complex.sinh (π * (t + h * I))‖ := by
      rw [show (π : ℂ) * (t + h * I) = ((π * t : ℝ) : ℂ) + ((π * h : ℝ) : ℂ) * I by
        push_cast; ring]
      have e := norm_sinh_add_mul_I_sq (π * t) (π * h)
      rw [hsin, ← Real.cosh_sq] at e
      have h2 := exp_abs_le_two_cosh (π * t)
      rw [abs_mul, abs_of_pos hpi] at h2
      have hc := Real.cosh_pos (π * t)
      have : Real.cosh (π * t) ≤ ‖Complex.sinh (((π * t : ℝ) : ℂ) + ((π * h : ℝ) : ℂ) * I)‖ := by
        nlinarith [norm_nonneg (Complex.sinh (((π * t : ℝ) : ℂ) + ((π * h : ℝ) : ℂ) * I))]
      linarith
    have hc2 : s * (Real.exp (π * x * |t|) / 2) ≤ ‖Complex.sinh (π * x * (t + h * I))‖ := by
      rw [show (π : ℂ) * x * (t + h * I) = ((π * x * t : ℝ) : ℂ) + ((π * x * h : ℝ) : ℂ) * I by
        push_cast; ring]
      have e := norm_sinh_add_mul_I_sq (π * x * t) (π * x * h)
      have hss : s ^ 2 ≤ Real.sin (π * x * h) ^ 2 := by
        rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ hs.le hsx 2
      have hcs := Real.cosh_sq (π * x * t)
      have h2 := exp_abs_le_two_cosh (π * x * t)
      rw [abs_mul, abs_mul, abs_of_pos hpi, abs_of_pos hx] at h2
      have hc := Real.cosh_pos (π * x * t)
      set N := ‖Complex.sinh (((π * x * t : ℝ) : ℂ) + ((π * x * h : ℝ) : ℂ) * I)‖
      have hN : s * Real.cosh (π * x * t) ≤ N := by
        have hsq : (s * Real.cosh (π * x * t)) ^ 2 ≤ N ^ 2 := by
          rw [e, mul_pow, hcs]
          nlinarith [mul_nonneg (sq_nonneg (Real.sinh (π * x * t)))
            (show 0 ≤ 1 - s ^ 2 by nlinarith)]
        nlinarith [norm_nonneg (Complex.sinh (((π * x * t : ℝ) : ℂ) + ((π * x * h : ℝ) : ℂ) * I))]
      nlinarith
    have hden : h * s * (Real.exp (π * |t|) * Real.exp (π * x * |t|)) ≤ ‖fadDen x h t‖ := by
      rw [fadDen, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      have a := mul_le_mul hc1 hc2 (by positivity) (norm_nonneg _)
      calc h * s * (Real.exp (π * |t|) * Real.exp (π * x * |t|))
          = (4 * h) * (Real.exp (π * |t|) / 2 * (s * (Real.exp (π * x * |t|) / 2))) := by ring
        _ ≤ (4 * ‖(t : ℂ) + h * I‖) *
            (‖Complex.sinh (π * (t + h * I))‖ * ‖Complex.sinh (π * x * (t + h * I))‖) :=
          mul_le_mul (by linarith) a (by positivity) (by positivity)
        _ = _ := by ring
    have hd0 : 0 < h * s * (Real.exp (π * |t|) * Real.exp (π * x * |t|)) := by positivity
    rw [norm_div, div_le_iff₀ (hd0.trans_le hden)]
    calc ‖cexp (-(I * u * (t + h * I)))‖ ≤ Real.exp (h * u.re) * Real.exp (π * |t|) := hn
      _ = Real.exp (h * u.re) / (h * s) * Real.exp (-((π * x) * |t|)) *
          (h * s * (Real.exp (π * |t|) * Real.exp (π * x * |t|))) := by
            rw [Real.exp_neg]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have ha : 0 < π * x := by positivity
  have hg := (integrable_exp_neg_mul_abs ha).const_mul (Real.exp (h * u.re) / (h * s))
  calc ‖fadInt x u h‖ ≤ ∫ t : ℝ, Real.exp (h * u.re) / (h * s) * Real.exp (-((π * x) * |t|)) :=
        norm_integral_le_of_norm_le hg (Eventually.of_forall hb)
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_mul_abs ha]; field_simp

end QSeries.Analytic
