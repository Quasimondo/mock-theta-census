module

public import MockTheta.N74FUB
public import MockTheta.N46G0
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# v120 Theorem 123, Step 3: the move of `T₁` to the contour `L″`

Notation of v120: `t = −2πix`, `Λ(v) = fadInt x v (1/2)`,
`E₀(v) = e^{Λ(v)}·e^{−v²/(4t)}·e^{cv}` (`n74_f_E0`), holomorphic on the strip
`|Im v| < π(1 + Re x)`.

* `n74_f_re_div_t`: `Re(z/t) = (Re z·Im x − Im z·Re x)/(2π|x|²)`;
* `n74_f_E0_le`: a Gaussian majorant `|E₀(v)| ≤ M·e^{−αRe(v)² + β|Re v|}` on `Re v ≤ 0`,
  `|Im v| ≤ π`, `α = Im x/(8π|x|²)` (for fixed `x`; it is used only for integrability and for the
  vanishing of the left side of the rectangles);
* `n74_f_T1_cauchy`: Cauchy's theorem on the half-strip `Re v ≤ 0`, `−π ≤ Im v ≤ 2π/3`:
  `∫_{−∞}^0 E₀(s − iπ) ds = ∫_{−∞}^0 E₀(s + 2πi/3) ds − i·∫_{−π}^{2π/3} E₀(iy) dy`, i.e. `T₁` of
  the text is the integral over `L″`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N49 MockTheta.N46

variable {x : ℂ}

/-- `E₀(v) = e^{Λ(v)}·e^{−v²/(4t)}·e^{cv}`. -/
def n74_f_E0 (x : ℂ) (c : ℝ) (v : ℂ) : ℂ :=
  cexp (fadInt x v (1 / 2)) * cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) * cexp (c * v)

lemma n74_f_re_div_t (hx0 : x ≠ 0) (z : ℂ) :
    (z / (-2 * π * I * x)).re = (z.re * x.im - z.im * x.re) / (2 * π * normSq x) := by
  have hn : normSq x ≠ 0 := (normSq_pos.2 hx0).ne'
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have ht_re : (-2 * π * I * x).re = 2 * π * x.im := by simp
  have ht_im : (-2 * π * I * x).im = -(2 * π * x.re) := by simp
  have hnt : normSq (-2 * π * I * x) = 4 * π ^ 2 * normSq x := by
    simp only [normSq_mul, normSq_neg, normSq_I, normSq_ofReal]
    rw [show normSq 2 = 4 by simp [normSq]; norm_num]; ring
  rw [div_re, ht_re, ht_im, hnt]
  field_simp
  ring

lemma n74_f_strip_sub {v : ℂ} (hx : 0 < x.re) (hv : |v.im| ≤ π) :
    v ∈ {v : ℂ | |v.im| < π * (1 + x.re)} := by
  simp only [mem_ofPred_eq]; nlinarith [Real.pi_pos]

lemma n74_f_E0_diff (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) (c : ℝ) :
    DifferentiableOn ℂ (n74_f_E0 x c) {v : ℂ | |v.im| < π * (1 + x.re)} := by
  have h := differentiableOn_fadInt_v (c := 1 / 2) (by norm_num) (by norm_num) hx hcx
  unfold n74_f_E0
  have h2 : Differentiable ℂ fun v : ℂ ↦ cexp (-(v ^ 2 / (4 * (-2 * π * I * x)))) := by
    fun_prop
  have h3 : Differentiable ℂ fun v : ℂ ↦ cexp (c * v) := by fun_prop
  exact ((Complex.differentiable_exp.comp_differentiableOn h).mul h2.differentiableOn).mul
    h3.differentiableOn

/-- A Gaussian majorant for `E₀` on the left half of the closed strip (for fixed `x`). -/
theorem n74_f_E0_le (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3) (c : ℝ) :
    ∃ M β : ℝ, ∀ v : ℂ, v.re ≤ 0 → |v.im| ≤ π →
      ‖n74_f_E0 x c v‖ ≤ M * Real.exp (-(x.im / (8 * π * normSq x)) * v.re ^ 2 + β * |v.re|) := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, hUB⟩ := n74_f_UB_left
  have hn : 0 < normSq x := normSq_pos.2 hx0
  set t : ℂ := -2 * π * I * x with ht
  have htn : 0 < ‖t‖ := norm_pos_iff.2 (by rw [ht]; simp [hx0, Real.pi_ne_zero])
  refine ⟨C * Real.exp (π ^ 2 / 6 / ‖t‖) * Real.exp (π ^ 2 * |x.im| / (8 * π * normSq x)),
    π * |x.re| / (4 * π * normSq x) + |c|, fun v hre him ↦ ?_⟩
  have h1 := hUB x hx0 hx4 harg v hre him
  have hL : ‖cexp (-(Li2c (-cexp v)) / t)‖ ≤ Real.exp (π ^ 2 / 6 / ‖t‖) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    have hd : ‖-cexp v‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
    rw [norm_div, norm_neg, n49_Li2c_eq_Li2_disc hd]
    exact div_le_div_of_nonneg_right (n46_norm_Li2_le hd) htn.le
  have hG : ‖cexp (-(v ^ 2 / (4 * t)))‖ ≤
      Real.exp (-(x.im / (8 * π * normSq x)) * v.re ^ 2 + π ^ 2 * |x.im| / (8 * π * normSq x) +
        π * |x.re| / (4 * π * normSq x) * |v.re|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    rw [show -(v ^ 2 / (4 * t)) = (-(v ^ 2) / 4) / t by ring, n74_f_re_div_t hx0]
    have hre2 : (-(v ^ 2) / 4).re = -(v.re ^ 2 - v.im ^ 2) / 4 := by
      simp [sq]
    have him2 : (-(v ^ 2) / 4).im = -(v.re * v.im) / 2 := by
      simp [sq]; ring
    rw [hre2, him2]
    have hy2 : v.im ^ 2 ≤ π ^ 2 := by
      have := abs_le.1 him; nlinarith
    have hNp : 0 < 2 * π * normSq x := by positivity
    have eq : (-(v.re ^ 2 - v.im ^ 2) / 4 * x.im - -(v.re * v.im) / 2 * x.re) /
        (2 * π * normSq x) = -(x.im / (8 * π * normSq x)) * v.re ^ 2 +
          v.im ^ 2 * x.im / (8 * π * normSq x) + v.re * v.im * x.re / (4 * π * normSq x) := by
      field_simp; ring
    rw [eq]
    have h1 : v.im ^ 2 * x.im / (8 * π * normSq x) ≤ π ^ 2 * |x.im| / (8 * π * normSq x) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc v.im ^ 2 * x.im ≤ v.im ^ 2 * |x.im| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ π ^ 2 * |x.im| := mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
    have h2 : v.re * v.im * x.re / (4 * π * normSq x) ≤
        π * |x.re| / (4 * π * normSq x) * |v.re| := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : |v.re * v.im * x.re| ≤ π * |x.re| * |v.re| := by
        rw [abs_mul, abs_mul]
        calc |v.re| * |v.im| * |x.re| = (|v.re| * |x.re|) * |v.im| := by ring
          _ ≤ (|v.re| * |x.re|) * π := mul_le_mul_of_nonneg_left him (by positivity)
          _ = _ := by ring
      exact (le_abs_self _).trans this
    linarith
  have hc : ‖cexp (c * v)‖ ≤ Real.exp (|c| * |v.re|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    rw [re_ofReal_mul]
    exact (le_abs_self _).trans (abs_mul c v.re).le
  unfold n74_f_E0
  rw [norm_mul, norm_mul, ← ht]
  calc ‖cexp (fadInt x v (1 / 2))‖ * ‖cexp (-(v ^ 2 / (4 * t)))‖ * ‖cexp (c * v)‖
      ≤ (C * Real.exp (π ^ 2 / 6 / ‖t‖)) *
          Real.exp (-(x.im / (8 * π * normSq x)) * v.re ^ 2 +
            π ^ 2 * |x.im| / (8 * π * normSq x) + π * |x.re| / (4 * π * normSq x) * |v.re|) *
          Real.exp (|c| * |v.re|) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left hL hC)
    _ = _ := by
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- `e^{−αs² + β|s|} ≤ e^{β²/(2α)}·e^{−(α/2)s²}`. -/
lemma n74_f_gauss_le {α β : ℝ} (hα : 0 < α) (s : ℝ) :
    Real.exp (-α * s ^ 2 + β * |s|) ≤ Real.exp (β ^ 2 / (2 * α)) * Real.exp (-(α / 2) * s ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h : 0 ≤ (α / 2) * (|s| - β / α) ^ 2 := by positivity
  have e : (α / 2) * (|s| - β / α) ^ 2 = α / 2 * s ^ 2 - β * |s| + β ^ 2 / (2 * α) := by
    rw [sub_sq, sq_abs]; field_simp
  nlinarith

/-- Integrability on `Re v ≤ 0` along horizontal lines in the closed strip. -/
lemma n74_f_E0_integrableOn (hx0 : x ≠ 0) (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4)
    (harg : |arg x| ≤ π / 3) (c : ℝ) {y₀ : ℝ} (hy : |y₀| ≤ π) :
    IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c (s + y₀ * I)) (Iic 0) := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  obtain ⟨M, β, hM⟩ := n74_f_E0_le hx0 hx4 harg c
  set α := x.im / (8 * π * normSq x)
  have hα : 0 < α := div_pos hxi (by have := normSq_pos.2 hx0; positivity)
  have hcont : Continuous (fun s : ℝ ↦ n74_f_E0 x c (s + y₀ * I)) := by
    refine (n74_f_E0_diff hxr hcx c).continuousOn.comp_continuous (by fun_prop) fun s ↦ ?_
    exact n74_f_strip_sub hxr (by simpa using hy)
  refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := α / 2) (by positivity)).const_mul
    (|M| * Real.exp (β ^ 2 / (2 * α)))).integrableOn hcont.aestronglyMeasurable.restrict ?_
  refine (ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall fun s hs ↦ ?_)
  have h := hM (s + y₀ * I) (by simpa using hs) (by simpa using hy)
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
    zero_mul, add_zero] at h
  refine h.trans ?_
  calc M * Real.exp (-α * s ^ 2 + β * |s|) ≤ |M| * Real.exp (-α * s ^ 2 + β * |s|) :=
        mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le
    _ ≤ |M| * (Real.exp (β ^ 2 / (2 * α)) * Real.exp (-(α / 2) * s ^ 2)) :=
        mul_le_mul_of_nonneg_left (n74_f_gauss_le hα s) (abs_nonneg M)
    _ = _ := by ring

/-- **Step 3 of v120 Theorem 123** (the move of `T₁`): Cauchy's theorem on the half-strip
`Re v ≤ 0`, `−π ≤ Im v ≤ 2π/3`. -/
theorem n74_f_T1_cauchy (hx0 : x ≠ 0) (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4)
    (harg : |arg x| ≤ π / 3) (c : ℝ) :
    ∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I) =
      (∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (2 * π / 3 : ℝ) * I)) -
        I * ∫ y in (-π : ℝ)..(2 * π / 3), n74_f_E0 x c ((0 : ℝ) + y * I) := by
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  set f := n74_f_E0 x c
  -- the rectangles
  have hrect : ∀ R : ℝ, 0 ≤ R →
      (∫ s in (-R)..0, f (s + (-π : ℝ) * I)) - (∫ s in (-R)..0, f (s + (2 * π / 3 : ℝ) * I)) +
        I • (∫ y in (-π : ℝ)..(2 * π / 3), f ((0 : ℝ) + y * I)) -
        I • (∫ y in (-π : ℝ)..(2 * π / 3), f ((-R : ℝ) + y * I)) = 0 := fun R hR ↦ by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨-R, -π⟩ ⟨0, 2 * π / 3⟩ ?_
    · simpa using h
    refine (n74_f_E0_diff hxr hcx c).mono fun v hv ↦ n74_f_strip_sub hxr ?_
    have := (mem_reProdIm.1 hv).2
    simp only [uIcc_of_le (by linarith : (-π : ℝ) ≤ 2 * π / 3), mem_Icc] at this
    exact abs_le.2 ⟨this.1, by linarith⟩
  -- the limits
  have hb := (intervalIntegral_tendsto_integral_Iic (μ := volume) 0
    (n74_f_E0_integrableOn hx0 hxi hx4 harg c (y₀ := -π) (by simp [abs_of_pos hpi]))
    tendsto_neg_atTop_atBot)
  have ht := (intervalIntegral_tendsto_integral_Iic (μ := volume) 0
    (n74_f_E0_integrableOn hx0 hxi hx4 harg c (y₀ := 2 * π / 3)
      (by rw [abs_of_pos (by positivity)]; linarith)) tendsto_neg_atTop_atBot)
  -- the left side vanishes
  obtain ⟨M, β, hM⟩ := n74_f_E0_le hx0 hx4 harg c
  set α := x.im / (8 * π * normSq x)
  have hα : 0 < α := div_pos hxi (by have := normSq_pos.2 hx0; positivity)
  have hl : Tendsto (fun R : ℝ ↦ ∫ y in (-π : ℝ)..(2 * π / 3), f ((-R : ℝ) + y * I)) atTop
      (𝓝 0) := by
    have hbd : ∀ R : ℝ, 0 ≤ R → ‖∫ y in (-π : ℝ)..(2 * π / 3), f ((-R : ℝ) + y * I)‖ ≤
        |M| * Real.exp (-α * R ^ 2 + β * R) * |2 * π / 3 - -π| := fun R hR ↦ by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      rw [uIoc_of_le (by linarith)] at hy
      have h := hM ((-R : ℝ) + y * I) (by simp; linarith)
        (by simp; exact abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero, abs_neg, abs_of_nonneg hR, neg_sq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.exp_pos _).le)
    refine squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop 0) hbd) ?_
    have : Tendsto (fun R : ℝ ↦ Real.exp (-α * R ^ 2 + β * R)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h2 : Tendsto (fun R : ℝ ↦ R * (-α * R + β)) atTop atBot :=
        Tendsto.atTop_mul_atBot₀ tendsto_id (tendsto_atBot_add_const_right _ β
          (tendsto_id.const_mul_atTop_of_neg (by linarith)))
      exact h2.congr fun R ↦ by ring
    simpa using (this.const_mul |M|).mul_const |2 * π / 3 - -π|
  -- combine
  have hlim : Tendsto (fun R : ℝ ↦ (∫ s in (-R)..0, f (s + (-π : ℝ) * I)) -
      ((∫ s in (-R)..0, f (s + (2 * π / 3 : ℝ) * I)) -
        I * (∫ y in (-π : ℝ)..(2 * π / 3), f ((0 : ℝ) + y * I)) +
        I * (∫ y in (-π : ℝ)..(2 * π / 3), f ((-R : ℝ) + y * I)))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.mono (eventually_ge_atTop 0) fun R hR ↦ ?_)
    have := hrect R hR
    simp only [smul_eq_mul] at this
    linear_combination -this
  have hlim2 := hb.sub ((ht.sub (tendsto_const_nhds (x := I * ∫ y in (-π : ℝ)..(2 * π / 3),
    f ((0 : ℝ) + y * I)))).add (hl.const_mul I))
  rw [mul_zero, add_zero] at hlim2
  have := tendsto_nhds_unique hlim2 hlim
  linear_combination this

end MockTheta.N74
