module

public import QSeries.Analytic.DawsonAux
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# The scaled complementary error function and Dawson's function over `ℂ`

`erfcx w = e^{w²}·erfc(w)`, defined for every `w ∈ ℂ` by `(2/√π)∫₀^∞ e^{−t²−2wt} dt`.

* `integral_exp_neg_sq_add`: `∫₀^∞ e^{−(t+c)²} dt = √π/2 − c∫₀¹ e^{−c²u²} du` for `c ∈ ℂ`
  (the shift of the half line to `c + [0, ∞)`), proved by differentiating along `λc`;
* `erfcx_eq`: `erfcx w = e^{w²}(1 − (2/√π)·w∫₀¹ e^{−w²u²} du)`, so `erfcx` is continuous
  (`continuous_erfcx`);
* `dawson_eq_erfcx`: `x∫₀¹ e^{−x²(1−u²)} du = −i(√π/2)e^{−x²} + i(√π/2)·erfcx(ix)`;
* `norm_erfcx_sub_le`: for `Re w ≥ 0`, `w ≠ 0`:
  `‖erfcx w − 1/(√π w)‖ ≤ C/‖w‖²` (two integrations by parts).
-/

@[expose] public section

open Filter Topology MeasureTheory Set Complex
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- `erfcx w = e^{w²} erfc(w) = (2/√π)∫₀^∞ e^{−t²−2wt} dt`. -/
def erfcx (w : ℂ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 - 2 * w * t)

lemma pi_cpow_half_eq : (π : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hhalf, ← ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]

lemma sqrt_pi_ofReal_ne : ((√π : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'

/-- A continuous function bounded by `C e^{−t²/2}` is integrable. -/
lemma integrable_of_gauss_dom {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ t, ‖f t‖ ≤ C * Real.exp (-(1 / 2) * t ^ 2)) : Integrable f :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
    hf.aestronglyMeasurable (ae_of_all _ hC)

lemma tendsto_of_gauss_dom {f : ℝ → ℂ} {C : ℝ}
    (hC : ∀ t, ‖f t‖ ≤ C * Real.exp (-(1 / 2) * t ^ 2)) : Tendsto f atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ C * Real.exp (-(1 / 2) * t ^ 2)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)
    exact (tendsto_neg_atTop_atBot.comp this).congr fun t ↦ by simp only [Function.comp]; ring
  rw [mul_zero] at h
  exact squeeze_zero_norm hC h

/-! ### The shift of the half line -/

lemma norm_cexp_neg_sq_add_le (t l : ℝ) (c : ℂ) :
    ‖cexp (-((t : ℂ) + l * c) ^ 2)‖ ≤ Real.exp (l ^ 2 * ‖c‖ ^ 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hre : (-((t : ℂ) + l * c) ^ 2).re = -((t + l * c.re) ^ 2 - (l * c.im) ^ 2) := by
    simp [sq]
  have hn : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hre, hn]
  nlinarith [sq_nonneg (t + 2 * l * c.re)]

lemma hasDerivAt_cexp_neg_sq_add (t : ℝ) (c : ℂ) (l : ℝ) :
    HasDerivAt (fun l : ℝ ↦ cexp (-((t : ℂ) + l * c) ^ 2))
      (-2 * c * ((t : ℂ) + l * c) * cexp (-((t : ℂ) + l * c) ^ 2)) l := by
  have h1 : HasDerivAt (fun l : ℝ ↦ (l : ℂ)) 1 l := (hasDerivAt_id l).ofReal_comp
  have h2 := (((h1.mul_const c).const_add (t : ℂ)).pow 2).neg.cexp
  convert h2 using 1
  simp only [Pi.pow_apply, Pi.neg_apply]; push_cast; ring

/-- `∫₀^∞ −2c(t+λc)e^{−(t+λc)²} dt = −c e^{−(λc)²}` and the derivative of `∫₀^∞ e^{−(t+λc)²} dt`
in `λ`. -/
lemma hasDerivAt_integral_cexp_neg_sq_add (c : ℂ) (l₀ : ℝ) :
    HasDerivAt (fun l : ℝ ↦ ∫ t in Ioi (0 : ℝ), cexp (-((t : ℂ) + l * c) ^ 2))
      (-c * cexp (-((l₀ : ℂ) * c) ^ 2)) l₀ := by
  set Λ := |l₀| + 1
  set γ := ‖c‖
  set bound : ℝ → ℝ := fun t ↦
    2 * γ * Real.exp (Λ ^ 2 * γ ^ 2) * (t * Real.exp (-(1 / 2) * t ^ 2)) +
      2 * γ * Real.exp (Λ ^ 2 * γ ^ 2) * (Λ * γ) * Real.exp (-(1 / 2) * t ^ 2)
  have hbint : Integrable bound :=
    ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).add
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)
  have hcont : ∀ l : ℝ, Continuous (fun t : ℝ ↦ cexp (-((t : ℂ) + l * c) ^ 2)) := by
    intro l; fun_prop
  have hcont' : ∀ l : ℝ, Continuous
      (fun t : ℝ ↦ -2 * c * ((t : ℂ) + l * c) * cexp (-((t : ℂ) + l * c) ^ 2)) := by
    intro l; fun_prop
  have hint0 : ∀ l : ℝ, Integrable (fun t : ℝ ↦ cexp (-((t : ℂ) + l * c) ^ 2)) :=
    fun l ↦ integrable_of_gauss_dom (hcont l) (norm_cexp_neg_sq_add_le · l c)
  have hball : ∀ l ∈ Metric.ball l₀ 1, l ^ 2 ≤ Λ ^ 2 := by
    intro l hl
    rw [Metric.mem_ball, Real.dist_eq] at hl
    have : |l| ≤ Λ := by
      have := abs_sub_abs_le_abs_sub l l₀
      simp only [Λ]; linarith
    calc l ^ 2 = |l| ^ 2 := (sq_abs l).symm
      _ ≤ Λ ^ 2 := pow_le_pow_left₀ (abs_nonneg l) this 2
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := bound) (F := fun (l : ℝ) (t : ℝ) ↦ cexp (-((t : ℂ) + l * c) ^ 2))
    (F' := fun (l : ℝ) (t : ℝ) ↦ -2 * c * ((t : ℂ) + l * c) * cexp (-((t : ℂ) + l * c) ^ 2))
    (x₀ := l₀) (Metric.ball_mem_nhds l₀ one_pos)
    (Eventually.of_forall fun l ↦ (hcont l).aestronglyMeasurable)
    (hint0 l₀).integrableOn (hcont' l₀).aestronglyMeasurable ?_ hbint.integrableOn
    (ae_of_all _ fun t l _ ↦ hasDerivAt_cexp_neg_sq_add t c l)
  · obtain ⟨hint', hderiv⟩ := hd
    convert hderiv using 1
    -- evaluate the integral of the derivative
    have hf : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ c * cexp (-((t : ℂ) + l₀ * c) ^ 2))
        (-2 * c * ((t : ℂ) + l₀ * c) * cexp (-((t : ℂ) + l₀ * c) ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have h2 := (((h1.add_const ((l₀ : ℂ) * c)).pow 2).neg.cexp).const_mul c
      convert h2 using 1
      simp only [Pi.pow_apply, Pi.neg_apply]; push_cast; ring
    have htend : Tendsto (fun t : ℝ ↦ c * cexp (-((t : ℂ) + l₀ * c) ^ 2)) atTop (𝓝 0) := by
      refine tendsto_of_gauss_dom (C := γ * Real.exp (l₀ ^ 2 * γ ^ 2)) fun t ↦ ?_
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_cexp_neg_sq_add_le t l₀ c) (norm_nonneg c)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hf hint' htend]
    simp
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht l hl ↦ ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    have hl2 := hball l hl
    have hγ := norm_nonneg c
    have hlΛ : |l| ≤ Λ := by
      have := Real.sqrt_le_sqrt hl2
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at this
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖(t : ℂ) + l * c‖ ≤ t + Λ * γ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      gcongr
    have h2 := norm_cexp_neg_sq_add_le t l c
    have h3 : Real.exp (l ^ 2 * γ ^ 2) ≤ Real.exp (Λ ^ 2 * γ ^ 2) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl2 (sq_nonneg γ))
    have hn2 : ‖(-2 : ℂ)‖ = 2 := by rw [norm_neg, Complex.norm_ofNat]
    rw [hn2]
    calc 2 * γ * ‖(t : ℂ) + l * c‖ * ‖cexp (-((t : ℂ) + l * c) ^ 2)‖
        ≤ 2 * γ * (t + Λ * γ) * (Real.exp (Λ ^ 2 * γ ^ 2) * Real.exp (-(1 / 2) * t ^ 2)) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
      _ = bound t := by simp only [bound]; ring

/-- **The shifted half line**: `∫₀^∞ e^{−(t+c)²} dt = √π/2 − c∫₀¹ e^{−c²u²} du` for `c ∈ ℂ`. -/
theorem integral_exp_neg_sq_add (c : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-((t : ℂ) + c) ^ 2) =
      ((√π : ℝ) : ℂ) / 2 - c * ∫ u in (0 : ℝ)..1, cexp (-c ^ 2 * (u : ℂ) ^ 2) := by
  set A : ℝ → ℂ := fun l ↦ ∫ t in Ioi (0 : ℝ), cexp (-((t : ℂ) + l * c) ^ 2)
  set B : ℝ → ℂ := fun l ↦ ((√π : ℝ) : ℂ) / 2 - c * ∫ s in (0 : ℝ)..l, cexp (-c ^ 2 * (s : ℂ) ^ 2)
  have hgc : Continuous (fun s : ℝ ↦ cexp (-c ^ 2 * (s : ℂ) ^ 2)) := by fun_prop
  have hB : ∀ l : ℝ, HasDerivAt B (-c * cexp (-((l : ℂ) * c) ^ 2)) l := by
    intro l
    have h := ((hgc.integral_hasStrictDerivAt 0 l).hasDerivAt.const_mul c).const_sub
      (((√π : ℝ) : ℂ) / 2)
    convert h using 1
    rw [show -((l : ℂ) * c) ^ 2 = -c ^ 2 * (l : ℂ) ^ 2 by ring]
    ring
  have hD : ∀ l : ℝ, HasDerivAt (fun l ↦ A l - B l) 0 l := by
    intro l
    have := (hasDerivAt_integral_cexp_neg_sq_add c l).sub (hB l)
    convert this using 1
    exact (sub_self _).symm
  have hconst := is_const_of_deriv_eq_zero (f := fun l ↦ A l - B l)
    (fun l ↦ (hD l).differentiableAt) (fun l ↦ (hD l).deriv) 1 0
  have hA0 : A 0 = ((√π : ℝ) : ℂ) / 2 := by
    simp only [A]
    have := integral_gaussian_complex_Ioi (b := 1) (by norm_num)
    simp only [neg_mul, one_mul, div_one] at this
    rw [pi_cpow_half_eq] at this
    simpa using this
  have hB0 : B 0 = ((√π : ℝ) : ℂ) / 2 := by simp [B]
  simp only [hA0, hB0, sub_self] at hconst
  have h1 : A 1 = B 1 := sub_eq_zero.1 hconst
  simpa [A, B] using h1

/-! ### `erfcx` -/

lemma norm_cexp_neg_sq_sub_le (w : ℂ) (t : ℝ) :
    ‖cexp (-(t : ℂ) ^ 2 - 2 * w * t)‖ ≤ Real.exp (2 * ‖w‖ ^ 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  have h := norm_cexp_neg_sq_add_le t 1 w
  have e : cexp (-(t : ℂ) ^ 2 - 2 * w * t) =
      cexp (w ^ 2) * cexp (-((t : ℂ) + (1 : ℝ) * w) ^ 2) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp]
  have : (w ^ 2).re ≤ ‖w‖ ^ 2 := by
    rw [sq, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg w.im]
  calc Real.exp (w ^ 2).re * ‖cexp (-((t : ℂ) + (1 : ℝ) * w) ^ 2)‖
      ≤ Real.exp (‖w‖ ^ 2) * (Real.exp ((1 : ℝ) ^ 2 * ‖w‖ ^ 2) * Real.exp (-(1 / 2) * t ^ 2)) :=
        mul_le_mul (Real.exp_le_exp.2 this) h (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [one_pow, one_mul, ← mul_assoc, ← Real.exp_add]; ring_nf

/-- `erfcx w = e^{w²}(1 − (2/√π)·w∫₀¹ e^{−w²u²} du)`. -/
theorem erfcx_eq (w : ℂ) :
    erfcx w = cexp (w ^ 2) *
      (1 - 2 / ((√π : ℝ) : ℂ) * (w * ∫ u in (0 : ℝ)..1, cexp (-w ^ 2 * (u : ℂ) ^ 2))) := by
  have e : ∀ t : ℝ, cexp (-(t : ℂ) ^ 2 - 2 * w * t) = cexp (w ^ 2) * cexp (-((t : ℂ) + w) ^ 2) := by
    intro t; rw [← Complex.exp_add]; congr 1; ring
  rw [erfcx]
  simp_rw [e]
  rw [integral_const_mul, integral_exp_neg_sq_add]
  have := sqrt_pi_ofReal_ne
  field_simp

lemma continuous_erfcx : Continuous erfcx := by
  have h : Continuous (fun w : ℂ ↦ ∫ u in (0 : ℝ)..1, cexp (-w ^ 2 * (u : ℂ) ^ 2)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have e : erfcx = fun w ↦ cexp (w ^ 2) *
      (1 - 2 / ((√π : ℝ) : ℂ) * (w * ∫ u in (0 : ℝ)..1, cexp (-w ^ 2 * (u : ℂ) ^ 2))) :=
    funext erfcx_eq
  rw [e]
  fun_prop

/-- **Dawson's function through `erfcx`**:
`x∫₀¹ e^{−x²(1−u²)} du = −i(√π/2)e^{−x²} + i(√π/2)·erfcx(ix)`. -/
theorem dawson_eq_erfcx (x : ℂ) :
    x * ∫ u in (0 : ℝ)..1, cexp (-(x ^ 2) * (1 - (u : ℂ) ^ 2)) =
      -I * (((√π : ℝ) : ℂ) / 2) * cexp (-(x ^ 2)) + I * (((√π : ℝ) : ℂ) / 2) * erfcx (I * x) := by
  rw [erfcx_eq]
  have hs := sqrt_pi_ofReal_ne
  have e1 : (I * x) ^ 2 = -(x ^ 2) := by rw [mul_pow, I_sq]; ring
  have e2 : ∀ u : ℝ, cexp (-(x ^ 2) * (1 - (u : ℂ) ^ 2)) =
      cexp (-(x ^ 2)) * cexp (-(I * x) ^ 2 * (u : ℂ) ^ 2) := by
    intro u; rw [← Complex.exp_add, e1]; congr 1; ring
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul, e1]
  field_simp
  linear_combination (2 * (x * ∫ (u : ℝ) in (0 : ℝ)..1, cexp (x ^ 2 * (u : ℂ) ^ 2))) * I_sq

/-! ### The asymptotic bound -/

/-- One integration by parts: for `Re w ≥ 0`, `w ≠ 0`,
`∫₀^∞ g(t)e^{−2wt} dt = g(0)/(2w) + (1/(2w))∫₀^∞ g′(t)e^{−2wt} dt`. -/
lemma integral_mul_exp_ibp {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hgi : IntegrableOn g (Ioi 0)) (hg'c : Continuous g') (hg'i : IntegrableOn g' (Ioi 0))
    (hg0 : Tendsto g atTop (𝓝 0)) {w : ℂ} (hw : 0 ≤ w.re) (hw0 : w ≠ 0) :
    ∫ t in Ioi (0 : ℝ), g t * cexp (-2 * w * t) =
      g 0 / (2 * w) + 1 / (2 * w) * ∫ t in Ioi (0 : ℝ), g' t * cexp (-2 * w * t) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  have hw2 : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  set v : ℝ → ℂ := fun t ↦ -cexp (-2 * w * t) / (2 * w) with hv_def
  have hv : ∀ t : ℝ, HasDerivAt v (cexp (-2 * w * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := ((h1.const_mul (-2 * w)).cexp.neg).div_const (2 * w)
    convert h2 using 1
    field_simp
  have hexp : ∀ t : ℝ, 0 ≤ t → ‖cexp (-2 * w * t)‖ ≤ 1 := by
    intro t ht
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-2 * w * (t : ℂ)).re = -2 * w.re * t := by simp
    rw [this]; nlinarith
  have hvn : ∀ t : ℝ, 0 ≤ t → ‖v t‖ ≤ 1 / (2 * ‖w‖) := by
    intro t ht
    simp only [hv_def]
    rw [norm_div, norm_neg, norm_mul, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (hexp t ht) (by positivity)
  have hcv' : Continuous (fun t : ℝ ↦ cexp (-2 * w * t)) := by fun_prop
  have hcv : Continuous v := by simp only [hv_def]; fun_prop
  have huv' : IntegrableOn (g * fun t : ℝ ↦ cexp (-2 * w * (t : ℂ))) (Ioi 0) := by
    refine hgi.norm.mono' (hgc.mul hcv').aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hexp t (le_of_lt ht))
  have hu'v : IntegrableOn (g' * v) (Ioi 0) := by
    refine (hg'i.norm.const_mul (1 / (2 * ‖w‖))).mono'
      (hg'c.mul hcv).aestronglyMeasurable.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    simp only [Pi.mul_apply, norm_mul]
    rw [mul_comm (1 / (2 * ‖w‖))]
    exact mul_le_mul_of_nonneg_left (hvn t (le_of_lt ht)) (norm_nonneg _)
  have h0 : Tendsto (g * v) (𝓝[>] 0) (𝓝 (g 0 * v 0)) :=
    ((hgc.mul hcv).tendsto 0).mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (g * v) atTop (𝓝 0) := by
    have h := hg0.norm.mul_const (1 / (2 * ‖w‖))
    rw [norm_zero, zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hvn t ht) (norm_nonneg _)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (fun t _ ↦ hg t) (fun t _ ↦ hv t)
    huv' hu'v h0 hinf
  rw [h]
  have e : ∀ t, g' t * v t = -(1 / (2 * w)) * (g' t * cexp (-2 * w * t)) := by
    intro t; simp only [hv_def]; field_simp
  simp_rw [e]
  rw [integral_const_mul]
  simp only [hv_def]
  field_simp
  simp

lemma norm_cexp_neg_sq (t : ℝ) : ‖cexp (-(t : ℂ) ^ 2)‖ = Real.exp (-t ^ 2) := by
  rw [show -(t : ℂ) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

lemma exp_neg_sq_le (t : ℝ) : Real.exp (-t ^ 2) ≤ Real.exp (-(1 / 2) * t ^ 2) :=
  Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])

lemma exp_neg_sq_split (t : ℝ) :
    Real.exp (-t ^ 2) = Real.exp (-(1 / 2) * t ^ 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [← Real.exp_add]; ring_nf

/-- The terms of the asymptotic expansion: `e^{w²}erfc(w) = 1/(√π w) + O(|w|^{−2})` for
`Re w ≥ 0`. -/
theorem norm_erfcx_sub_le : ∃ C : ℝ, ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 →
    ‖erfcx w - 1 / (((√π : ℝ) : ℂ) * w)‖ ≤ C / ‖w‖ ^ 2 := by
  set g0 : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2) with hg0
  set g1 : ℝ → ℂ := fun t ↦ -2 * (t : ℂ) * cexp (-(t : ℂ) ^ 2) with hg1
  set g2 : ℝ → ℂ := fun t ↦ (4 * (t : ℂ) ^ 2 - 2) * cexp (-(t : ℂ) ^ 2) with hg2
  have hd0 : ∀ t, HasDerivAt g0 (g1 t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.pow 2).neg.cexp
    convert h2 using 1
    simp only [hg1, Pi.pow_apply, Pi.neg_apply]; push_cast; ring
  have hd1 : ∀ t, HasDerivAt g1 (g2 t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.const_mul (-2 : ℂ)).mul (hd0 t)
    convert h2 using 1
    simp only [hg2, hg1]; ring
  have hc0 : Continuous g0 := by simp only [hg0]; fun_prop
  have hc1 : Continuous g1 := by simp only [hg1]; fun_prop
  have hc2 : Continuous g2 := by simp only [hg2]; fun_prop
  have hb0 : ∀ t, ‖g0 t‖ ≤ 1 * Real.exp (-(1 / 2) * t ^ 2) := by
    intro t; rw [one_mul]; simp only [hg0]; rw [norm_cexp_neg_sq]; exact exp_neg_sq_le t
  have hb1 : ∀ t, ‖g1 t‖ ≤ 4 * Real.exp (-(1 / 2) * t ^ 2) := by
    intro t
    simp only [hg1]
    rw [norm_mul, norm_mul, norm_cexp_neg_sq, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, exp_neg_sq_split]
    have h := mul_exp_neg_mul_sq_le (by norm_num : (0 : ℝ) < 1 / 2) |t|
    rw [sq_abs] at h
    have hs : 1 / √(1 / 2 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
      have : (1 / 2 : ℝ) ≤ √(1 / 2) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hE := (Real.exp_pos (-(1 / 2) * t ^ 2)).le
    nlinarith [mul_le_mul_of_nonneg_right (h.trans hs) hE]
  have hb2 : ∀ t, ‖g2 t‖ ≤ 10 * Real.exp (-(1 / 2) * t ^ 2) := by
    intro t
    simp only [hg2]
    rw [norm_mul, norm_cexp_neg_sq]
    have h1 : ‖4 * (t : ℂ) ^ 2 - 2‖ ≤ 4 * t ^ 2 + 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_ofNat,
        Complex.norm_ofNat]
    have h2 := sq_mul_exp_neg_mul_sq_le (by norm_num : (0 : ℝ) < 1) t
    have h3 := exp_neg_sq_le t
    simp only [neg_mul, one_mul] at h2
    rw [show -(1 / 2 : ℝ) * t ^ 2 = -(1 / 2 * t ^ 2) by ring]
    rw [show -(1 / 2 : ℝ) * t ^ 2 = -(1 / 2 * t ^ 2) by ring] at h3
    have hE := (Real.exp_pos (-t ^ 2)).le
    calc ‖4 * (t : ℂ) ^ 2 - 2‖ * Real.exp (-t ^ 2) ≤ (4 * t ^ 2 + 2) * Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 hE
      _ = 4 * (t ^ 2 * Real.exp (-t ^ 2)) + 2 * Real.exp (-t ^ 2) := by ring
      _ ≤ 4 * (2 / 1 * Real.exp (-(1 / 2 * t ^ 2))) + 2 * Real.exp (-(1 / 2 * t ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hi0 := (integrable_of_gauss_dom hc0 hb0).integrableOn (s := Ioi 0)
  have hi1 := (integrable_of_gauss_dom hc1 hb1).integrableOn (s := Ioi 0)
  have hi2 := integrable_of_gauss_dom hc2 hb2
  refine ⟨(∫ t in Ioi (0 : ℝ), ‖g2 t‖) / (2 * √π), fun w hw hw0 ↦ ?_⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have ibp1 := integral_mul_exp_ibp hd0 hi0 hc1 hi1 (tendsto_of_gauss_dom hb0) hw hw0
  have ibp2 := integral_mul_exp_ibp hd1 hi1 hc2 hi2.integrableOn (tendsto_of_gauss_dom hb1) hw hw0
  have e : ∀ t : ℝ, cexp (-(t : ℂ) ^ 2 - 2 * w * t) = g0 t * cexp (-2 * w * t) := by
    intro t; simp only [hg0]; rw [← Complex.exp_add]; congr 1; ring
  have hval : erfcx w - 1 / (((√π : ℝ) : ℂ) * w) =
      1 / (2 * ((√π : ℝ) : ℂ) * w ^ 2) * ∫ t in Ioi (0 : ℝ), g2 t * cexp (-2 * w * t) := by
    rw [erfcx]
    simp_rw [e]
    rw [ibp1, ibp2]
    have hs := sqrt_pi_ofReal_ne
    simp only [hg0, hg1, ofReal_zero, mul_zero, zero_mul]
    field_simp
    simp
  rw [hval, norm_mul]
  have hint : ‖∫ t in Ioi (0 : ℝ), g2 t * cexp (-2 * w * t)‖ ≤ ∫ t in Ioi (0 : ℝ), ‖g2 t‖ := by
    refine norm_integral_le_of_norm_le hi2.norm.integrableOn ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-2 * w * (t : ℂ)).re = -2 * w.re * t := by simp
    rw [this]; nlinarith [le_of_lt (show (0 : ℝ) < t from ht)]
  have hn : ‖1 / (2 * ((√π : ℝ) : ℂ) * w ^ 2)‖ = 1 / (2 * √π * ‖w‖ ^ 2) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos), norm_pow]
  rw [hn]
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  calc 1 / (2 * √π * ‖w‖ ^ 2) * ‖∫ t in Ioi (0 : ℝ), g2 t * cexp (-2 * w * t)‖
      ≤ 1 / (2 * √π * ‖w‖ ^ 2) * ∫ t in Ioi (0 : ℝ), ‖g2 t‖ :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by field_simp

end QSeries.Analytic
