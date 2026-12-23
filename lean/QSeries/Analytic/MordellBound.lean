module

public import QSeries.Analytic.QuadCauchy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A uniform bound for the Mordell integrals with the kernel `2cosh(aZ)/(2cosh Z − 1)`

For real `a` and `Re α > 0` let

  `L_a(α) = ∫₀^∞ e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1) du` (`mordellInt a α`).

These are the Mordell integrals in the transformation laws of the fifth-order mock theta
functions (`a = 3(r − ½)`, `r = 1/5, 2/5`). The kernel has its poles at `αu = ±πi/3 + 2πin`.

* `mordellInt_eq_turned`: the ray may be turned to `u = ρ(1 − iτ₀)`, `τ₀ = tan(θ/2)`,
  `θ = arg α`, on which `αu² ≥ 0` (`integral_ray_rotate`; no pole of the kernel lies between the
  rays, `two_cosh_sub_one_ne_zero`);
* `norm_two_cosh_sub_one_ge_sector`: `|2cosh Z − 1| ≥ e^{Re Z}/15` on the sector
  `|Im Z| ≤ Re Z`;
* `norm_mordellInt_le`: `|L_a(α)| ≤ 15·(2π/(3|α|))^{1/2}` for `|a| ≤ 1`, `Re α > 0`. The bound
  does not depend on `arg α`, so `α^{1/2}L_a(α)` is bounded on the whole right half-plane.

The constant `1/15` is not optimal (the minimum of `|2cosh Z − 1|e^{−Re Z}` on the sector is
about `0.6568`).

Source: `docs/addendum-v233.md`, Lemma P306 (c), of the mock-theta-census.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The kernel `2cosh(aZ)/(2cosh Z − 1)`. -/
def mordellKer (a : ℝ) (Z : ℂ) : ℂ := 2 * cosh (a * Z) / (2 * cosh Z - 1)

/-- The integrand `e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1)`. -/
def mordellIntegrand (a : ℝ) (α u : ℂ) : ℂ :=
  cexp (-(3 * α * u ^ 2 / 2)) * mordellKer a (α * u)

/-- The Mordell integral `∫₀^∞ e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1) du` (`Re α > 0`). -/
def mordellInt (a : ℝ) (α : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), mordellIntegrand a α u

/-! ### The kernel -/

lemma two_cosh_sub_one_eq (Z : ℂ) : 2 * cosh Z - 1 = cexp Z + cexp (-Z) - 1 := by
  rw [Complex.cosh]; ring

/-- The zeros of `2cosh Z − 1` are purely imaginary. -/
lemma two_cosh_sub_one_ne_zero {Z : ℂ} (hZ : Z.re ≠ 0) : 2 * cosh Z - 1 ≠ 0 := by
  intro h
  rw [two_cosh_sub_one_eq] at h
  have h1 : cexp Z * cexp (-Z) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h3 : cexp Z ^ 2 - cexp Z + 1 = 0 := by linear_combination cexp Z * h - h1
  have h2 : cexp Z ^ 3 = -1 := by linear_combination (cexp Z + 1) * h3
  have h4 := congrArg norm h2
  rw [norm_pow, Complex.norm_exp, norm_neg, norm_one] at h4
  have h5 : Real.exp (3 * Z.re) = 1 := by
    rw [← h4, ← Real.exp_nat_mul]; norm_num
  have := (Real.exp_eq_one_iff _).1 h5
  exact hZ (by linarith)

lemma norm_two_cosh_sub_one_ge (Z : ℂ) :
    Real.exp Z.re - Real.exp (-Z.re) - 1 ≤ ‖2 * cosh Z - 1‖ := by
  rw [two_cosh_sub_one_eq]
  have e : cexp Z = (cexp Z + cexp (-Z) - 1) - cexp (-Z) + 1 := by ring
  have h1 : ‖cexp Z‖ ≤ ‖cexp Z + cexp (-Z) - 1‖ + ‖cexp (-Z)‖ + ‖(1 : ℂ)‖ :=
    calc ‖cexp Z‖ = ‖(cexp Z + cexp (-Z) - 1) - cexp (-Z) + 1‖ := congrArg norm e
      _ ≤ ‖(cexp Z + cexp (-Z) - 1) - cexp (-Z)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖cexp Z + cexp (-Z) - 1‖ + ‖cexp (-Z)‖ + ‖(1 : ℂ)‖ :=
        add_le_add_left (norm_sub_le _ _) _
  rw [Complex.norm_exp, Complex.norm_exp, norm_one, Complex.neg_re] at h1
  linarith

/-- `|2cosh Z − 1| ≥ e^{Re Z}/3` for `Re Z ≥ 9/10`. -/
lemma norm_two_cosh_sub_one_ge_far {Z : ℂ} (hZ : 9 / 10 ≤ Z.re) :
    Real.exp Z.re / 3 ≤ ‖2 * cosh Z - 1‖ := by
  refine le_trans ?_ (norm_two_cosh_sub_one_ge Z)
  have h1 : 1 + Z.re + Z.re ^ 2 / 2 ≤ Real.exp Z.re :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have h2 : (2305 / 1000 : ℝ) ≤ Real.exp Z.re := by nlinarith
  rw [Real.exp_neg]
  have h3 : (Real.exp Z.re)⁻¹ ≤ (2305 / 1000 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
  norm_num at h3
  linarith

/-- `|2cosh Z − 1| ≥ 19/100` for `|Im Z| ≤ Re Z ≤ 9/10`. -/
lemma norm_two_cosh_sub_one_ge_near {Z : ℂ} (h1 : Z.re ≤ 9 / 10) (h2 : |Z.im| ≤ Z.re) :
    19 / 100 ≤ ‖2 * cosh Z - 1‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [two_cosh_sub_one_eq]
  simp only [Complex.sub_re, Complex.add_re, Complex.exp_re, Complex.neg_re, Complex.neg_im,
    Real.cos_neg, Complex.one_re]
  have hc : 1 - Z.im ^ 2 / 2 ≤ Real.cos Z.im := Real.one_sub_sq_div_two_le_cos
  have h0 : 0 ≤ Z.re := (abs_nonneg _).trans h2
  have hi : Z.im ^ 2 ≤ 81 / 100 := by
    have := abs_le.1 h2
    nlinarith
  have e1 := Real.add_one_le_exp Z.re
  have e2 := Real.add_one_le_exp (-Z.re)
  have hcos : (595 / 1000 : ℝ) ≤ Real.cos Z.im := by linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ Real.exp Z.re + Real.exp (-Z.re) - 2)
    (by linarith : 0 ≤ Real.cos Z.im - 595 / 1000)]

/-- `|2cosh Z − 1| ≥ e^{Re Z}/15` on the sector `|Im Z| ≤ Re Z`. -/
lemma norm_two_cosh_sub_one_ge_sector {Z : ℂ} (h2 : |Z.im| ≤ Z.re) :
    Real.exp Z.re / 15 ≤ ‖2 * cosh Z - 1‖ := by
  rcases le_total Z.re (9 / 10) with h | h
  · have h3 := norm_two_cosh_sub_one_ge_near h h2
    have he : Real.exp Z.re ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
    have := Real.exp_one_lt_d9
    linarith
  · have h3 := norm_two_cosh_sub_one_ge_far h
    have := Real.exp_pos Z.re
    linarith

lemma norm_two_cosh_le {a : ℝ} (ha : |a| ≤ 1) {Z : ℂ} (hZ : 0 ≤ Z.re) :
    ‖2 * cosh ((a : ℂ) * Z)‖ ≤ 2 * Real.exp Z.re := by
  have e : 2 * cosh ((a : ℂ) * Z) = cexp (a * Z) + cexp (-(a * Z)) := by
    rw [Complex.cosh]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hr : ((a : ℂ) * Z).re = a * Z.re := by simp
  rw [Complex.neg_re, hr]
  have := abs_le.1 ha
  have h1 : Real.exp (a * Z.re) ≤ Real.exp Z.re := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(a * Z.re)) ≤ Real.exp Z.re := Real.exp_le_exp.2 (by nlinarith)
  linarith

/-- `|2cosh(aZ)/(2cosh Z − 1)| ≤ 30` on the sector `|Im Z| ≤ Re Z`, for `|a| ≤ 1`. -/
lemma norm_mordellKer_le_sector {a : ℝ} (ha : |a| ≤ 1) {Z : ℂ} (h2 : |Z.im| ≤ Z.re) :
    ‖mordellKer a Z‖ ≤ 30 := by
  have h0 : 0 ≤ Z.re := (abs_nonneg _).trans h2
  have h3 := norm_two_cosh_sub_one_ge_sector h2
  have h4 := norm_two_cosh_le ha h0
  have hp : 0 < ‖2 * cosh Z - 1‖ := lt_of_lt_of_le (by positivity) h3
  rw [mordellKer, norm_div, div_le_iff₀ hp]
  linarith

/-- `|2cosh(aZ)/(2cosh Z − 1)| ≤ 6` for `Re Z ≥ 9/10`, `|a| ≤ 1`. -/
lemma norm_mordellKer_le_far {a : ℝ} (ha : |a| ≤ 1) {Z : ℂ} (h : 9 / 10 ≤ Z.re) :
    ‖mordellKer a Z‖ ≤ 6 := by
  have h3 := norm_two_cosh_sub_one_ge_far h
  have h4 := norm_two_cosh_le ha (by linarith : 0 ≤ Z.re)
  have hp : 0 < ‖2 * cosh Z - 1‖ := lt_of_lt_of_le (by positivity) h3
  rw [mordellKer, norm_div, div_le_iff₀ hp]
  linarith

lemma norm_mordellIntegrand (a : ℝ) (α u : ℂ) : ‖mordellIntegrand a α u‖ =
    Real.exp (-(3 / 2 * (α * u ^ 2).re)) * ‖mordellKer a (α * u)‖ := by
  have e : -(3 * α * u ^ 2 / 2) = ((-(3 / 2) : ℝ) : ℂ) * (α * u ^ 2) := by push_cast; ring
  rw [mordellIntegrand, norm_mul, Complex.norm_exp, e, Complex.re_ofReal_mul]
  congr 2
  ring

lemma differentiableAt_mordellIntegrand (a : ℝ) {α u : ℂ} (h : (α * u).re ≠ 0 ∨ u = 0) :
    DifferentiableAt ℂ (mordellIntegrand a α) u := by
  have hden : 2 * cosh (α * u) - 1 ≠ 0 := by
    rcases h with h | h
    · exact two_cosh_sub_one_ne_zero h
    · rw [h, mul_zero, Complex.cosh_zero]; norm_num
  unfold mordellIntegrand mordellKer
  exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.div (by fun_prop) (by fun_prop) hden)

/-! ### The cone between the two rays -/

/-- `τ₀ = tan(θ/2) = Im α/(|α| + Re α)`, `θ = arg α`. -/
def mordellTau (α : ℂ) : ℝ := α.im / (‖α‖ + α.re)

/-- The closed cone between the positive real axis and the ray through `1 − iτ₀`. -/
def MordellCone (α u : ℂ) : Prop :=
  0 ≤ u.re ∧ α.im * u.im ≤ 0 ∧ |u.im| ≤ |mordellTau α| * u.re

section

variable {α : ℂ}

lemma mordell_norm_sq (α : ℂ) : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma mordell_norm_add_pos (hα : 0 < α.re) : 0 < ‖α‖ + α.re := by
  have := norm_nonneg α; linarith

lemma mordellTau_sq_lt (hα : 0 < α.re) : mordellTau α ^ 2 < 1 := by
  have hn := mordell_norm_sq α
  have hp := mordell_norm_add_pos hα
  have h0 := norm_nonneg α
  rw [mordellTau, div_pow, div_lt_one (by positivity)]
  nlinarith

lemma mordellTau_abs_lt (hα : 0 < α.re) : |mordellTau α| < 1 := by
  have := mordellTau_sq_lt hα
  rw [← sq_abs] at this
  nlinarith [abs_nonneg (mordellTau α)]

lemma mordell_im_mul_tau (hα : 0 < α.re) : 0 ≤ α.im * mordellTau α := by
  have hp := mordell_norm_add_pos hα
  rw [mordellTau, ← mul_div_assoc]
  exact div_nonneg (mul_self_nonneg _) hp.le

/-- The points `p + c(1 − iτ₀)`, `p, c ≥ 0`, lie in the cone. -/
lemma mordellCone_add_mul (hα : 0 < α.re) {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) :
    MordellCone α (p + c * (1 - mordellTau α * I)) := by
  have hre : ((p : ℂ) + c * (1 - mordellTau α * I)).re = p + c := by simp
  have him : ((p : ℂ) + c * (1 - mordellTau α * I)).im = -(c * mordellTau α) := by simp
  refine ⟨by rw [hre]; linarith, ?_, ?_⟩
  · rw [him]
    nlinarith [mul_nonneg hc (mordell_im_mul_tau hα)]
  · rw [him, hre, abs_neg, abs_mul, abs_of_nonneg hc]
    nlinarith [abs_nonneg (mordellTau α)]

lemma mordellCone_re_mul {u : ℂ} (hu : MordellCone α u) :
    α.re * u.re ≤ (α * u).re := by
  rw [Complex.mul_re]; linarith [hu.2.1]

lemma mordellCone_re_mul_sq (hα : 0 < α.re) {u : ℂ} (hu : MordellCone α u) :
    α.re * (1 - mordellTau α ^ 2) * u.re ^ 2 ≤ (α * u ^ 2).re := by
  obtain ⟨h1, h2, h3⟩ := hu
  have h4 : u.im ^ 2 ≤ mordellTau α ^ 2 * u.re ^ 2 := by
    rw [← sq_abs u.im, ← sq_abs (mordellTau α), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have e : (α * u ^ 2).re = α.re * (u.re ^ 2 - u.im ^ 2) - 2 * u.re * (α.im * u.im) := by
    simp only [Complex.mul_re, sq, Complex.mul_im]; ring
  rw [e]
  nlinarith [mul_nonneg h1 (neg_nonneg.2 h2), mul_le_mul_of_nonneg_left h4 hα.le]

lemma mordellCone_differentiableAt (a : ℝ) (hα : 0 < α.re) {u : ℂ} (hu : MordellCone α u) :
    DifferentiableAt ℂ (mordellIntegrand a α) u := by
  refine differentiableAt_mordellIntegrand a ?_
  rcases hu.1.eq_or_lt with h | h
  · right
    have h3 := hu.2.2
    rw [← h, mul_zero] at h3
    exact Complex.ext h.symm (abs_nonpos_iff.1 h3)
  · left
    have := mordellCone_re_mul hu
    nlinarith

/-- In the cone, `|integrand| ≤ 6e^{−(3/2)μ(Re u)²}` for `Re α·Re u ≥ 9/10`,
`μ = Re α·(1 − τ₀²)`. -/
lemma mordellCone_norm_le {a : ℝ} (ha : |a| ≤ 1) (hα : 0 < α.re) {u : ℂ}
    (hu : MordellCone α u) (h : 9 / 10 ≤ α.re * u.re) :
    ‖mordellIntegrand a α u‖ ≤
      6 * Real.exp (-(3 / 2 * (α.re * (1 - mordellTau α ^ 2)) * u.re ^ 2)) := by
  rw [norm_mordellIntegrand, mul_comm]
  refine mul_le_mul (norm_mordellKer_le_far ha (h.trans (mordellCone_re_mul hu)))
    (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by norm_num)
  linarith [mordellCone_re_mul_sq hα hu]

lemma mordell_mu_pos (hα : 0 < α.re) : 0 < α.re * (1 - mordellTau α ^ 2) :=
  mul_pos hα (by linarith [mordellTau_sq_lt hα])

/-- The integrand is integrable along every ray `r ↦ r·d`, `d = p + c(1 − iτ₀)`, `p + c = 1`,
of the cone. -/
lemma integrableOn_mordell_ray {a : ℝ} (ha : |a| ≤ 1) (hα : 0 < α.re) {p c : ℝ} (hp : 0 ≤ p)
    (hc : 0 ≤ c) (hpc : p + c = 1) :
    IntegrableOn (fun r : ℝ ↦ mordellIntegrand a α
      (0 + r * (p + c * (1 - mordellTau α * I))) * (p + c * (1 - mordellTau α * I))) (Ioi 0) := by
  set d : ℂ := p + c * (1 - mordellTau α * I) with hd
  have hμ := mordell_mu_pos hα
  set μ := α.re * (1 - mordellTau α ^ 2) with hμd
  have hcone : ∀ r : ℝ, 0 ≤ r → MordellCone α (0 + r * d) := fun r hr ↦ by
    have e : (0 : ℂ) + r * d = ((r * p : ℝ) : ℂ) + ((r * c : ℝ) : ℂ) * (1 - mordellTau α * I) := by
      rw [hd]; push_cast; ring
    rw [e]
    exact mordellCone_add_mul hα (mul_nonneg hr hp) (mul_nonneg hr hc)
  have hre : ∀ r : ℝ, ((0 : ℂ) + r * d).re = r := fun r ↦ by
    rw [hd]
    simp only [zero_add, mul_re, ofReal_re, add_re, sub_re, one_re, I_re, mul_zero, ofReal_im,
      I_im, mul_one, sub_self, sub_zero, sub_im, one_im, mul_im, add_zero, zero_sub, mul_neg,
      zero_mul, neg_zero, add_im]
    rw [hpc, mul_one]
  refine (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mp
    (LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x : ℝ ↦ Real.exp (-1 * x))
      (ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici) ?_
      ⟨Ioi 1, Ioi_mem_atTop 1, exp_neg_integrableOn_Ioi 1 one_pos⟩)
  · intro r hr
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ continuousAt_const)
    exact ((mordellCone_differentiableAt a hα (hcone r hr)).continuousAt).comp
      (f := fun r : ℝ ↦ (0 : ℂ) + r * d) (by fun_prop)
  · refine Asymptotics.IsBigO.of_bound (6 * ‖d‖) ?_
    filter_upwards [eventually_ge_atTop (max (9 / 10 / α.re) (2 / (3 * μ))),
      eventually_ge_atTop 0] with r hr hr0
    have h1 : 9 / 10 ≤ α.re * r := by
      have := (div_le_iff₀ hα).1 ((le_max_left _ _).trans hr)
      linarith
    have h2 : 2 ≤ 3 * μ * r := by
      have := (div_le_iff₀ (by positivity : 0 < 3 * μ)).1 ((le_max_right _ _).trans hr)
      linarith
    have h3 := mordellCone_norm_le ha hα (hcone r hr0) (by rw [hre]; exact h1)
    rw [hre] at h3
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h4 : Real.exp (-(3 / 2 * μ * r ^ 2)) ≤ Real.exp (-1 * r) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc ‖mordellIntegrand a α (0 + r * d)‖ * ‖d‖
        ≤ 6 * Real.exp (-(3 / 2 * μ * r ^ 2)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ ≤ 6 * Real.exp (-1 * r) * ‖d‖ := by gcongr
      _ = 6 * ‖d‖ * Real.exp (-1 * r) := by ring

/-- The integral over the segment from `R` to `R(1 − iτ₀)` tends to `0`. -/
lemma tendsto_mordell_far {a : ℝ} (ha : |a| ≤ 1) (hα : 0 < α.re) :
    Tendsto (fun R : ℝ ↦ segInt (mordellIntegrand a α) (0 + R * 1)
      (0 + R * (1 - mordellTau α * I))) atTop (𝓝 0) := by
  have hμ := mordell_mu_pos hα
  set μ := α.re * (1 - mordellTau α ^ 2) with hμd
  have ht : Tendsto (fun R : ℝ ↦ 6 * (R ^ 1 * Real.exp (-R))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 6
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop (max (9 / 10 / α.re) (2 / (3 * μ))),
    eventually_ge_atTop 0] with R hR hR0
  have h1 : 9 / 10 ≤ α.re * R := by
    have := (div_le_iff₀ hα).1 ((le_max_left _ _).trans hR)
    linarith
  have h2 : 2 ≤ 3 * μ * R := by
    have := (div_le_iff₀ (by positivity : 0 < 3 * μ)).1 ((le_max_right _ _).trans hR)
    linarith
  have hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖mordellIntegrand a α ((0 : ℂ) + R * 1 +
      t * ((0 : ℂ) + R * (1 - mordellTau α * I) - (0 + R * 1)))‖ ≤
      6 * Real.exp (-(3 / 2 * μ * R ^ 2)) := fun t ht ↦ by
    have e : (0 : ℂ) + R * 1 + t * ((0 : ℂ) + R * (1 - mordellTau α * I) - (0 + R * 1)) =
        ((R * (1 - t) : ℝ) : ℂ) + ((R * t : ℝ) : ℂ) * (1 - mordellTau α * I) := by
      push_cast; ring
    have hc := mordellCone_add_mul hα (mul_nonneg hR0 (by linarith [ht.2] : 0 ≤ 1 - t))
      (mul_nonneg hR0 ht.1)
    have hre : (((R * (1 - t) : ℝ) : ℂ) + ((R * t : ℝ) : ℂ) * (1 - mordellTau α * I)).re = R := by
      simp; ring
    rw [e]
    have := mordellCone_norm_le ha hα hc (by rw [hre]; exact h1)
    rwa [hre] at this
  refine (norm_segInt_le hB).trans ?_
  have hn : ‖(0 : ℂ) + R * (1 - mordellTau α * I) - (0 + R * 1)‖ ≤ R := by
    have e : (0 : ℂ) + R * (1 - mordellTau α * I) - (0 + R * 1) =
        ((-(R * mordellTau α) : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_of_nonneg hR0]
    nlinarith [mordellTau_abs_lt hα, abs_nonneg (mordellTau α)]
  have h4 : Real.exp (-(3 / 2 * μ * R ^ 2)) ≤ Real.exp (-R) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc 6 * Real.exp (-(3 / 2 * μ * R ^ 2)) * ‖(0 : ℂ) + R * (1 - mordellTau α * I) - (0 + R * 1)‖
      ≤ 6 * Real.exp (-R) * R := by gcongr
    _ = 6 * (R ^ 1 * Real.exp (-R)) := by ring

/-- **The turned ray**: for `Re α > 0` the Mordell integral is the integral over the ray
`u = r(1 − iτ₀)`, on which `αu²` is real. -/
theorem mordellInt_eq_turned {a : ℝ} (ha : |a| ≤ 1) (hα : 0 < α.re) :
    mordellInt a α = ∫ r in Ioi (0 : ℝ), mordellIntegrand a α (r * (1 - mordellTau α * I)) *
      (1 - mordellTau α * I) := by
  have h := integral_ray_rotate (f := mordellIntegrand a α) (g := 0) (v := 1)
    (w := 1 - mordellTau α * I)
    (fun p hp c hc ↦ by
      have := mordellCone_differentiableAt a hα (mordellCone_add_mul hα hp hc)
      convert this using 2; ring)
    (tendsto_mordell_far ha hα)
    (by
      have := integrableOn_mordell_ray ha hα (p := 1) (c := 0) zero_le_one le_rfl (by norm_num)
      simpa using this)
    (by
      have := integrableOn_mordell_ray ha hα (p := 0) (c := 1) le_rfl zero_le_one (by norm_num)
      simpa using this)
  simpa [mordellInt] using h

/-- On the turned ray: `α·(1 − iτ₀) = |α|(1 + iτ₀)`. -/
lemma mordell_mul_turned (hα : 0 < α.re) :
    α * (1 - mordellTau α * I) = ‖α‖ * (1 + mordellTau α * I) := by
  have hn := mordell_norm_sq α
  have hp := mordell_norm_add_pos hα
  have h1 : α.re + α.im * mordellTau α = ‖α‖ := by
    rw [mordellTau]; field_simp; nlinarith
  have h2 : α.im - α.re * mordellTau α = ‖α‖ * mordellTau α := by
    rw [mordellTau]; field_simp; ring
  apply Complex.ext
  · simp; linarith
  · simp; linarith

/-- **The uniform bound**: `|L_a(α)| ≤ 15·(2π/(3|α|))^{1/2}` for `|a| ≤ 1`, `Re α > 0`. -/
theorem norm_mordellInt_le {a : ℝ} (ha : |a| ≤ 1) (hα : 0 < α.re) :
    ‖mordellInt a α‖ ≤ 15 * √(2 * π / (3 * ‖α‖)) := by
  have hn0 : 0 < ‖α‖ := lt_of_lt_of_le hα (Complex.re_le_norm α)
  set τ := mordellTau α with hτ
  set w : ℂ := 1 - τ * I with hw
  set lam := ‖α‖ * (1 + τ ^ 2) with hlam
  have hlam0 : 0 < lam := by positivity
  have hmul := mordell_mul_turned hα
  rw [← hτ, ← hw] at hmul
  have hw2 : ‖w‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw]; simp; ring
  have hb : ∀ r ∈ Ioi (0 : ℝ), ‖mordellIntegrand a α (r * w) * w‖ ≤
      30 * ‖w‖ * Real.exp (-(3 / 2 * lam) * r ^ 2) := fun r hr ↦ by
    have hr0 : (0 : ℝ) < r := hr
    have e1 : α * (r * w) = ((‖α‖ * r : ℝ) : ℂ) * (1 + τ * I) := by
      rw [show α * (r * w) = r * (α * w) by ring, hmul]; push_cast; ring
    have e2 : α * (r * w) ^ 2 = ((lam * r ^ 2 : ℝ) : ℂ) := by
      rw [show α * (r * w) ^ 2 = r ^ 2 * (α * w) * w by ring, hmul, hw, hlam]
      push_cast
      linear_combination (‖α‖ : ℂ) * r ^ 2 * τ ^ 2 * (-Complex.I_sq)
    have hk : ‖mordellKer a (α * (r * w))‖ ≤ 30 := by
      refine norm_mordellKer_le_sector ha ?_
      rw [e1]
      have hre : (((‖α‖ * r : ℝ) : ℂ) * (1 + τ * I)).re = ‖α‖ * r := by simp
      have him : (((‖α‖ * r : ℝ) : ℂ) * (1 + τ * I)).im = ‖α‖ * r * τ := by simp
      rw [hre, him, abs_mul, abs_of_pos (by positivity : 0 < ‖α‖ * r)]
      have := mordellTau_abs_lt hα
      rw [← hτ] at this
      nlinarith [mul_pos hn0 hr0]
    rw [norm_mul, norm_mordellIntegrand, e2, Complex.ofReal_re]
    have he : Real.exp (-(3 / 2 * (lam * r ^ 2))) = Real.exp (-(3 / 2 * lam) * r ^ 2) := by
      congr 1; ring
    rw [he]
    have h0 := Real.exp_pos (-(3 / 2 * lam) * r ^ 2)
    nlinarith [mul_le_mul_of_nonneg_left hk h0.le, norm_nonneg w,
      mul_nonneg h0.le (norm_nonneg w)]
  have hgi : IntegrableOn (fun r : ℝ ↦ 30 * ‖w‖ * Real.exp (-(3 / 2 * lam) * r ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 3 / 2 * lam)).const_mul _).integrableOn
  rw [mordellInt_eq_turned ha hα]
  refine (norm_integral_le_of_norm_le hgi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_gaussian_Ioi]
  have h1 : ‖w‖ = √(‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
  have h2 : √(‖w‖ ^ 2) * √(π / (3 / 2 * lam)) = √(2 * π / (3 * ‖α‖)) := by
    rw [← Real.sqrt_mul (by positivity), hw2, hlam]
    congr 1
    field_simp
  rw [h1]
  linear_combination 15 * h2

end

end QSeries.Analytic
