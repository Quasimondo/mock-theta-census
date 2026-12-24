module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Prod
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# The K-Bessel function and its Mellin transform

`besselK ν x = ½∫_ℝ e^{−x cosh u + νu} du` (`Re x > 0`), the K-Bessel function
`K_ν(x) = ∫₀^∞ e^{−x cosh u} cosh(νu) du` (DLMF 10.32.9).

* `norm_besselK_le`: `‖K_ν(x)‖ ≤ exp((|Re ν| + 1)²/Re x − Re x)`;
* `differentiableOn_besselK`: `K_ν` is holomorphic on `Re x > 0`;
* `integral_cpow_mul_inv_one_add_cpow`: `∫₀^∞ w^{p−1}(1 + w)^{−(p+q)} dw = Γ(p)Γ(q)/Γ(p + q)`;
* `integral_cexp_mul_inv_cosh_cpow`:
  `∫_ℝ e^{νu}(cosh u)^{−ρ} du = 2^{ρ−1}Γ((ρ+ν)/2)Γ((ρ−ν)/2)/Γ(ρ)`;
* `mellin_besselK`: `∫₀^∞ K_ν(x) x^{ρ−1} dx = 2^{ρ−2}Γ((ρ+ν)/2)Γ((ρ−ν)/2)` for `|Re ν| < Re ρ`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real

/-- The K-Bessel function `K_ν(x) = ½∫_ℝ e^{−x cosh u + νu} du`. -/
def besselK (ν x : ℂ) : ℂ := (1 / 2 : ℂ) * ∫ u : ℝ, cexp (-(x * Real.cosh u) + ν * u)

lemma bk_cosh_ge (u : ℝ) : 1 + u ^ 2 / 4 ≤ Real.cosh u := by
  rw [← Real.cosh_abs]
  have h0 := abs_nonneg u
  have h1 := Real.quadratic_le_exp_of_nonneg h0
  have h2 := Real.add_one_le_exp (-|u|)
  rw [Real.cosh_eq, ← sq_abs u]
  nlinarith

lemma bk_exp_le {X a : ℝ} (hX : 0 < X) (u : ℝ) :
    Real.exp (-(X * Real.cosh u) + a * |u|) ≤
      Real.exp ((a + 1) ^ 2 / X - X) * Real.exp (-|u|) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hc := bk_cosh_ge u
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have key : X * (|u| / 2 - (a + 1) / X) ^ 2 ≥ 0 := by positivity
  have e : X * (|u| / 2 - (a + 1) / X) ^ 2 =
      X * |u| ^ 2 / 4 - (a + 1) * |u| + (a + 1) ^ 2 / X := by
    field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left hc hX.le]

lemma norm_bk_integrand (ν x : ℂ) (u : ℝ) :
    ‖cexp (-(x * Real.cosh u) + ν * u)‖ ≤ Real.exp (-(x.re * Real.cosh u) + |ν.re| * |u|) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (-(x * (Real.cosh u : ℂ)) + ν * u).re = -(x.re * Real.cosh u) + ν.re * u := by
    simp [Complex.mul_re]
  rw [this]
  have := neg_abs_le (ν.re * u)
  have h2 : ν.re * u ≤ |ν.re| * |u| := by rw [← abs_mul]; exact le_abs_self _
  linarith

lemma continuous_bk_integrand (ν x : ℂ) :
    Continuous fun u : ℝ ↦ cexp (-(x * Real.cosh u) + ν * u) := by
  fun_prop

lemma integrable_bk_integrand (ν : ℂ) {x : ℂ} (hx : 0 < x.re) :
    Integrable fun u : ℝ ↦ cexp (-(x * Real.cosh u) + ν * u) := by
  refine ((integrable_exp_neg_mul_abs one_pos).const_mul
    (Real.exp ((|ν.re| + 1) ^ 2 / x.re - x.re))).mono'
    (continuous_bk_integrand ν x).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  refine (norm_bk_integrand ν x u).trans ?_
  simpa using bk_exp_le hx u

/-- `‖K_ν(x)‖ ≤ exp((|Re ν| + 1)²/Re x − Re x)`. -/
theorem norm_besselK_le (ν : ℂ) {x : ℂ} (hx : 0 < x.re) :
    ‖besselK ν x‖ ≤ Real.exp ((|ν.re| + 1) ^ 2 / x.re - x.re) := by
  set C := Real.exp ((|ν.re| + 1) ^ 2 / x.re - x.re)
  have hb : ∀ u : ℝ, ‖cexp (-(x * Real.cosh u) + ν * u)‖ ≤ C * Real.exp (-(1 * |u|)) :=
    fun u ↦ (norm_bk_integrand ν x u).trans (by simpa using bk_exp_le hx u)
  have hi := norm_integral_le_of_norm_le ((integrable_exp_neg_mul_abs one_pos).const_mul C)
    (Eventually.of_forall hb)
  rw [integral_const_mul, integral_exp_neg_mul_abs one_pos] at hi
  rw [besselK, norm_mul]
  calc ‖(1 / 2 : ℂ)‖ * ‖∫ u : ℝ, cexp (-(x * Real.cosh u) + ν * u)‖ ≤ (1 / 2) * (C * (2 / 1)) := by
        gcongr
        · simp
    _ = C := by ring

/-- `K_ν` is holomorphic on the right half-plane. -/
theorem differentiableOn_besselK (ν : ℂ) : DifferentiableOn ℂ (besselK ν) {x | 0 < x.re} := by
  have hU : IsOpen {x : ℂ | 0 < x.re} := isOpen_lt continuous_const Complex.continuous_re
  have h := differentiableOn_integral_of_locally_bounded_complex (μ := (volume : Measure ℝ)) hU
    (F := fun x u ↦ cexp (-(x * Real.cosh u) + ν * u))
    (fun x _ ↦ (continuous_bk_integrand ν x).aestronglyMeasurable)
    (fun u ↦ (by fun_prop : Differentiable ℂ fun x : ℂ ↦
      cexp (-(x * Real.cosh u) + ν * u)).differentiableOn) ?_
  · exact h.const_mul (1 / 2 : ℂ)
  intro z hz
  refine ⟨z.re / 2, by simpa using hz, fun u ↦ Real.exp ((|ν.re| + 1) ^ 2 / (z.re / 2) -
    z.re / 2) * Real.exp (-(1 * |u|)), (integrable_exp_neg_mul_abs one_pos).const_mul _, ?_⟩
  intro y hy u
  have hz' : (0 : ℝ) < z.re := hz
  have hyr : z.re / 2 ≤ y.re := by
    have h1 := abs_re_le_norm (y - z)
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have : (y - z).re = y.re - z.re := by simp
    rw [this] at h1
    linarith [neg_abs_le (y.re - z.re)]
  refine (norm_bk_integrand ν y u).trans ?_
  refine le_trans ?_ (by simpa using bk_exp_le (by linarith : 0 < z.re / 2) u)
  refine Real.exp_le_exp.2 ?_
  have := Real.one_le_cosh u
  nlinarith

/-! ### Gamma-type integrals -/

lemma integrableOn_cpow_mul_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * cexp (-(c * t))) (Ioi 0) := by
  have := Complex.GammaIntegral_convergent ha
  rw [← mul_zero c, ← integrableOn_Ioi_comp_mul_left_iff _ _ hc] at this
  refine (IntegrableOn.congr_fun (this.const_mul (1 / (c : ℂ) ^ (a - 1)))
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi)
  rw [ofReal_mul, mul_cpow_ofReal_nonneg hc.le ht.le, ofReal_exp, ofReal_neg, ofReal_mul]
  have : (c : ℂ) ^ (a - 1) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl (ofReal_ne_zero.mpr hc.ne')
  field_simp

lemma norm_cpow_mul_cexp_neg_mul (a : ℂ) {c t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (a - 1) * cexp (-(c * t))‖ = t ^ (a.re - 1) * Real.exp (-(c * t)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp

/-- `∫₀^∞ ‖t^{a−1}e^{−ct}‖ dt = Γ(Re a)/c^{Re a}`. -/
lemma integral_norm_cpow_mul_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (a - 1) * cexp (-(c * t))‖ =
      (1 / c) ^ a.re * Real.Gamma a.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ norm_cpow_mul_cexp_neg_mul a ht

/-- **Beta integral on the half-line**:
`∫₀^∞ w^{p−1}(1 + w)^{−(p+q)} dw = Γ(p)Γ(q)/Γ(p + q)`. -/
theorem integral_cpow_mul_inv_one_add_cpow {p q : ℂ} (hp : 0 < p.re) (hq : 0 < q.re) :
    ∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (p - 1) * (((1 / (1 + w) : ℝ)) : ℂ) ^ (p + q) =
      Gamma p * Gamma q / Gamma (p + q) := by
  have hpq : 0 < (p + q).re := by simp; linarith
  have hG : Gamma (p + q) ≠ 0 := Gamma_ne_zero_of_re_pos hpq
  rw [eq_div_iff hG]
  -- the integrand as an inner Gamma integral
  set f : ℝ × ℝ → ℂ := fun z ↦ (z.1 : ℂ) ^ (p - 1) *
    ((z.2 : ℂ) ^ (p + q - 1) * cexp (-((1 + z.1) * z.2))) with hf
  have hinner : ∀ w : ℝ, 0 < w → ∫ x in Ioi (0 : ℝ), f (w, x) =
      (w : ℂ) ^ (p - 1) * (((1 / (1 + w) : ℝ)) : ℂ) ^ (p + q) * Gamma (p + q) := by
    intro w hw
    simp only [hf]
    have h := integral_cpow_mul_exp_neg_mul_Ioi hpq (by linarith : (0 : ℝ) < 1 + w)
    push_cast at h
    rw [integral_const_mul, h]
    push_cast
    ring
  have hmeas : AEStronglyMeasurable f
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hf]
    fun_prop
  have hint : Integrable f
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      have h1 := (integrableOn_cpow_mul_cexp_neg_mul hp hx).const_mul
        ((x : ℂ) ^ (p + q - 1) * cexp (-x))
      refine IntegrableOn.congr_fun h1 (fun w _ ↦ ?_) measurableSet_Ioi
      simp only [hf]
      rw [show -(((1 : ℂ) + (w : ℂ)) * x) = -x + -(x * w) by ring, Complex.exp_add]
      ring
    · have h2' : IntegrableOn (fun x : ℝ ↦ Real.Gamma p.re *
          ‖(x : ℂ) ^ (q - 1) * cexp (-((1 : ℝ) * x))‖) (Ioi 0) :=
        (integrableOn_cpow_mul_cexp_neg_mul hq one_pos).norm.const_mul (Real.Gamma p.re)
      refine IntegrableOn.congr_fun h2' (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      simp only [hf]
      have e : ∀ w : ℝ, 0 < w → ‖(w : ℂ) ^ (p - 1) * ((x : ℂ) ^ (p + q - 1) *
          cexp (-((1 + w) * x)))‖ = ‖(x : ℂ) ^ (p + q - 1) * cexp (-x)‖ *
          ‖(w : ℂ) ^ (p - 1) * cexp (-(x * w))‖ := by
        intro w _
        rw [show -(((1 : ℂ) + (w : ℂ)) * x) = -x + -(x * w) by ring, Complex.exp_add]
        rw [← norm_mul]; ring_nf
      rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
        integral_norm_cpow_mul_cexp_neg_mul hp hx]
      have hx0 : (0 : ℝ) < x := hx
      have n1 := norm_cpow_mul_cexp_neg_mul (p + q) (c := 1) hx0
      have n2 := norm_cpow_mul_cexp_neg_mul q (c := 1) hx0
      simp only [ofReal_one, one_mul] at n1 n2 ⊢
      rw [n1, n2]
      simp only [add_re]
      rw [one_div, Real.inv_rpow hx0.le, Real.rpow_sub hx0, Real.rpow_sub hx0,
        Real.rpow_add hx0, Real.rpow_one]
      field_simp
  have hsw := integral_integral_swap (f := fun w x ↦ f (w, x)) hint
  calc (∫ w in Ioi (0 : ℝ), (w : ℂ) ^ (p - 1) * (((1 / (1 + w) : ℝ)) : ℂ) ^ (p + q)) *
        Gamma (p + q)
      = ∫ w in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), f (w, x) := by
        rw [← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ (hinner w hw).symm
    _ = ∫ x in Ioi (0 : ℝ), ∫ w in Ioi (0 : ℝ), f (w, x) := hsw
    _ = ∫ x in Ioi (0 : ℝ), Gamma p * ((x : ℂ) ^ (q - 1) * cexp (-(1 * x))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        simp only [hf]
        have e : ∀ w : ℝ, (w : ℂ) ^ (p - 1) * ((x : ℂ) ^ (p + q - 1) *
            cexp (-((1 + w) * x))) = ((x : ℂ) ^ (p + q - 1) * cexp (-x)) *
            ((w : ℂ) ^ (p - 1) * cexp (-(x * w))) := fun w ↦ by
          rw [show -(((1 : ℂ) + (w : ℂ)) * x) = -x + -(x * w) by ring, Complex.exp_add]
          ring
        simp_rw [e]
        rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hp hx]
        have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
        rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
          sub_eq_add_neg (p + q), cpow_add _ _ hx0, cpow_add _ _ hx0,
          sub_eq_add_neg q, cpow_add _ _ hx0]
        have : (x : ℂ) ^ p ≠ 0 := by
          rw [Ne, cpow_eq_zero_iff, not_and_or]; exact Or.inl hx0
        simp only [one_mul]
        field_simp
    _ = Gamma p * Gamma q := by
        have h := integral_cpow_mul_exp_neg_mul_Ioi hq one_pos
        push_cast at h
        rw [integral_const_mul, h]
        simp

/-! ### The integral `∫_ℝ e^{νu}(cosh u)^{−ρ} du` -/

lemma ofReal_cpow_eq_cexp_log {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r : ℝ) : ℂ) ^ z = cexp (Real.log r * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'), ofReal_log hr.le]

lemma log_cosh_eq (u : ℝ) :
    Real.log (Real.cosh u) = Real.log (1 + Real.exp (2 * u)) - u - Real.log 2 := by
  have h1 : Real.cosh u = Real.exp (-u) * (1 + Real.exp (2 * u)) / 2 := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  rw [h1, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
    (by positivity), Real.log_exp]
  ring

lemma cexp_mul_inv_cosh_cpow_eq (ν ρ : ℂ) (u : ℝ) :
    cexp (ν * u) * (((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ =
      ((Real.exp (2 * u) : ℝ) : ℂ) * ((2 : ℂ) ^ (ρ - 1) *
        ((((Real.exp (2 * u) : ℝ)) : ℂ) ^ ((ρ + ν) / 2 - 1) *
        (((1 / (1 + Real.exp (2 * u)) : ℝ)) : ℂ) ^ ρ)) * ((2 : ℝ) : ℂ) := by
  have hc : 0 < Real.cosh u := Real.cosh_pos u
  rw [ofReal_cpow_eq_cexp_log (by positivity), ofReal_cpow_eq_cexp_log (by positivity),
    ofReal_cpow_eq_cexp_log (by positivity),
    cpow_def_of_ne_zero two_ne_zero, show Complex.log 2 = ((Real.log 2 : ℝ) : ℂ) by
      rw [ofReal_log (by norm_num)]; norm_num]
  rw [Real.log_div one_ne_zero hc.ne', Real.log_div one_ne_zero (by positivity), Real.log_one,
    Real.log_exp, log_cosh_eq, ofReal_exp]
  rw [show ((2 : ℝ) : ℂ) = cexp ((Real.log 2 : ℝ) : ℂ) by
    rw [← ofReal_exp, Real.exp_log (by norm_num)]]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `∫_ℝ e^{νu}(cosh u)^{−ρ} du = 2^{ρ−1}Γ((ρ+ν)/2)Γ((ρ−ν)/2)/Γ(ρ)` for `|Re ν| < Re ρ`. -/
theorem integral_cexp_mul_inv_cosh_cpow {ν ρ : ℂ} (h : |ν.re| < ρ.re) :
    ∫ u : ℝ, cexp (ν * u) * (((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ =
      (2 : ℂ) ^ (ρ - 1) * (Gamma ((ρ + ν) / 2) * Gamma ((ρ - ν) / 2) / Gamma ρ) := by
  have hp : 0 < ((ρ + ν) / 2).re := by
    simp; linarith [neg_abs_le ν.re]
  have hq : 0 < ((ρ - ν) / 2).re := by
    simp; linarith [le_abs_self ν.re]
  set g : ℝ → ℂ := fun w ↦ (2 : ℂ) ^ (ρ - 1) * ((w : ℂ) ^ ((ρ + ν) / 2 - 1) *
    (((1 / (1 + w) : ℝ)) : ℂ) ^ ((ρ + ν) / 2 + (ρ - ν) / 2)) with hg
  have e1 : ∀ u : ℝ, cexp (ν * u) * (((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ =
      (fun v : ℝ ↦ Real.exp v • g (Real.exp v)) (2 * u) * 2 := by
    intro u
    rw [cexp_mul_inv_cosh_cpow_eq]
    simp only [hg, real_smul]
    rw [show (ρ + ν) / 2 + (ρ - ν) / 2 = ρ by ring, ofReal_ofNat]
  simp_rw [e1]
  rw [integral_mul_const, Measure.integral_comp_mul_left (fun v : ℝ ↦ Real.exp v • g (Real.exp v)),
    integral_comp_exp]
  simp only [hg]
  rw [integral_const_mul, integral_cpow_mul_inv_one_add_cpow hp hq,
    show (ρ + ν) / 2 + (ρ - ν) / 2 = ρ by ring]
  norm_num
  ring

/-! ### The Mellin transform of `K_ν` -/

/-- The integrand `t^{ρ−1}e^{−t cosh u + νu}` on `(0, ∞) × ℝ`. -/
def bkProd (ν ρ : ℂ) (z : ℝ × ℝ) : ℂ :=
  (z.1 : ℂ) ^ (ρ - 1) * cexp (-(z.1 * Real.cosh z.2) + ν * z.2)

lemma bkProd_inner {ν ρ : ℂ} (hρ : 0 < ρ.re) (u : ℝ) :
    ∫ t in Ioi (0 : ℝ), bkProd ν ρ (t, u) =
      cexp (ν * u) * ((((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ * Gamma ρ) := by
  have e : ∀ t : ℝ, bkProd ν ρ (t, u) =
      cexp (ν * u) * ((t : ℂ) ^ (ρ - 1) * cexp (-((Real.cosh u : ℂ) * t))) := fun t ↦ by
    simp only [bkProd]
    rw [Complex.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi hρ (Real.cosh_pos u)]
  push_cast; ring

lemma norm_bkProd_inner {ν ρ : ℂ} (hρ : 0 < ρ.re) (u : ℝ) :
    ∫ t in Ioi (0 : ℝ), ‖bkProd ν ρ (t, u)‖ =
      Real.exp (ν.re * u) * ((1 / Real.cosh u) ^ ρ.re * Real.Gamma ρ.re) := by
  have e : ∀ t : ℝ, 0 < t → ‖bkProd ν ρ (t, u)‖ =
      Real.exp (ν.re * u) * ‖(t : ℂ) ^ (ρ - 1) * cexp (-((Real.cosh u : ℝ) * t))‖ := by
    intro t _
    simp only [bkProd]
    rw [Complex.exp_add, norm_mul, norm_mul, norm_mul, Complex.norm_exp (ν * u)]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    ring_nf
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_norm_cpow_mul_cexp_neg_mul hρ (Real.cosh_pos u)]

lemma inv_cosh_rpow_le {x : ℝ} (hx : 0 ≤ x) (u : ℝ) :
    (1 / Real.cosh u) ^ x ≤ 2 ^ x * Real.exp (-(x * |u|)) := by
  have hc : Real.exp |u| / 2 ≤ Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|u|)]
  have h1 : 1 / Real.cosh u ≤ 2 * Real.exp (-|u|) := by
    rw [Real.exp_neg, div_le_iff₀ (Real.cosh_pos u)]
    have := Real.exp_pos |u|
    calc (1 : ℝ) = 2 * (Real.exp |u|)⁻¹ * (Real.exp |u| / 2) := by field_simp
      _ ≤ 2 * (Real.exp |u|)⁻¹ * Real.cosh u := by gcongr
  calc (1 / Real.cosh u) ^ x ≤ (2 * Real.exp (-|u|)) ^ x :=
        Real.rpow_le_rpow (by have := Real.cosh_pos u; positivity) h1 hx
    _ = 2 ^ x * Real.exp (-(x * |u|)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]; ring_nf

lemma bk_dom_le {ν ρ : ℂ} (h : |ν.re| < ρ.re) (u : ℝ) :
    Real.exp (ν.re * u) * ((1 / Real.cosh u) ^ ρ.re * Real.Gamma ρ.re) ≤
      Real.Gamma ρ.re * 2 ^ ρ.re * Real.exp (-((ρ.re - |ν.re|) * |u|)) := by
  have hρ : 0 < ρ.re := lt_of_le_of_lt (abs_nonneg _) h
  have hG := Real.Gamma_pos_of_pos hρ
  have h1 := inv_cosh_rpow_le hρ.le u
  have h2 : Real.exp (ν.re * u) ≤ Real.exp (|ν.re| * |u|) := by
    refine Real.exp_le_exp.2 ?_
    rw [← abs_mul]; exact le_abs_self _
  calc Real.exp (ν.re * u) * ((1 / Real.cosh u) ^ ρ.re * Real.Gamma ρ.re)
      ≤ Real.exp (|ν.re| * |u|) * ((2 ^ ρ.re * Real.exp (-(ρ.re * |u|))) * Real.Gamma ρ.re) := by
        gcongr
    _ = Real.Gamma ρ.re * 2 ^ ρ.re * Real.exp (-((ρ.re - |ν.re|) * |u|)) := by
        rw [show -((ρ.re - |ν.re|) * |u|) = |ν.re| * |u| + -(ρ.re * |u|) by ring,
          Real.exp_add]; ring

lemma integrable_bkProd {ν ρ : ℂ} (h : |ν.re| < ρ.re) :
    Integrable (bkProd ν ρ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hρ : 0 < ρ.re := lt_of_le_of_lt (abs_nonneg _) h
  have hmeas : AEStronglyMeasurable (bkProd ν ρ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold bkProd; fun_prop
  rw [integrable_prod_iff' hmeas]
  refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
  · have := (integrableOn_cpow_mul_cexp_neg_mul hρ (Real.cosh_pos u)).const_mul (cexp (ν * u))
    refine IntegrableOn.congr_fun this (fun t _ ↦ ?_) measurableSet_Ioi
    simp only [bkProd]
    rw [Complex.exp_add]; ring_nf
  · simp_rw [norm_bkProd_inner hρ]
    have hdom : Integrable fun u : ℝ ↦ Real.Gamma ρ.re * 2 ^ ρ.re *
        Real.exp (-((ρ.re - |ν.re|) * |u|)) :=
      (integrable_exp_neg_mul_abs (by linarith)).const_mul _
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
    have hG := Real.Gamma_pos_of_pos hρ
    rw [Real.norm_of_nonneg (by have := Real.cosh_pos u; positivity)]
    have h1 := inv_cosh_rpow_le hρ.le u
    have h2 : Real.exp (ν.re * u) ≤ Real.exp (|ν.re| * |u|) := by
      refine Real.exp_le_exp.2 ?_
      rw [← abs_mul]; exact le_abs_self _
    calc Real.exp (ν.re * u) * ((1 / Real.cosh u) ^ ρ.re * Real.Gamma ρ.re)
        ≤ Real.exp (|ν.re| * |u|) * ((2 ^ ρ.re * Real.exp (-(ρ.re * |u|))) * Real.Gamma ρ.re) := by
          gcongr
      _ = Real.Gamma ρ.re * 2 ^ ρ.re * Real.exp (-((ρ.re - |ν.re|) * |u|)) := by
          rw [show -((ρ.re - |ν.re|) * |u|) = |ν.re| * |u| + -(ρ.re * |u|) by ring,
            Real.exp_add]; ring

lemma bkProd_outer (ν ρ : ℂ) (t : ℝ) :
    ∫ u : ℝ, bkProd ν ρ (t, u) = (t : ℂ) ^ (ρ - 1) * (2 * besselK ν t) := by
  simp only [bkProd, besselK]
  rw [integral_const_mul]
  ring

/-- **Mellin transform of `K_ν`**: `∫₀^∞ K_ν(x) x^{ρ−1} dx = 2^{ρ−2}Γ((ρ+ν)/2)Γ((ρ−ν)/2)` for
`|Re ν| < Re ρ`. -/
theorem mellin_besselK {ν ρ : ℂ} (h : |ν.re| < ρ.re) :
    mellin (fun t : ℝ ↦ besselK ν t) ρ =
      (2 : ℂ) ^ (ρ - 2) * Gamma ((ρ + ν) / 2) * Gamma ((ρ - ν) / 2) := by
  have hρ : 0 < ρ.re := lt_of_le_of_lt (abs_nonneg _) h
  have hsw := integral_integral_swap (f := fun t u ↦ bkProd ν ρ (t, u)) (integrable_bkProd h)
  have e1 : mellin (fun t : ℝ ↦ besselK ν t) ρ =
      (1 / 2 : ℂ) * ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, bkProd ν ρ (t, u) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [bkProd_outer, smul_eq_mul]; ring
  rw [e1, hsw]
  simp_rw [bkProd_inner hρ]
  have e2 : ∀ u : ℝ, cexp (ν * u) * ((((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ * Gamma ρ) =
      (cexp (ν * u) * (((1 / Real.cosh u : ℝ)) : ℂ) ^ ρ) * Gamma ρ := fun u ↦ by ring
  simp_rw [e2]
  rw [integral_mul_const, integral_cexp_mul_inv_cosh_cpow h]
  have hG : Gamma ρ ≠ 0 := Gamma_ne_zero_of_re_pos hρ
  have h2 : (2 : ℂ) ^ (ρ - 1) = 2 * (2 : ℂ) ^ (ρ - 2) := by
    rw [show ρ - 1 = (ρ - 2) + 1 by ring, cpow_add _ _ two_ne_zero, cpow_one]; ring
  rw [h2]
  field_simp

/-- The Mellin integrand of `K_ν` is integrable for `|Re ν| < Re ρ`. -/
theorem integrableOn_mellin_besselK {ν ρ : ℂ} (h : |ν.re| < ρ.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1) * besselK ν t) (Ioi 0) := by
  have := (integrable_bkProd h).integral_prod_left
  have h2 := this.const_mul (1 / 2 : ℂ)
  refine Integrable.congr h2 (Eventually.of_forall fun t ↦ ?_)
  simp only
  rw [bkProd_outer]; ring

/-- `∫₀^∞ ‖t^{ρ−1}K_ν(t)‖ dt ≤ Γ(Re ρ)·2^{Re ρ}/(Re ρ − |Re ν|)`. -/
theorem integral_norm_mellin_besselK_le {ν ρ : ℂ} (h : |ν.re| < ρ.re) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ρ - 1) * besselK ν t‖ ≤
      Real.Gamma ρ.re * 2 ^ ρ.re / (ρ.re - |ν.re|) := by
  have hρ : 0 < ρ.re := lt_of_le_of_lt (abs_nonneg _) h
  have hI := integrable_bkProd h
  have hnorm := hI.norm
  have hsw := integral_integral_swap (f := fun t u ↦ ‖bkProd ν ρ (t, u)‖) hnorm
  have step1 : ∀ t : ℝ, ‖(t : ℂ) ^ (ρ - 1) * besselK ν t‖ ≤
      (1 / 2) * ∫ u : ℝ, ‖bkProd ν ρ (t, u)‖ := by
    intro t
    have e : (t : ℂ) ^ (ρ - 1) * besselK ν t = (1 / 2 : ℂ) * ∫ u : ℝ, bkProd ν ρ (t, u) := by
      rw [bkProd_outer]; ring
    rw [e, norm_mul]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num)
  have hint2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * ∫ u : ℝ, ‖bkProd ν ρ (t, u)‖)
      (volume.restrict (Ioi 0)) := hnorm.integral_prod_left.const_mul _
  calc ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (ρ - 1) * besselK ν t‖
      ≤ ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * ∫ u : ℝ, ‖bkProd ν ρ (t, u)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint2
          (Eventually.of_forall step1)
    _ = (1 / 2) * ∫ u : ℝ, ∫ t in Ioi (0 : ℝ), ‖bkProd ν ρ (t, u)‖ := by
        rw [integral_const_mul, hsw]
    _ = (1 / 2) * ∫ u : ℝ, Real.exp (ν.re * u) * ((1 / Real.cosh u) ^ ρ.re *
          Real.Gamma ρ.re) := by simp_rw [norm_bkProd_inner hρ]
    _ ≤ (1 / 2) * ∫ u : ℝ, Real.Gamma ρ.re * 2 ^ ρ.re *
          Real.exp (-((ρ.re - |ν.re|) * |u|)) := by
        gcongr
        · refine Integrable.mono' ((integrable_exp_neg_mul_abs
            (by linarith : 0 < ρ.re - |ν.re|)).const_mul (Real.Gamma ρ.re * 2 ^ ρ.re))
            (by fun_prop) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (by have := Real.cosh_pos u; positivity)]
          exact bk_dom_le h u
        · exact (integrable_exp_neg_mul_abs (by linarith)).const_mul _
        · exact fun u ↦ bk_dom_le h u
    _ = Real.Gamma ρ.re * 2 ^ ρ.re / (ρ.re - |ν.re|) := by
        rw [integral_const_mul, integral_exp_neg_mul_abs (by linarith)]
        field_simp

end QSeries.Analytic
