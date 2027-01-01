module

public import QSeries.Borel.Defs
public import QSeries.Analytic.ParamHolo
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Borel summation: basic analytic properties

* `integral_exp_mul_pow`, `laplace_pow_div_factorial`: for `Re s > 0`,
  `∫₀^∞ e^{−st} tᵏ dt = k!/s^{k+1}`, i.e. the Laplace transform of `tᵏ/k!` is `1/s^{k+1}`
  (with the special cases `laplace 1 s = 1/s`, `laplace t s = 1/s²`);
* `laplaceRay_pow_div_factorial`, `borelSum_pow_div_factorial`: for `Re(e^{iθ}/z) > 0`, the
  Laplace transform of `ζᵏ/k!` along the ray `e^{iθ}[0, ∞)` is `z^{k+1}` and its Borel sum is
  `zᵏ` (and the `θ = 0` versions under `Re(1/z) > 0`);
* `hasSum_borelTransform`, `norm_borelTransform_le`, `differentiableOn_borelTransform`: if
  `‖aₖ‖ ≤ A σᵏ k!` with `σ > 0`, the Borel transform `Σ aₖζᵏ/k!` converges for `‖ζ‖ < 1/σ`, is
  bounded there by `A/(1 − σ‖ζ‖)` and is holomorphic on the disc `‖ζ‖ < 1/σ`;
* `integrableOn_laplace`, `norm_laplace_le`, `differentiableOn_laplace`: if `g` is continuous on
  `[0, ∞)` with `‖g t‖ ≤ K e^{ct}`, then the Laplace integral converges absolutely for
  `Re s > c`, `‖laplace g s‖ ≤ K/(Re s − c)`, and `laplace g` is holomorphic on `Re s > c`;
* `integrableOn_laplaceRay`, `differentiableOn_laplaceRay`, `differentiableOn_borelSum`: if
  `t ↦ B(e^{iθ}t)` is continuous on `[0, ∞)` with `‖B(e^{iθ}t)‖ ≤ K e^{ct}`, then the integral
  defining `laplaceRay θ B z` converges absolutely, and `laplaceRay θ B` and `borelSum θ B` are
  holomorphic, on `{z ≠ 0 : Re(e^{iθ}/z) > c}`.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology

noncomputable section

namespace QSeries.Borel


/-! ### Laplace transforms of monomials -/

/-- `‖e^{−st}‖ = e^{−(Re s)t}` for real `t`. -/
lemma norm_cexp_neg_mul_ofReal (s : ℂ) (t : ℝ) :
    ‖cexp (-(s * t))‖ = Real.exp (-(s.re * t)) := by
  rw [Complex.norm_exp]; simp

/-- `t ↦ e^{−st} tᵏ` is integrable on `(0, ∞)` for `Re s > 0`. -/
theorem integrableOn_exp_mul_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * (t : ℂ) ^ k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) (b := s.re)
    (by linarith [k.cast_nonneg (α := ℝ)]) one_pos hs
  refine h.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
  rw [norm_mul, norm_cexp_neg_mul_ofReal, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt ht), Real.rpow_one, Real.rpow_natCast, neg_mul, mul_comm]

/-- `∫₀^∞ e^{−st} tᵏ dt = k!/s^{k+1}` for `Re s > 0`. -/
theorem integral_exp_mul_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * (t : ℂ) ^ k = k.factorial / s ^ (k + 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  induction k with
  | zero =>
    have := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    simp_rw [neg_mul] at this
    rw [this]; simp
  | succ k ih =>
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := fun t : ℝ => (t : ℂ) ^ (k + 1)) (u' := fun t : ℝ => ((k : ℂ) + 1) * (t : ℂ) ^ k)
      (v := fun t : ℝ => -cexp (-(s * t)) / s) (v' := fun t : ℝ => cexp (-(s * t)))
      (fun t _ => by
        simpa using ((hasDerivAt_id (t : ℂ)).pow (k + 1)).comp_ofReal)
      (fun t _ => by
        have h1 : HasDerivAt (fun y : ℂ => -(s * y)) (-s) (t : ℂ) := by
          convert (hasDerivAt_id (t : ℂ)).const_mul (-s) using 1 <;>
            first | (ext y; simp) | simp
        have h3 : HasDerivAt (fun y : ℂ => -cexp (-(s * y)) / s) (cexp (-(s * t))) (t : ℂ) := by
          convert h1.cexp.neg.div_const s using 1; field_simp
        exact h3.comp_ofReal)
      (by
        refine ((integrableOn_exp_mul_pow hs (k + 1))).congr_fun (fun t _ => ?_)
          measurableSet_Ioi
        simp only [Pi.mul_apply]; ring)
      (by
        refine IntegrableOn.congr_fun
          ((integrableOn_exp_mul_pow hs k).const_mul (-((k : ℂ) + 1) / s))
          (fun t _ => ?_) measurableSet_Ioi
        simp only [Pi.mul_apply]; ring)
      (by
        have hc : Continuous (fun t : ℝ => (t : ℂ) ^ (k + 1) * (-cexp (-(s * t)) / s)) := by
          fun_prop
        have := hc.tendsto 0
        simp only [ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds)
      (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) + 1) s.re
          hs).div_const ‖s‖
        rw [zero_div] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        simp only [Pi.mul_apply, norm_mul, norm_pow, Complex.norm_real, norm_div, norm_neg,
          norm_cexp_neg_mul_ofReal, Real.norm_of_nonneg ht.le]
        rw [← Real.rpow_natCast]; push_cast; ring_nf)
    have e1 : ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * (t : ℂ) ^ (k + 1) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k + 1) * cexp (-(s * t)) := by
      congr 1; ext t; ring
    have e2 : ∫ t in Ioi (0 : ℝ), ((k : ℂ) + 1) * (t : ℂ) ^ k * (-cexp (-(s * t)) / s) =
        -(((k : ℂ) + 1) / s) * ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * (t : ℂ) ^ k := by
      rw [← integral_const_mul]; congr 1; ext t; ring
    rw [e1, hibp, e2, ih, Nat.factorial_succ]
    push_cast; field_simp; ring


/-- The Laplace transform of `tᵏ/k!` is `1/s^{k+1}` for `Re s > 0`. -/
theorem laplace_pow_div_factorial {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    laplace (fun t : ℝ => (t : ℂ) ^ k / (k.factorial : ℂ)) s = (s ^ (k + 1))⁻¹ := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  simp_rw [laplace, ← mul_div_assoc, integral_div, integral_exp_mul_pow hs k]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp

/-- The Laplace transform of `1` is `1/s` for `Re s > 0`. -/
@[simp] theorem laplace_one {s : ℂ} (hs : 0 < s.re) : laplace (fun _ => 1) s = s⁻¹ := by
  simpa using laplace_pow_div_factorial hs 0

/-- The Laplace transform of `t` is `1/s²` for `Re s > 0`. -/
@[simp] theorem laplace_ofReal {s : ℂ} (hs : 0 < s.re) :
    laplace (fun t : ℝ => (t : ℂ)) s = (s ^ 2)⁻¹ := by
  simpa using laplace_pow_div_factorial hs 1

/-- The Laplace transform of `ζᵏ/k!` along the ray `e^{iθ}[0, ∞)` is `z^{k+1}` when
`Re(e^{iθ}/z) > 0`. -/
theorem laplaceRay_pow_div_factorial {θ : ℝ} {z : ℂ} (hz : 0 < (cexp (θ * I) / z).re) (k : ℕ) :
    laplaceRay θ (fun ζ => ζ ^ k / (k.factorial : ℂ)) z = z ^ (k + 1) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have he : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [laplaceRay_eq_laplace]
  have : (fun t : ℝ => (cexp (θ * I) * t) ^ k / (k.factorial : ℂ)) =
      fun t : ℝ => cexp (θ * I) ^ k * ((t : ℂ) ^ k / (k.factorial : ℂ)) := by
    ext t; ring
  rw [this]
  simp_rw [laplace, ← mul_assoc, mul_comm _ (cexp (θ * I) ^ k), mul_assoc, integral_const_mul]
  rw [← laplace, laplace_pow_div_factorial hz k, div_pow, inv_div]
  field_simp
  ring

/-- The Borel sum in direction `θ` of `ζᵏ/k!` is `zᵏ` when `Re(e^{iθ}/z) > 0`. -/
theorem borelSum_pow_div_factorial {θ : ℝ} {z : ℂ} (hz : 0 < (cexp (θ * I) / z).re) (k : ℕ) :
    borelSum θ (fun ζ => ζ ^ k / (k.factorial : ℂ)) z = z ^ k := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [borelSum, laplaceRay_pow_div_factorial hz k]
  field_simp
  ring

/-- `∫₀^∞ e^{−t/z} tᵏ/k! dt = z^{k+1}` when `Re(1/z) > 0`. -/
theorem laplaceRay_zero_pow_div_factorial {z : ℂ} (hz : 0 < (z⁻¹).re) (k : ℕ) :
    laplaceRay 0 (fun ζ => ζ ^ k / (k.factorial : ℂ)) z = z ^ (k + 1) :=
  laplaceRay_pow_div_factorial (by simpa using hz) k

/-- The Borel sum in direction `0` of `ζᵏ/k!` is `zᵏ` when `Re(1/z) > 0`. -/
theorem borelSum_zero_pow_div_factorial {z : ℂ} (hz : 0 < (z⁻¹).re) (k : ℕ) :
    borelSum 0 (fun ζ => ζ ^ k / (k.factorial : ℂ)) z = z ^ k :=
  borelSum_pow_div_factorial (by simpa using hz) k

/-! ### Convergence of the Borel transform -/

/-- Termwise bound `‖aₖζᵏ/k!‖ ≤ A(σ‖ζ‖)ᵏ` from `‖aₖ‖ ≤ Aσᵏk!`. -/
lemma norm_borel_term_le {a : ℕ → ℂ} {A σ : ℝ} (ha : ∀ k, ‖a k‖ ≤ A * σ ^ k * k.factorial)
    (ζ : ℂ) (k : ℕ) : ‖a k * ζ ^ k / (k.factorial : ℂ)‖ ≤ A * (σ * ‖ζ‖) ^ k := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc ‖a k‖ * ‖ζ‖ ^ k ≤ (A * σ ^ k * k.factorial) * ‖ζ‖ ^ k :=
        mul_le_mul_of_nonneg_right (ha k) (by positivity)
    _ = A * (σ * ‖ζ‖) ^ k * k.factorial := by ring

/-- The geometric majorant `Σ A(σ‖ζ‖)ᵏ = A/(1 − σ‖ζ‖)` for `‖ζ‖ < 1/σ`. -/
lemma hasSum_borel_majorant {A σ : ℝ} (hσ : 0 < σ) {ζ : ℂ} (hζ : ‖ζ‖ < σ⁻¹) :
    HasSum (fun k : ℕ => A * (σ * ‖ζ‖) ^ k) (A / (1 - σ * ‖ζ‖)) := by
  have hr : σ * ‖ζ‖ < 1 := by
    calc σ * ‖ζ‖ < σ * σ⁻¹ := mul_lt_mul_of_pos_left hζ hσ
      _ = 1 := mul_inv_cancel₀ hσ.ne'
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (by positivity) hr).mul_left A

/-- If `‖aₖ‖ ≤ Aσᵏk!`, the series `Σ aₖζᵏ/k!` converges to `borelTransform a ζ` for
`‖ζ‖ < 1/σ`. -/
theorem hasSum_borelTransform {a : ℕ → ℂ} {A σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ k, ‖a k‖ ≤ A * σ ^ k * k.factorial) {ζ : ℂ} (hζ : ‖ζ‖ < σ⁻¹) :
    HasSum (fun k => a k * ζ ^ k / (k.factorial : ℂ)) (borelTransform a ζ) :=
  (Summable.of_norm_bounded (hasSum_borel_majorant hσ hζ).summable
    (norm_borel_term_le ha ζ)).hasSum

/-- If `‖aₖ‖ ≤ Aσᵏk!`, then `‖borelTransform a ζ‖ ≤ A/(1 − σ‖ζ‖)` for `‖ζ‖ < 1/σ`. -/
theorem norm_borelTransform_le {a : ℕ → ℂ} {A σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ k, ‖a k‖ ≤ A * σ ^ k * k.factorial) {ζ : ℂ} (hζ : ‖ζ‖ < σ⁻¹) :
    ‖borelTransform a ζ‖ ≤ A / (1 - σ * ‖ζ‖) :=
  tsum_of_norm_bounded (hasSum_borel_majorant hσ hζ) (norm_borel_term_le ha ζ)

/-- If `‖aₖ‖ ≤ Aσᵏk!`, the Borel transform is holomorphic on the disc `‖ζ‖ < 1/σ`. -/
theorem differentiableOn_borelTransform {a : ℕ → ℂ} {A σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ k, ‖a k‖ ≤ A * σ ^ k * k.factorial) :
    DifferentiableOn ℂ (borelTransform a) (Metric.ball 0 σ⁻¹) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  set ρ := (‖z‖ + σ⁻¹) / 2
  have hzρ : ‖z‖ < ρ := by simp only [ρ]; linarith
  have hρ : ρ < σ⁻¹ := by simp only [ρ]; linarith
  have hw : ‖(ρ : ℂ)‖ < σ⁻¹ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg (by simp only [ρ]; positivity)]
  have hd : DifferentiableOn ℂ (borelTransform a) (Metric.ball 0 ρ) := by
    refine differentiableOn_tsum_of_summable_norm (hasSum_borel_majorant (A := A) hσ hw).summable
      (fun k => by fun_prop) Metric.isOpen_ball (fun k w hw' => ?_)
    refine (norm_borel_term_le ha w k).trans ?_
    have hA : 0 ≤ A := (norm_nonneg _).trans (by simpa using ha 0)
    rw [mem_ball_zero_iff] at hw'
    rw [Complex.norm_real, Real.norm_of_nonneg (by simp only [ρ]; positivity)]
    gcongr
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hzρ)))
    |>.differentiableWithinAt

/-! ### Laplace transforms of exponentially bounded functions -/

/-- `‖e^{−st} g(t)‖ ≤ K e^{(c − Re s)t}` for `t ≥ 0` when `‖g t‖ ≤ K e^{ct}`. -/
lemma norm_laplace_integrand_le {g : ℝ → ℂ} {K c : ℝ}
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * Real.exp (c * t)) (s : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(s * t)) * g t‖ ≤ K * Real.exp ((c - s.re) * t) := by
  rw [norm_mul, norm_cexp_neg_mul_ofReal]
  calc Real.exp (-(s.re * t)) * ‖g t‖ ≤ Real.exp (-(s.re * t)) * (K * Real.exp (c * t)) :=
        mul_le_mul_of_nonneg_left (hg t ht) (Real.exp_pos _).le
    _ = K * Real.exp ((c - s.re) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

/-- The Laplace integral of a continuous `g` with `‖g t‖ ≤ K e^{ct}` converges absolutely for
`Re s > c`. -/
theorem integrableOn_laplace {g : ℝ → ℂ} {K c : ℝ} (hc : ContinuousOn g (Ici 0))
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * Real.exp (c * t)) {s : ℂ} (hs : c < s.re) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * g t) (Ioi 0) := by
  refine Integrable.mono'
    ((integrableOn_exp_mul_Ioi (a := c - s.re) (by linarith) 0).const_mul K) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).continuousOn.mul
      (hc.mono Ioi_subset_Ici_self)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    exact norm_laplace_integrand_le hg s (le_of_lt ht)

/-- `‖laplace g s‖ ≤ K/(Re s − c)` when `‖g t‖ ≤ K e^{ct}` on `[0, ∞)` and `Re s > c`. -/
theorem norm_laplace_le {g : ℝ → ℂ} {K c : ℝ}
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * Real.exp (c * t)) {s : ℂ} (hs : c < s.re) :
    ‖laplace g s‖ ≤ K / (s.re - c) := by
  have hint := (integrableOn_exp_mul_Ioi (a := c - s.re) (by linarith) 0).const_mul K
  calc ‖laplace g s‖ ≤ ∫ t in Ioi (0 : ℝ), K * Real.exp ((c - s.re) * t) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
        exact norm_laplace_integrand_le hg s (le_of_lt ht)
    _ = K / (s.re - c) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero]
        have : s.re - c ≠ 0 := by linarith
        have : c - s.re ≠ 0 := by linarith
        field_simp; ring

/-- The Laplace transform of a continuous `g` with `‖g t‖ ≤ K e^{ct}` is holomorphic on
`Re s > c`. -/
theorem differentiableOn_laplace {g : ℝ → ℂ} {K c : ℝ} (hc : ContinuousOn g (Ici 0))
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ K * Real.exp (c * t)) :
    DifferentiableOn ℂ (laplace g) {s | c < s.re} := by
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have heq : laplace g =
      fun s => ∫ t, (Ioi (0 : ℝ)).indicator (fun t => cexp (-(s * t)) * g t) t := by
    ext s; rw [laplace, integral_indicator measurableSet_Ioi]
  rw [heq]
  refine QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex hU
    (fun s hs => ((integrableOn_laplace hc hg hs).integrable_indicator
      measurableSet_Ioi).aestronglyMeasurable) (fun t => ?_) (fun s hs => ?_)
  · by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht]; fun_prop
    · simp only [indicator_of_notMem ht]; fun_prop
  · have hs : c < s.re := hs
    set r := (s.re - c) / 2
    refine ⟨r, by simp only [r]; linarith, (Ioi (0 : ℝ)).indicator
      (fun t => K * Real.exp ((c + r - s.re) * t)),
      IntegrableOn.integrable_indicator ((integrableOn_exp_mul_Ioi (a := c + r - s.re)
        (by simp only [r]; linarith) 0).const_mul K) measurableSet_Ioi, fun y hy t => ?_⟩
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_mem ht]
      have hy' : s.re - r < y.re := by
        have := (abs_re_le_norm (y - s)).trans_lt (mem_ball_iff_norm.mp hy)
        rw [sub_re] at this; linarith [neg_abs_le (y.re - s.re)]
      refine (norm_laplace_integrand_le hg y (le_of_lt ht)).trans ?_
      have hK : 0 ≤ K := by
        have := (norm_nonneg _).trans (hg 0 le_rfl); simpa using this
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt ht))) hK
    · simp [indicator_of_notMem ht]

/-- The integral defining `laplaceRay θ B z` converges absolutely when `Re(e^{iθ}/z) > c`. -/
theorem integrableOn_laplaceRay {θ : ℝ} {B : ℂ → ℂ} {K c : ℝ}
    (hc : ContinuousOn (fun t : ℝ => B (cexp (θ * I) * t)) (Ici 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ‖B (cexp (θ * I) * t)‖ ≤ K * Real.exp (c * t)) {z : ℂ}
    (hz : c < (cexp (θ * I) / z).re) :
    IntegrableOn (fun t : ℝ =>
      cexp (-(cexp (θ * I) * t / z)) * B (cexp (θ * I) * t) * cexp (θ * I)) (Ioi 0) := by
  refine IntegrableOn.congr_fun ((integrableOn_laplace hc hB hz).mul_const (cexp (θ * I)))
    (fun t _ => ?_) measurableSet_Ioi
  rw [mul_div_right_comm]

/-- `laplaceRay θ B` is holomorphic on `{z ≠ 0 : Re(e^{iθ}/z) > c}`. -/
theorem differentiableOn_laplaceRay {θ : ℝ} {B : ℂ → ℂ} {K c : ℝ}
    (hc : ContinuousOn (fun t : ℝ => B (cexp (θ * I) * t)) (Ici 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ‖B (cexp (θ * I) * t)‖ ≤ K * Real.exp (c * t)) :
    DifferentiableOn ℂ (laplaceRay θ B) {z | z ≠ 0 ∧ c < (cexp (θ * I) / z).re} := by
  have heq : laplaceRay θ B = fun z =>
      cexp (θ * I) * laplace (fun t => B (cexp (θ * I) * t)) (cexp (θ * I) / z) := by
    ext z; exact laplaceRay_eq_laplace θ B z
  rw [heq]
  refine DifferentiableOn.const_mul ?_ _
  refine (differentiableOn_laplace hc hB).comp (fun z hz => ?_) (fun z hz => hz.2)
  exact (differentiableAt_const _).div differentiableAt_id hz.1 |>.differentiableWithinAt

/-- `borelSum θ B` is holomorphic on `{z ≠ 0 : Re(e^{iθ}/z) > c}`. -/
theorem differentiableOn_borelSum {θ : ℝ} {B : ℂ → ℂ} {K c : ℝ}
    (hc : ContinuousOn (fun t : ℝ => B (cexp (θ * I) * t)) (Ici 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ‖B (cexp (θ * I) * t)‖ ≤ K * Real.exp (c * t)) :
    DifferentiableOn ℂ (borelSum θ B) {z | z ≠ 0 ∧ c < (cexp (θ * I) / z).re} := by
  have h := differentiableOn_laplaceRay hc hB
  exact (DifferentiableOn.inv differentiableOn_id
    fun z (hz : z ≠ 0 ∧ c < (cexp (θ * I) / z).re) => hz.1).mul h

end QSeries.Borel
