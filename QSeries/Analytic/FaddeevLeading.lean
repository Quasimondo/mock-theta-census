module

public import QSeries.Analytic.Faddeev
public import QSeries.Analytic.SinhFourier
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The leading term of Faddeev's integral on the line `Im σ = ½`

On the line `σ = t + i/2` one has `sinh(πσ) = i·cosh(πt)`, so the integrals
`L(w) = ∫ e^{−iwσ}/(4σ²·sinh πσ) dt` (`fadLi`) and Faddeev's integral `fadInt x w (1/2)` converge
for `|Im w| ≤ π`. With `r₁(u) = 1/sinh u − 1/u`:

* `integrable_fadLi_integrand`, `norm_fadLi_integrand_le`: `|e^{−iwσ}/(4σ² sinh πσ)| ≤
  2e^{Re w/2}/(1 + 4t²)` for `|Im w| ≤ π`;
* `hasDerivAt_fadLi`: `L′(w) = −(i/4)·G₁(w)` for `|Im w| < π`, `G₁ = sinhG 1 · (1/2)`;
* `sinhG_one_eq_log`: `G₁(w) = −2 log(1 + e^w)` for `|Im w| < π`;
* `tendsto_fadLi_atBot`: `L(w) → 0` as `w → −∞` along `ℝ`;
* `norm_inv_sinh_sub_inv_le`: `|r₁(u)| ≤ 10|u|/(1 + |u|²)` for `|Im u| ≤ 2/5`;
* `norm_fadInt_sub_fadLi_le`: for real `0 < x ≤ ¼` and `|Im w| ≤ π`,
  `|fadInt x w (1/2) − L(w)/(πx)| ≤ 5π·e^{Re w/2}`.

Together with `L(w) = −(i/2)·Li₂(−e^w)` (proved in `MockTheta/N47F.lean`, where `Li₂` is
available) this is Lemma F of addendum v16 of the mock theta census at real `x`: the proof there
moves Faddeev's contour to `Im σ = ½` and bounds `r₁` on the new line.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

/-- The point `σ = t + i/2` of the line `Im σ = ½`. -/
noncomputable abbrev halfPt (t : ℝ) : ℂ := (t : ℂ) + ((1 / 2 : ℝ) : ℂ) * I

/-- `L(w) = ∫ e^{−iwσ}/(4σ²·sinh πσ) dt` over `σ = t + i/2`. -/
noncomputable def fadLi (w : ℂ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t))

/-! ### The line `Im σ = ½` -/

lemma sinh_halfPt (t : ℝ) : Complex.sinh (π * halfPt t) = I * Real.cosh (π * t) := by
  have e : (π : ℂ) * halfPt t = ((π * t : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * I := by
    simp only [halfPt]; push_cast; ring
  rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sin, ← ofReal_cos,
    Real.cos_pi_div_two, Real.sin_pi_div_two, ← ofReal_cosh]
  simp only [ofReal_zero, mul_zero, ofReal_one, one_mul, ofReal_mul]
  ring

lemma norm_sinh_halfPt (t : ℝ) : ‖Complex.sinh (π * halfPt t)‖ = Real.cosh (π * t) := by
  rw [sinh_halfPt, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.cosh_pos _).le]

lemma exp_le_two_cosh (t : ℝ) : Real.exp (π * |t|) ≤ 2 * Real.cosh (π * t) := by
  rw [Real.cosh_eq]
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; have := Real.exp_pos (-(π * t)); linarith
  · rw [abs_of_nonpos h]
    have := Real.exp_pos (π * t)
    rw [show π * -t = -(π * t) by ring]; linarith

lemma normSq_halfPt (t : ℝ) : ‖halfPt t‖ ^ 2 = t ^ 2 + 1 / 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [halfPt, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_zero, add_im, mul_im, zero_add, add_zero]
  norm_num; ring

lemma half_le_norm_halfPt (t : ℝ) : 1 / 2 ≤ ‖halfPt t‖ := by
  have h := normSq_halfPt t
  nlinarith [norm_nonneg (halfPt t), sq_nonneg t]

lemma halfPt_ne_zero (t : ℝ) : halfPt t ≠ 0 := fun h ↦ by
  have := half_le_norm_halfPt t; rw [h, norm_zero] at this; norm_num at this

lemma sinh_halfPt_ne_zero (t : ℝ) : Complex.sinh (π * halfPt t) ≠ 0 := fun h ↦ by
  have := norm_sinh_halfPt t; rw [h, norm_zero] at this; linarith [Real.cosh_pos (π * t)]

lemma norm_cexp_halfPt (w : ℂ) (t : ℝ) :
    ‖cexp (-(I * w * halfPt t))‖ = Real.exp (w.im * t + 1 / 2 * w.re) :=
  norm_cexp_fad w (1 / 2) t

/-- `|e^{−iwσ}|/(4|σ|·|sinh πσ|) ≤ e^{Re w/2}/(2|σ|)` for `|Im w| ≤ π`. -/
lemma norm_exp_div_sinh_le {w : ℂ} (hw : |w.im| ≤ π) (t : ℝ) :
    ‖cexp (-(I * w * halfPt t))‖ / (4 * ‖halfPt t‖ * ‖Complex.sinh (π * halfPt t)‖) ≤
      Real.exp (w.re / 2) / (2 * ‖halfPt t‖) := by
  have hσ : 0 < ‖halfPt t‖ := lt_of_lt_of_le (by norm_num) (half_le_norm_halfPt t)
  have hc := Real.cosh_pos (π * t)
  rw [norm_cexp_halfPt, norm_sinh_halfPt, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.exp (w.im * t + 1 / 2 * w.re) ≤ Real.exp (w.re / 2) * Real.exp (π * |t|) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have : w.im * t ≤ π * |t| := by
      calc w.im * t ≤ |w.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ π * |t| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    linarith
  have h2 := exp_le_two_cosh t
  have h3 : 0 < Real.exp (w.re / 2) := Real.exp_pos _
  calc Real.exp (w.im * t + 1 / 2 * w.re) * (2 * ‖halfPt t‖) ≤
        Real.exp (w.re / 2) * (2 * Real.cosh (π * t)) * (2 * ‖halfPt t‖) := by
        gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 h3.le)
    _ = Real.exp (w.re / 2) * (4 * ‖halfPt t‖ * Real.cosh (π * t)) := by ring

/-! ### The integral `L` -/

lemma continuous_fadLi_integrand (w : ℂ) :
    Continuous fun t : ℝ ↦
      cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t)) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (halfPt_ne_zero t)))
    (sinh_halfPt_ne_zero t)

/-- `|e^{−iwσ}/(4σ² sinh πσ)| ≤ 2e^{Re w/2}/(1 + (2t)²)` for `|Im w| ≤ π`. -/
lemma norm_fadLi_integrand_le {w : ℂ} (hw : |w.im| ≤ π) (t : ℝ) :
    ‖cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t))‖ ≤
      2 * Real.exp (w.re / 2) * (1 + (2 * t) ^ 2)⁻¹ := by
  have hσ : 0 < ‖halfPt t‖ := lt_of_lt_of_le (by norm_num) (half_le_norm_halfPt t)
  have h := norm_exp_div_sinh_le hw t
  have e : ‖cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t))‖ =
      ‖cexp (-(I * w * halfPt t))‖ / (4 * ‖halfPt t‖ * ‖Complex.sinh (π * halfPt t)‖) /
        ‖halfPt t‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]; field_simp
  rw [e, div_le_iff₀ hσ]
  refine h.trans (le_of_eq_of_le rfl ?_)
  rw [div_le_iff₀ (by positivity)]
  have h4 := normSq_halfPt t
  have : (1 + (2 * t) ^ 2)⁻¹ * (‖halfPt t‖ * (2 * ‖halfPt t‖)) = 1 / 2 := by
    rw [mul_comm ‖halfPt t‖, mul_assoc, ← sq, h4]; field_simp; ring
  nlinarith [Real.exp_pos (w.re / 2)]

lemma integrable_inv_one_add_two_mul_sq :
    Integrable fun t : ℝ ↦ (1 + (2 * t) ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 : ℝ) ≠ 0)

lemma integrable_fadLi_integrand {w : ℂ} (hw : |w.im| ≤ π) :
    Integrable fun t : ℝ ↦
      cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t)) :=
  (integrable_inv_one_add_two_mul_sq.const_mul (2 * Real.exp (w.re / 2))).mono'
    (continuous_fadLi_integrand w).aestronglyMeasurable
    (Eventually.of_forall (norm_fadLi_integrand_le hw))

/-- `|L(w)| ≤ π·e^{Re w/2}` for `|Im w| ≤ π`. -/
lemma norm_fadLi_le {w : ℂ} (hw : |w.im| ≤ π) : ‖fadLi w‖ ≤ π * Real.exp (w.re / 2) := by
  have hint : ∫ t : ℝ, (1 + (2 * t) ^ 2)⁻¹ = π / 2 := by
    have := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) 2
    rw [this, integral_univ_inv_one_add_sq]; norm_num; ring
  calc ‖fadLi w‖ ≤ ∫ t : ℝ, 2 * Real.exp (w.re / 2) * (1 + (2 * t) ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le (integrable_inv_one_add_two_mul_sq.const_mul _)
          (Eventually.of_forall (norm_fadLi_integrand_le hw))
    _ = π * Real.exp (w.re / 2) := by rw [integral_const_mul, hint]; ring

/-- `L(w) → 0` as `w → −∞` along `ℝ`. -/
theorem tendsto_fadLi_atBot : Tendsto (fun s : ℝ ↦ fadLi s) atBot (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ π * Real.exp (s / 2)) atBot (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
    simpa using this.const_mul π
  refine squeeze_zero_norm (fun s ↦ ?_) hlim
  have := norm_fadLi_le (w := (s : ℂ)) (by simp [Real.pi_pos.le])
  simpa using this

/-- `L′(w) = −(i/4)·G₁(w)` for `|Im w| < π`, `G₁(w) = sinhG 1 w (1/2)`. -/
theorem hasDerivAt_fadLi {w : ℂ} (hw : |w.im| < π) :
    HasDerivAt fadLi (-(I / 4) * sinhG 1 w (1 / 2)) w := by
  set ε := (π - |w.im|) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set ν := |w.im| + ε
  have hν : ν < π := by simp only [ν, ε]; linarith
  have hball : ∀ z ∈ ball w ε, |z.im| ≤ ν ∧ z.re ≤ w.re + ε := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_im_le_norm (z - w)
    have h2 := abs_re_le_norm (z - w)
    rw [sub_im] at h1
    rw [sub_re] at h2
    constructor
    · have := abs_sub_abs_le_abs_sub z.im w.im; simp only [ν]; linarith
    · have := le_abs_self (z.re - w.re); linarith
  have hκ : 0 < π - ν := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := w)
    (F := fun z (t : ℝ) ↦
      cexp (-(I * z * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t)))
    (F' := fun z (t : ℝ) ↦
      -(I / 4) * (cexp (-(I * z * halfPt t)) / (halfPt t * Complex.sinh (π * 1 * halfPt t))))
    (bound := fun t ↦ Real.exp ((w.re + ε) / 2) * Real.exp (-((π - ν) * |t|)))
    (ball_mem_nhds w hε)
    (Eventually.of_forall fun z ↦ (continuous_fadLi_integrand z).aestronglyMeasurable)
    (integrable_fadLi_integrand hw.le)
    (by
      refine Continuous.aestronglyMeasurable (continuous_const.mul ?_)
      refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
      rw [mul_one]; exact mul_ne_zero (halfPt_ne_zero t) (sinh_halfPt_ne_zero t))
    (Eventually.of_forall fun t z hz ↦ by
      obtain ⟨hz1, hz2⟩ := hball z hz
      have hσ : 0 < ‖halfPt t‖ := lt_of_lt_of_le (by norm_num) (half_le_norm_halfPt t)
      have hc := Real.cosh_pos (π * t)
      rw [norm_mul, norm_div, norm_mul, mul_one, norm_neg, norm_div, Complex.norm_I,
        Complex.norm_ofNat, norm_cexp_halfPt, norm_sinh_halfPt]
      have h1 : Real.exp (z.im * t + 1 / 2 * z.re) ≤
          Real.exp ((w.re + ε) / 2) * Real.exp (ν * |t|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
        have : z.im * t ≤ ν * |t| := by
          calc z.im * t ≤ |z.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
            _ ≤ ν * |t| := mul_le_mul_of_nonneg_right hz1 (abs_nonneg _)
        linarith
      have h2 := exp_le_two_cosh t
      have h3 : Real.exp (ν * |t|) = Real.exp (-((π - ν) * |t|)) * Real.exp (π * |t|) := by
        rw [← Real.exp_add]; ring_nf
      have hE := Real.exp_pos ((w.re + ε) / 2)
      have hE2 := Real.exp_pos (-((π - ν) * |t|))
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have h4 : 1 ≤ 2 * ‖halfPt t‖ := by linarith [half_le_norm_halfPt t]
      calc 1 / 4 * Real.exp (z.im * t + 1 / 2 * z.re) ≤
            1 / 4 * (Real.exp ((w.re + ε) / 2) * (Real.exp (-((π - ν) * |t|)) *
              (2 * Real.cosh (π * t)))) := by
            gcongr; exact h1.trans (by rw [h3]; gcongr)
        _ ≤ Real.exp ((w.re + ε) / 2) * Real.exp (-((π - ν) * |t|)) *
              (‖halfPt t‖ * Real.cosh (π * t)) := by
            have : 0 ≤ Real.exp ((w.re + ε) / 2) * Real.exp (-((π - ν) * |t|)) *
                Real.cosh (π * t) := by positivity
            nlinarith)
    ((integrable_exp_neg_mul_abs hκ).const_mul _)
    (Eventually.of_forall fun t z _ ↦ by
      have h1 : HasDerivAt (fun z ↦ -(I * z * halfPt t)) (-(I * halfPt t)) z := by
        convert hasDerivAt_mul_const (-(I * halfPt t)) using 1
        ext z; ring
      refine ((HasDerivAt.cexp h1).div_const _).congr_deriv ?_
      have h0 := halfPt_ne_zero t
      have hS := sinh_halfPt_ne_zero t
      rw [mul_one]
      field_simp)
  have e : (∫ t : ℝ, -(I / 4) *
      (cexp (-(I * w * halfPt t)) / (halfPt t * Complex.sinh (π * 1 * halfPt t)))) =
      -(I / 4) * sinhG 1 w (1 / 2) := by
    rw [integral_const_mul]; rfl
  rw [e] at key
  exact key.2

/-! ### `G₁(w) = −2 log(1 + e^w)` -/

/-- `1 + e^w` is in the slit plane for `|Im w| < π`. -/
lemma one_add_exp_mem_slitPlane {w : ℂ} (hw : |w.im| < π) : 1 + cexp w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have him : (1 + cexp w).im = Real.exp w.re * Real.sin w.im := by
    rw [add_im, one_im, zero_add, Complex.exp_im]
  rw [him] at h2
  have hs : Real.sin w.im = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  have h0 : w.im = 0 := by
    rcases (abs_lt.1 hw) with ⟨ha, hb⟩
    rcases lt_trichotomy w.im 0 with hn | hz | hp
    · have := Real.sin_neg_of_neg_of_neg_pi_lt hn ha; linarith
    · exact hz
    · have := Real.sin_pos_of_pos_of_lt_pi hp hb; linarith
  have hre : (1 + cexp w).re = 1 + Real.exp w.re * Real.cos w.im := by
    rw [add_re, one_re, Complex.exp_re]
  rw [hre, h0, Real.cos_zero, mul_one] at h1
  linarith [Real.exp_pos w.re]

/-- **`G₁(w) = −2 log(1 + e^w)`** on the strip `|Im w| < π`. -/
theorem sinhG_one_eq_log {w : ℂ} (hw : |w.im| < π) :
    sinhG 1 w (1 / 2) = -2 * Complex.log (1 + cexp w) := by
  have h1re : (0 : ℝ) < (1 : ℂ).re := by simp
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hca : (1 / 2 : ℝ) < ((1 : ℂ)⁻¹).re := by simp; norm_num
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-π) π
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUc : Convex ℝ U := (convex_Ioo (-π) π).linear_preimage Complex.imLm
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < π := fun z ↦ by simp [U, abs_lt]
  set H : ℂ → ℂ := fun z ↦ sinhG 1 z (1 / 2) + 2 * Complex.log (1 + cexp z)
  have hH : ∀ z ∈ U, HasDerivAt H 0 z := by
    intro z hz
    have hz' := (hmem z).1 hz
    have hz1 : |z.im| < π * (1 : ℂ).re := by simpa using hz'
    have hG := hasDerivAt_sinhG h1re hc hca hz1
    have hK := sinhK_mul_one_add_exp h1re hc hca hz1
    simp only [div_one] at hK
    have hslit := one_add_exp_mem_slitPlane hz'
    have hne : 1 + cexp z ≠ 0 := slitPlane_ne_zero hslit
    have hL : HasDerivAt (fun z ↦ Complex.log (1 + cexp z)) (cexp z / (1 + cexp z)) z := by
      have := ((hasDerivAt_exp z).const_add 1).clog hslit
      simpa [div_eq_mul_inv, mul_comm] using this
    refine (hG.add (hL.const_mul 2)).congr_deriv ?_
    field_simp
    linear_combination (-I) * hK + 2 * cexp z * I_sq
  have hdiff : DifferentiableOn ℂ H U := fun z hz ↦
    (hH z hz).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv H) 0 := fun z hz ↦ (hH z hz).deriv
  have hconst : ∀ s : ℝ, H w = H s := fun s ↦
    hU.is_const_of_deriv_eq_zero hUc.isPreconnected hdiff hderiv ((hmem w).2 hw)
      ((hmem s).2 (by simpa using Real.pi_pos))
  -- `H(s) → 0` as `s → −∞`
  have hA := (integrable_exp_mul_inv_norm_sinh h1re hc hca (ν := 0)
    (by simpa using Real.pi_pos)).const_mul (1 / 2 : ℝ)⁻¹
  set A := ∫ t : ℝ, (1 / 2 : ℝ)⁻¹ * (Real.exp (0 * |t|) *
    ‖Complex.sinh (π * 1 * (t + (1 / 2 : ℝ) * I))‖⁻¹)
  have hG0 : Tendsto (fun s : ℝ ↦ sinhG 1 s (1 / 2)) atBot (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ Real.exp (s * (1 / 2)) * A) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const hc)).mul_const A
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hA.const_mul _) (Eventually.of_forall fun t ↦ ?_)
    have hσ : (1 / 2 : ℝ) ≤ ‖(t : ℂ) + (1 / 2 : ℝ) * I‖ := by
      have := abs_im_le_norm ((t : ℂ) + (1 / 2 : ℝ) * I)
      rwa [im_line_point, abs_of_pos hc] at this
    rw [norm_div, norm_mul, norm_cexp_neg_I_mul, re_line_point, im_line_point, ofReal_im,
      ofReal_re, zero_mul, zero_add, zero_mul, Real.exp_zero, one_mul, div_eq_mul_inv, mul_inv]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_anti₀ hc hσ)
      (inv_nonneg.2 (norm_nonneg _))) (Real.exp_pos _).le
  have hlog0 : Tendsto (fun s : ℝ ↦ 2 * Complex.log (1 + cexp s)) atBot (𝓝 0) := by
    have hE : Tendsto (fun s : ℝ ↦ cexp s) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [Complex.norm_exp] using Real.tendsto_exp_atBot
    have hc1 : ContinuousAt (fun z : ℂ ↦ 2 * Complex.log (1 + z)) 0 := by
      have : ContinuousAt (fun z : ℂ ↦ Complex.log (1 + z)) 0 :=
        (continuousAt_clog (by simp)).comp (continuous_const.add continuous_id).continuousAt
      exact continuousAt_const.mul this
    have := hc1.tendsto.comp hE
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun s : ℝ ↦ H s) atBot (𝓝 0) := by
    have := hG0.add hlog0; rw [add_zero] at this; exact this
  have h0 : H w = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr hconst) hlim
  simp only [H] at h0
  linear_combination h0

/-! ### The remainder `r₁(u) = 1/sinh u − 1/u` -/

/-- `|sinh u − u| ≤ (2/9)|u|³` for `|u| ≤ 1`. -/
lemma norm_sinh_sub_self_le {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.sinh u - u‖ ≤ 2 / 9 * ‖u‖ ^ 3 := by
  have h1 := Complex.exp_bound hu (n := 3) (by norm_num)
  have h2 := Complex.exp_bound (x := -u) (by rwa [norm_neg]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, norm_neg] at h1 h2
  norm_num at h1 h2
  have e : Complex.sinh u - u = ((cexp u - (1 + u + u ^ 2 / 2)) -
      (cexp (-u) - (1 + -u + (-u) ^ 2 / 2))) / 2 := by
    rw [Complex.sinh]; ring
  rw [e, norm_div, Complex.norm_ofNat]
  have h3 := norm_sub_le (cexp u - (1 + u + u ^ 2 / 2)) (cexp (-u) - (1 + -u + (-u) ^ 2 / 2))
  have h1' : ‖cexp u - (1 + u + u ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 * (2 / 9) := by
    convert h1 using 3
  have h2' : ‖cexp (-u) - (1 + -u + (-u) ^ 2 / 2)‖ ≤ ‖u‖ ^ 3 * (2 / 9) := by
    convert h2 using 3; ring
  linarith

/-- `|1/sinh u − 1/u| ≤ 10|u|/(1 + |u|²)` for `u ≠ 0`, `|Im u| ≤ 2/5` (and `sinh u ≠ 0`). -/
lemma norm_inv_sinh_sub_inv_le {u : ℂ} (hu0 : u ≠ 0) (him : |u.im| ≤ 2 / 5) :
    Complex.sinh u ≠ 0 ∧ ‖(Complex.sinh u)⁻¹ - u⁻¹‖ ≤ 10 * ‖u‖ / (1 + ‖u‖ ^ 2) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  rcases le_or_gt ‖u‖ 1 with h1 | h1
  · have hs := norm_sinh_sub_self_le h1
    have hS : 7 / 9 * ‖u‖ ≤ ‖Complex.sinh u‖ := by
      have := norm_sub_norm_le u (u - Complex.sinh u)
      rw [sub_sub_cancel, norm_sub_rev] at this
      nlinarith [pow_le_one₀ hn.le h1 (n := 2)]
    have hS0 : Complex.sinh u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS; nlinarith
    refine ⟨hS0, ?_⟩
    have e : (Complex.sinh u)⁻¹ - u⁻¹ = (u - Complex.sinh u) / (u * Complex.sinh u) := by
      field_simp
    rw [e, norm_div, norm_mul, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ hn.le h1
    calc ‖Complex.sinh u - u‖ * (1 + ‖u‖ ^ 2) ≤ 2 / 9 * ‖u‖ ^ 3 * 2 := by
          gcongr; linarith
      _ ≤ 10 * ‖u‖ * (‖u‖ * (7 / 9 * ‖u‖)) := by nlinarith [pow_pos hn 3]
      _ ≤ 10 * ‖u‖ * (‖u‖ * ‖Complex.sinh u‖) := by gcongr
  · have hre : 3 / 5 * ‖u‖ ≤ |u.re| := by
      have := Complex.norm_le_abs_re_add_abs_im u; linarith
    have hS : 3 / 10 * ‖u‖ ≤ ‖Complex.sinh u‖ := by
      have := half_exp_abs_re_sub_half_le_norm_sinh u
      have := Real.add_one_le_exp |u.re|
      linarith
    have hS0 : Complex.sinh u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hS; nlinarith
    refine ⟨hS0, ?_⟩
    have hSp : 0 < ‖Complex.sinh u‖ := norm_pos_iff.2 hS0
    calc ‖(Complex.sinh u)⁻¹ - u⁻¹‖ ≤ ‖(Complex.sinh u)⁻¹‖ + ‖u⁻¹‖ := norm_sub_le _ _
      _ = ‖Complex.sinh u‖⁻¹ + ‖u‖⁻¹ := by rw [norm_inv, norm_inv]
      _ ≤ (10 / 3) * ‖u‖⁻¹ + ‖u‖⁻¹ := by
          gcongr
          rw [inv_le_comm₀ hSp (by positivity)]
          calc (10 / 3 * ‖u‖⁻¹)⁻¹ = 3 / 10 * ‖u‖ := by field_simp
            _ ≤ _ := hS
      _ ≤ 10 * ‖u‖ / (1 + ‖u‖ ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hn.ne'
          nlinarith

/-! ### Faddeev's integral minus its leading term -/

/-- **Faddeev's integral minus its leading term**: for real `0 < x ≤ ¼` and `|Im w| ≤ π`,
`|fadInt x w (1/2) − L(w)/(πx)| ≤ 5π·e^{Re w/2}`. -/
theorem norm_fadInt_sub_fadLi_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) {w : ℂ}
    (hw : |w.im| ≤ π) :
    ‖fadInt x w (1 / 2) - fadLi w / (π * x)‖ ≤ 5 * π * Real.exp (w.re / 2) := by
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hπx : (0 : ℝ) < π * x := by positivity
  have hπx0 : ((π : ℂ) * x) ≠ 0 := by exact_mod_cast hπx.ne'
  have hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hcx : (1 / 2 : ℝ) < (((x : ℂ))⁻¹).re := by
    rw [← ofReal_inv, ofReal_re]
    rw [lt_inv_comm₀ (by norm_num) hx0]; linarith
  set f : ℝ → ℂ := fun t ↦ cexp (-(I * w * (t + (1 / 2 : ℝ) * I))) / fadDen x (1 / 2) t
  set g : ℝ → ℂ := fun t ↦
    cexp (-(I * w * halfPt t)) / (4 * halfPt t ^ 2 * Complex.sinh (π * halfPt t))
  set r : ℝ → ℂ := fun t ↦ f t - g t / (π * x)
  have hf : Continuous f := continuous_fad_integrand (by norm_num) hc1 hcx w
  have hg : Integrable g := integrable_fadLi_integrand hw
  set B : ℝ → ℝ := fun t ↦ 5 * π * x * Real.exp (w.re / 2) * (1 + (π * x * t) ^ 2)⁻¹
  have hB : Integrable B :=
    (integrable_inv_one_add_sq.comp_mul_left' hπx.ne').const_mul (5 * π * x * Real.exp (w.re / 2))
  have hr : ∀ t, ‖r t‖ ≤ B t := by
    intro t
    set σ := halfPt t
    set S := Complex.sinh (π * σ)
    set u : ℂ := π * x * σ
    have hσ0 : σ ≠ 0 := halfPt_ne_zero t
    have hS0 : S ≠ 0 := sinh_halfPt_ne_zero t
    have hu0 : u ≠ 0 := mul_ne_zero hπx0 hσ0
    have him : |u.im| ≤ 2 / 5 := by
      have : u.im = π * x / 2 := by
        simp only [u, σ, halfPt, mul_im, mul_re, ofReal_re, ofReal_im, add_re, add_im, I_re,
          I_im]; norm_num; ring
      rw [this, abs_of_pos (by positivity)]; nlinarith
    obtain ⟨hsu, hr₁⟩ := norm_inv_sinh_sub_inv_le hu0 him
    have e : r t = cexp (-(I * w * σ)) * ((Complex.sinh u)⁻¹ - u⁻¹) / (4 * σ * S) := by
      simp only [r, f, g, fadDen]
      change cexp (-(I * w * σ)) / (4 * σ * S * Complex.sinh u) -
        cexp (-(I * w * σ)) / (4 * σ ^ 2 * S) / (π * x) = _
      have hu : u = π * x * σ := rfl
      have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
      have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp
      rw [hu]; ring
    have hnu : ‖u‖ = π * x * ‖σ‖ := by
      simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le,
        Real.norm_of_nonneg hx0.le]
    have hσn : 0 < ‖σ‖ := norm_pos_iff.2 hσ0
    have hE := norm_exp_div_sinh_le hw t
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have e2 : ‖cexp (-(I * w * σ))‖ * ‖(Complex.sinh u)⁻¹ - u⁻¹‖ / (4 * ‖σ‖ * ‖S‖) =
        ‖cexp (-(I * w * σ))‖ / (4 * ‖σ‖ * ‖S‖) * ‖(Complex.sinh u)⁻¹ - u⁻¹‖ := by ring
    rw [e2]
    have hsq : (π * x * t) ^ 2 ≤ ‖u‖ ^ 2 := by
      have h4 : ‖σ‖ ^ 2 = t ^ 2 + 1 / 4 := normSq_halfPt t
      rw [hnu, mul_pow, mul_pow (π * x), h4]; nlinarith [sq_nonneg (π * x)]
    calc ‖cexp (-(I * w * σ))‖ / (4 * ‖σ‖ * ‖S‖) * ‖(Complex.sinh u)⁻¹ - u⁻¹‖ ≤
          Real.exp (w.re / 2) / (2 * ‖σ‖) * (10 * ‖u‖ / (1 + ‖u‖ ^ 2)) := by
          gcongr
      _ = 5 * π * x * Real.exp (w.re / 2) * (1 + ‖u‖ ^ 2)⁻¹ := by
          rw [hnu]; field_simp; ring
      _ ≤ B t := by
          simp only [B]
          gcongr
  have hrI : Integrable r :=
    hB.mono' ((hf.sub ((continuous_fadLi_integrand w).div_const _)).aestronglyMeasurable)
      (Eventually.of_forall hr)
  have hfI : Integrable f := by
    have : f = fun t ↦ g t / (π * x) + r t := by ext t; simp only [r]; ring
    rw [this]; exact (hg.div_const _).add hrI
  have e : fadInt x w (1 / 2) - fadLi w / (π * x) = ∫ t, r t := by
    simp only [r]
    rw [integral_sub hfI (hg.div_const _), integral_div]
    rfl
  rw [e]
  have hBint : ∫ t, B t = 5 * π * Real.exp (w.re / 2) := by
    simp only [B]
    rw [integral_const_mul]
    have := Measure.integral_comp_mul_left (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (π * x)
    rw [this, integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hπx), smul_eq_mul]
    field_simp
  calc ‖∫ t, r t‖ ≤ ∫ t, B t := norm_integral_le_of_norm_le hB (Eventually.of_forall hr)
    _ = _ := hBint

end QSeries.Analytic
