module

public import MockTheta.N60ELaplace
public import MockTheta.N60ELemmaP11iii
import Mathlib.Tactic

/-!
# v58 Lemma P11: the Mordell integral of the sign twist

Notation of v57, v58: `g₂(w) = Σ_{m odd > 0} m·(−2/m)·e^{πim²w/8}` (`MockTheta.N60.n60e_g2`),
`k₂ = e^{−πi/4}/(2√2)` (`n60e_k2`), and the period integral

  `N₂(u) = k₂·∫₀^{i∞} g₂(w)·(w + u)^{−1/2} dw`  (`n60e_N2per`, path `w = iy`, principal root).

* `n60e_lemmaP11_i`: (i) `N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` for `Im u > 0`
  (the right side is `MockTheta.N55.n55b_N2`);
* `n60_lemmaP11`: Lemma P11 whole, (i), (ii), (iii) for the period integral.

Proof of (i) (not the text's route through Lemma P2 of v51): on `w = iy`,
`(iy + u)^{−1/2} = 2e^{−πi/4}·∫₀^∞ e^{−π(y − iu)t²} dt` (a Gaussian integral); Fubini turns
`N₂(u)` into `∫₀^∞ e^{πiut²}·D(t) dt` with the Laplace transform
`D(t) = ∫₀^∞ g₂(iy)·e^{−πt²y} dy = 2√2·h(√2t)`, `h(w) = cosh(πw/2)/cosh(πw)`
(`MockTheta.N60.n60e_D_eq`), and `t = w/√2`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory QSeries.Analytic MockTheta.N55
open scoped Real

noncomputable section

namespace MockTheta.N60

/-- `k₂ = e^{−πi/4}/(2√2)`. -/
def n60e_k2 : ℂ := cexp (-(π * I / 4)) / (2 * (√2 : ℝ))

/-- The period integral `N₂(u) = k₂·∫₀^{i∞} g₂(w)·(w + u)^{−1/2} dw` along `w = iy`. -/
def n60e_N2per (u : ℂ) : ℂ :=
  n60e_k2 * ∫ y in Ioi (0 : ℝ), n60e_g2 (I * y) * (I * y + u) ^ (-(1 / 2) : ℂ) * I

variable {u : ℂ}

/-- `(−i)^{1/2} = e^{−πi/4}`. -/
lemma n60e_negI_cpow_half : (-I) ^ (1 / 2 : ℂ) = cexp (-(π * I / 4)) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I]
  congr 1; ring

/-- The Gaussian representation `(iy + u)^{−1/2} = 2e^{−πi/4}·∫₀^∞ e^{−π(y − iu)t²} dt`. -/
lemma n60e_cpow_eq_gauss (hu : 0 < u.im) {y : ℝ} (hy : 0 < y) :
    (I * y + u) ^ (-(1 / 2) : ℂ) = 2 * cexp (-(π * I / 4)) *
      ∫ t in Ioi (0 : ℝ), cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2) := by
  set W : ℂ := I * y + u with hW
  have hWim : 0 < W.im := by simp [hW]; linarith
  have hb : 0 < (π * (y - I * u) : ℂ).re := by
    simp only [mul_re, ofReal_re, ofReal_im, sub_re, I_re, I_im, zero_mul, sub_zero, one_mul,
      zero_sub, sub_im, mul_im]
    simp; nlinarith [Real.pi_pos]
  rw [integral_gaussian_complex_Ioi hb]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e0 : -I * W = (y : ℂ) - I * u := by rw [hW]; linear_combination (-(y : ℂ)) * I_sq
  have e1 : (π : ℂ) / (π * (y - I * u)) = (-I * W)⁻¹ := by
    rw [e0, div_mul_cancel_left₀ hπ]
  have hre : 0 < (-I * W).re := by simpa using hWim
  have harg1 : (-I * W).arg ≠ π := by
    intro h
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    rw [h, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  have harg2 : (-I).arg + W.arg ∈ Ioc (-π) π := by
    rw [arg_neg_I]
    have h1 := arg_nonneg_iff.2 hWim.le
    have h2 := arg_le_pi W
    constructor <;> linarith [Real.pi_pos]
  have hW0 : W ≠ 0 := fun h ↦ by rw [h, zero_im] at hWim; exact lt_irrefl _ hWim
  have hWh : W ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ hW0 h.1
  rw [e1, inv_cpow _ _ harg1, mul_cpow harg2, n60e_negI_cpow_half,
    show (-(1 / 2) : ℂ) = -(1 / 2 : ℂ) by ring, cpow_neg]
  have he : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  field_simp

/-- `|e^{−π(y − iu)t²}| = e^{−π(y + Im u)t²}`. -/
lemma n60e_norm_gauss (y t : ℝ) :
    ‖cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2)‖ = Real.exp (-(π * (y + u.im)) * t ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, sub_re, I_re, I_im, zero_mul,
    sub_zero, one_mul, zero_sub, sub_im, mul_im]
  norm_cast
  simp [pow_two]

lemma n60e_integrable_prod (hu : 0 < u.im) :
    Integrable (Function.uncurry fun (y t : ℝ) ↦
      (n60e_G y : ℂ) * cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (y t : ℝ) ↦
      (n60e_G y : ℂ) * cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    exact continuous_ofReal.comp_continuousOn
      (n60e_G_continuousOn.comp continuousOn_fst fun p hp ↦ hp.1)
  refine (integrable_prod_iff hmeas).2 ⟨?_, ?_⟩
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
    have hb : 0 < (π * (y - I * u) : ℂ).re := by
      have : 0 < y := hy
      simp; nlinarith [Real.pi_pos]
    simp only [Function.uncurry_apply_pair]
    exact ((integrable_cexp_neg_mul_sq hb).integrableOn).const_mul _
  · have hval : ∀ y : ℝ, 0 < y → ∫ t in Ioi (0 : ℝ),
        ‖Function.uncurry (fun (y t : ℝ) ↦
          (n60e_G y : ℂ) * cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2)) (y, t)‖ =
        |n60e_G y| * (√(π / (π * (y + u.im))) / 2) := by
      intro y hy
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        n60e_norm_gauss]
      rw [integral_const_mul, integral_gaussian_Ioi]
    have hbound : IntegrableOn (fun y ↦ |n60e_G y| * (√(π / (π * u.im)) / 2)) (Ioi 0) :=
      n60e_G_integrableOn.abs.mul_const _
    refine hbound.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi).congr
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ (hval y hy).symm))
      refine (continuous_abs.comp_continuousOn n60e_G_continuousOn).mul ?_
      refine ContinuousOn.div_const (Real.continuous_sqrt.comp_continuousOn ?_) _
      refine continuousOn_const.div (by fun_prop) fun y hy ↦ ?_
      have : 0 < y := hy
      have := Real.pi_pos
      positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy ↦ ?_)
      have hy0 : 0 < y := hy
      rw [hval y hy, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      nlinarith [Real.pi_pos]

/-- The Laplace transform form of the period integral:
`∫₀^∞ g₂(iy)·(iy + u)^{−1/2} dy = 2e^{−πi/4}·∫₀^∞ e^{πiut²}·D(t) dt`. -/
lemma n60e_period_eq (hu : 0 < u.im) :
    ∫ y in Ioi (0 : ℝ), n60e_g2 (I * y) * (I * y + u) ^ (-(1 / 2) : ℂ) =
      2 * cexp (-(π * I / 4)) *
        ∫ t in Ioi (0 : ℝ), cexp (π * I * u * (t : ℂ) ^ 2) * (n60e_D t : ℂ) := by
  have h1 : ∫ y in Ioi (0 : ℝ), n60e_g2 (I * y) * (I * y + u) ^ (-(1 / 2) : ℂ) =
      ∫ y in Ioi (0 : ℝ), 2 * cexp (-(π * I / 4)) * ∫ t in Ioi (0 : ℝ),
        (n60e_G y : ℂ) * cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [n60e_g2_I_mul, n60e_cpow_eq_gauss hu hy, integral_const_mul]
    ring
  rw [h1, integral_const_mul,
    integral_integral_swap (n60e_integrable_prod hu)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have e : ∀ y : ℝ, (n60e_G y : ℂ) * cexp (-(π * (y - I * u)) * (t : ℂ) ^ 2) =
      ((n60e_G y * Real.exp (-(π * t ^ 2 * y)) : ℝ) : ℂ) * cexp (π * I * u * (t : ℂ) ^ 2) := by
    intro y
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp only [e]
  rw [integral_mul_const, integral_complex_ofReal, n60e_D]
  ring

/-- `∫₀^∞ e^{πiut²}·2√2·h(√2t) dt = √2·N₂(u)` (`t = w/√2`). -/
lemma n60e_integral_Phi (u : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (π * I * u * (t : ℂ) ^ 2) * (n60e_Phi t : ℂ) =
      (√2 : ℝ) * n55b_N2 u := by
  set g : ℝ → ℂ := fun w ↦
    cexp (π * I * u * (w : ℂ) ^ 2 / 2) * Complex.cosh (π * w / 2) / Complex.cosh (π * w)
    with hg
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  have e : ∀ t : ℝ, cexp (π * I * u * (t : ℂ) ^ 2) * (n60e_Phi t : ℂ) =
      (2 * (√2 : ℝ) : ℂ) * g (√2 * t) := by
    intro t
    simp only [hg, n60e_Phi]
    push_cast
    rw [mul_pow, h2]
    ring_nf
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi g 0 hs, mul_zero, n55b_N2, Complex.real_smul]
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  linear_combination (-(∫ w in Ioi (0 : ℝ), g w)) * h2

/-- **Lemma P11 (i)** of v58: `k₂·∫₀^{i∞} g₂(w)(w + u)^{−1/2} dw =
√2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` for `Im u > 0`. -/
theorem n60e_lemmaP11_i (hu : 0 < u.im) : n60e_N2per u = n55b_N2 u := by
  rw [n60e_N2per, integral_mul_const, n60e_period_eq hu]
  simp only [n60e_D_eq]
  rw [n60e_integral_Phi, n60e_k2]
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
  have hsq : cexp (-(π * I / 4)) * cexp (-(π * I / 4)) = -I := by
    rw [← Complex.exp_add, show -(π * I / 4) + -(π * I / 4) = -(π / 2 * I) by ring,
      Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  field_simp
  linear_combination (I * n55b_N2 u) * hsq - n55b_N2 u * I_sq

/-- **Lemma P11** of v58: with the period integral `N₂(u) = k₂·∫₀^{i∞} g₂(w)(w + u)^{−1/2} dw`
(`Im u > 0`): (i) `N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw`; (ii) `N₂(u) =
c(u)·N₂(−1/u)`; (iii) `√(α/(2π))·K(α) = ½·N₂(u)` for McIntosh's
`K(α) = ∫₀^∞ e^{−αx²/2}·cosh(αx/2)/cosh(αx) dx`, `Re α > 0`, `u = iα/π`.

Scope: setting as in v57, v58: `g₂ = n60e_g2`, `k₂ = e^{−πi/4}/(2√2)`, `N₂ = n60e_N2per` (path
`w = iy`, principal root), `c(u) = (−iu)^{−1/2}` and `√ = (·)^{1/2}` principal, `K = n60e_K`.
Hypotheses that differ from the text: in (iii) the relation `u = iα/π` (`q = e^{−α} = e^{πiu}`,
v58 §2) is made explicit. Nothing is left out; (i) is proved by a Gaussian integral, Fubini and
the Laplace transform of `g₂` instead of Lemma P2 of v51, (ii) from Theorem 51 of v66.
[formalises: v58 Lemma P11] -/
theorem n60_lemmaP11 :
    (∀ u : ℂ, 0 < u.im → n60e_N2per u = (√2 : ℝ) * ∫ w in Ioi (0 : ℝ),
      cexp (π * I * u * (w : ℂ) ^ 2 / 2) * Complex.cosh (π * w / 2) / Complex.cosh (π * w)) ∧
    (∀ u : ℂ, 0 < u.im → n60e_N2per u = (-I * u) ^ (-(1 / 2) : ℂ) * n60e_N2per (-1 / u)) ∧
    (∀ α : ℂ, 0 < α.re →
      (α / (2 * π)) ^ (1 / 2 : ℂ) * n60e_K α = 1 / 2 * n60e_N2per (I * α / π)) := by
  refine ⟨fun u hu ↦ n60e_lemmaP11_i hu, fun u hu ↦ ?_, fun α hα ↦ ?_⟩
  · rw [n60e_lemmaP11_i hu, n60e_lemmaP11_i (n55b_neg_inv_im hu)]
    exact n55b_lemmaP11_ii hu
  · have hu : 0 < (I * α / π).im := by
      rw [show I * α / π = ((1 / π : ℝ) : ℂ) * (I * α) by push_cast; ring, im_ofReal_mul]
      simpa using mul_pos (one_div_pos.2 Real.pi_pos) hα
    rw [n60e_lemmaP11_i hu]
    exact n60e_lemmaP11_iii hα

end MockTheta.N60
