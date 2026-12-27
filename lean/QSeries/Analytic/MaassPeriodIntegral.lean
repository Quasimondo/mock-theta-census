module

public import QSeries.Analytic.MaassPeriodExpansion
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-!
# The period function of a vector of Maass forms as an integral along the imaginary axis

For K-Bessel data at `s = 1/2` with the functional equation `MaassFE D (1/2) W` and its period
function `Φ` (`maass_period_function`), for `Re w > 0`:
`Φ_k(w) = ∫₀^∞ ((i/π)·w t (t² + w²)^{−3/2} φ₀_k(t) + 2(t² + w²)^{−1/2} φ₁_k(t)) dt`
(`maass_period_eq_integral`), with `φ₀`, `φ₁` of `QSeries.Analytic.MaassLFunction` (the
Lewis–Zagier integral over the imaginary axis of the Green's form `[u, r_w]`).

* `integral_Ioi_cpow_one_add_sq`: `∫₀^∞ u^{2a−1}(1 + u²)^{−(a+b)} du = B(a, b)/2`;
* `mellin_kerB`, `mellin_kerA`: the Mellin transforms of `(1 + u²)^{−1/2}` and `u(1 + u²)^{−3/2}`
  are `c₁/2` and `−iπ c₀` (the Lewis–Zagier gamma factors at `s = 1/2`);
* `lineInt_mellin_mul`: `(1/2π)∫ 𝓜k·𝓜φ·w^{−ρ} dτ = ∫₀^∞ k(w/t)φ(t) dt/t` (Mellin convolution);
* `mellinConvergent_maassPhi0`, `mellinConvergent_maassPhi1`: `φ₀`, `φ₁` decay at `0` and `∞`.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory
open scoped Real

/-! ### A Beta integral over `(0, ∞)` -/

lemma cpow_ofReal_pos_eq_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = cexp (z * Real.log x) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ← ofReal_log hx.le, mul_comm]

lemma sq_div_one_add_sq_strictMonoOn :
    StrictMonoOn (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) (Ioi 0) := by
  intro u hu v hv huv
  simp only [mem_Ioi] at hu hv
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hu hv]

lemma image_sq_div_one_add_sq : (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    simp only [mem_Ioi] at hu
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  · rintro ⟨h0, h1⟩
    refine ⟨√(x / (1 - x)), Real.sqrt_pos.2 (div_pos h0 (by linarith)), ?_⟩
    simp only
    rw [Real.sq_sqrt (div_pos h0 (by linarith)).le]
    have : 1 - x ≠ 0 := by linarith
    field_simp
    ring

lemma hasDerivAt_sq_div_one_add_sq (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) (2 * u / (1 + u ^ 2) ^ 2) u := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * u) u := h1.const_add 1
  have := h1.div h2 (by positivity)
  convert this using 1
  field_simp
  ring

lemma beta_integrand_comp {a b : ℂ} {u : ℝ} (hu : 0 < u) :
    |2 * u / (1 + u ^ 2) ^ 2| • ((((u ^ 2 / (1 + u ^ 2) : ℝ)) : ℂ) ^ (a - 1) *
      (1 - (((u ^ 2 / (1 + u ^ 2) : ℝ)) : ℂ)) ^ (b - 1)) =
      2 * ((u : ℂ) ^ (2 * a - 1) * (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(a + b))) := by
  have hp : 0 < 1 + u ^ 2 := by positivity
  have e1 : (1 : ℂ) - (((u ^ 2 / (1 + u ^ 2) : ℝ)) : ℂ) = (((1 / (1 + u ^ 2) : ℝ)) : ℂ) := by
    have hp' : (1 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp.ne'
    push_cast; field_simp; ring
  rw [e1, abs_of_pos (by positivity), cpow_ofReal_pos_eq_exp (by positivity),
    cpow_ofReal_pos_eq_exp (by positivity), cpow_ofReal_pos_eq_exp hu,
    cpow_ofReal_pos_eq_exp hp, Real.log_div (by positivity) hp.ne', Real.log_div one_ne_zero hp.ne',
    Real.log_one, Real.log_pow, Complex.real_smul]
  have eu : ((2 * u / (1 + u ^ 2) ^ 2 : ℝ) : ℂ) =
      2 * cexp ((Real.log u - 2 * Real.log (1 + u ^ 2) : ℝ) : ℂ) := by
    rw [← ofReal_exp, Real.exp_sub, Real.exp_log hu,
      show 2 * Real.log (1 + u ^ 2) = ((2 : ℕ) : ℝ) * Real.log (1 + u ^ 2) by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity)]
    push_cast; ring
  rw [eu, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **`∫₀^∞ u^{2a−1}(1 + u²)^{−(a+b)} du = B(a, b)/2`** for `Re a, Re b > 0`, with integrability. -/
theorem integral_Ioi_cpow_one_add_sq {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (2 * a - 1) * (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(a + b)))
        (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (2 * a - 1) * (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(a + b)) =
        betaIntegral a b / 2 := by
  set f : ℝ → ℝ := fun u ↦ u ^ 2 / (1 + u ^ 2)
  set g : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (a - 1) * (1 - (x : ℂ)) ^ (b - 1)
  have hf' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (2 * x / (1 + x ^ 2) ^ 2) (Ioi 0) x :=
    fun x _ ↦ (hasDerivAt_sq_div_one_add_sq x).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := sq_div_one_add_sq_strictMonoOn.injOn
  have himg : f '' Ioi 0 = Ioo 0 1 := image_sq_div_one_add_sq
  have hB : betaIntegral a b = ∫ x in Ioo (0 : ℝ) 1, g x := by
    rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hgi : IntegrableOn g (Ioo 0 1) :=
    ((betaIntegral_convergent ha hb).1).mono_set Ioo_subset_Ioc_self
  have hcomp : EqOn (fun x ↦ |2 * x / (1 + x ^ 2) ^ 2| • g (f x))
      (fun u : ℝ ↦ 2 * ((u : ℂ) ^ (2 * a - 1) * (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(a + b)))) (Ioi 0) :=
    fun u hu ↦ beta_integrand_comp hu
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf' hinj g).1
    (by rw [himg]; exact hgi)
  have hi2 : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℂ) * (2 * ((u : ℂ) ^ (2 * a - 1) *
      (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(a + b))))) (Ioi 0) :=
    (hi.congr_fun hcomp measurableSet_Ioi).const_mul (1 / 2 : ℂ)
  refine ⟨hi2.congr_fun (fun u _ ↦ by simp only; ring) measurableSet_Ioi, ?_⟩
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj g
  rw [himg, ← hB, setIntegral_congr_fun measurableSet_Ioi hcomp, integral_const_mul] at he
  rw [he]; ring

/-! ### The two kernels -/

/-- `k_B(u) = (1 + u²)^{−1/2}`. -/
def kerB (u : ℝ) : ℂ := (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 : ℂ))

/-- `k_A(u) = u(1 + u²)^{−3/2}`. -/
def kerA (u : ℝ) : ℂ := (u : ℂ) * (((1 + u ^ 2 : ℝ)) : ℂ) ^ (-(3 / 2 : ℂ))

lemma Gamma_one_half_cx : Gamma (1 / 2) = ((√π : ℝ) : ℂ) := by
  rw [Complex.Gamma_one_half_eq, pi_cpow_half]

/-- **`𝓜k_B(ρ) = c₁(ρ)/2 = Γ(ρ/2)Γ((1−ρ)/2)/(2√π)`** for `0 < Re ρ < 1`. -/
theorem mellin_kerB {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    MellinConvergent kerB ρ ∧ mellin kerB ρ = maassC1 (1 / 2) ρ / 2 := by
  have ha : 0 < (ρ / 2).re := by simp; linarith
  have hb : 0 < ((1 - ρ) / 2).re := by simp; linarith
  obtain ⟨hi, he⟩ := integral_Ioi_cpow_one_add_sq ha hb
  have e1 : 2 * (ρ / 2) - 1 = ρ - 1 := by ring
  have e2 : -(ρ / 2 + (1 - ρ) / 2) = -(1 / 2 : ℂ) := by ring
  rw [e1, e2] at hi he
  refine ⟨hi.congr_fun (fun t _ ↦ by simp [kerB]) measurableSet_Ioi, ?_⟩
  rw [mellin, show (fun t : ℝ ↦ (t : ℂ) ^ (ρ - 1) • kerB t) = fun t : ℝ ↦
    (t : ℂ) ^ (ρ - 1) * (((1 + t ^ 2 : ℝ)) : ℂ) ^ (-(1 / 2 : ℂ)) by
      funext t; simp [kerB], he, maassC1_half, pi_cpow_c1]
  have hB := Gamma_mul_Gamma_eq_betaIntegral ha hb
  rw [show ρ / 2 + (1 - ρ) / 2 = 1 / 2 by ring, Gamma_one_half_cx] at hB
  rw [mul_assoc (1 / ((√π : ℝ) : ℂ)), hB]
  have := sqrt_pi_ne_zero
  field_simp

/-- **`𝓜k_A(ρ) = −iπc₀(ρ) = Γ((ρ+1)/2)Γ(1−ρ/2)/√π`** for `0 < Re ρ < 1`. -/
theorem mellin_kerA {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    MellinConvergent kerA ρ ∧ mellin kerA ρ = -I * π * maassC0 (1 / 2) ρ := by
  have ha : 0 < ((ρ + 1) / 2).re := by simp; linarith
  have hb : 0 < (1 - ρ / 2).re := by simp; linarith
  obtain ⟨hi, he⟩ := integral_Ioi_cpow_one_add_sq ha hb
  have e1 : 2 * ((ρ + 1) / 2) - 1 = ρ := by ring
  have e2 : -((ρ + 1) / 2 + (1 - ρ / 2)) = -(3 / 2 : ℂ) := by ring
  rw [e1, e2] at hi he
  have hfun : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ρ * (((1 + t ^ 2 : ℝ)) : ℂ) ^ (-(3 / 2 : ℂ)) =
      (t : ℂ) ^ (ρ - 1) • kerA t := fun t ht ↦ by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    rw [kerA, smul_eq_mul, ← mul_assoc, cpow_sub _ _ ht0, cpow_one, div_mul_cancel₀ _ ht0]
  refine ⟨hi.congr_fun hfun measurableSet_Ioi, ?_⟩
  rw [mellin, ← setIntegral_congr_fun measurableSet_Ioi hfun, he, maassC0_half,
    show I * (π : ℂ) ^ (-(1 / 2 : ℂ)) / π = I * ((π : ℂ) ^ (-(1 / 2 : ℂ)) / π) by ring, pi_cpow_c0]
  have hB := Gamma_mul_Gamma_eq_betaIntegral ha hb
  have h32 : Gamma (3 / 2) = ((√π : ℝ) : ℂ) / 2 := by
    rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num),
      Gamma_one_half_cx]; ring
  rw [show (ρ + 1) / 2 + (1 - ρ / 2) = 3 / 2 by ring, h32] at hB
  have := sqrt_pi_ne_zero
  have hs := sqrt_pi_mul_self
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [mul_assoc (I * (1 / ((π * √π : ℝ) : ℂ))), hB]
  push_cast
  field_simp
  rw [I_sq]
  ring

/-! ### Mellin convolution -/

lemma cpow_sub_one_mul_cpow_neg {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (ρ : ℂ) :
    (t : ℂ) ^ (ρ - 1) * (w : ℂ) ^ (-ρ) = (((w / t : ℝ)) : ℂ) ^ (-ρ) / t := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [div_eq_mul_inv w, ofReal_mul, mul_cpow_ofReal_nonneg hw.le (inv_nonneg.2 ht.le), ofReal_inv,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg ht.le]; exact Real.pi_ne_zero.symm),
    cpow_neg (t : ℂ) ρ,
    inv_inv, cpow_sub _ _ ht0, cpow_one]
  ring

lemma norm_cpow_line_pos {t : ℝ} (ht : 0 < t) (c τ : ℝ) :
    ‖(t : ℂ) ^ ((c : ℂ) + τ * I)‖ = t ^ c := by
  rw [norm_cpow_eq_rpow_re_of_pos ht]; simp

/-- **Mellin convolution**: for `w > 0`,
`(1/2π)∫ 𝓜k(c + iτ)𝓜φ(c + iτ) w^{−(c+iτ)} dτ = ∫₀^∞ k(w/t)φ(t) dt/t`, if `𝓜k` converges and is
integrable on the line, `k` is continuous on `(0, ∞)` and `𝓜φ` converges absolutely at `c`. -/
theorem lineInt_mellin_mul {k φ : ℝ → ℂ} {c : ℝ} (hk : MellinConvergent k c)
    (hkc : ∀ x : ℝ, 0 < x → ContinuousAt k x)
    (hK : Integrable fun τ : ℝ ↦ mellin k (c + τ * I))
    (hφ : MellinConvergent φ c) (hφc : ContinuousOn φ (Ioi 0)) {w : ℝ} (hw : 0 < w) :
    1 / (2 * π) * ∫ τ : ℝ, mellin k (c + τ * I) * mellin φ (c + τ * I) *
        (w : ℂ) ^ (-((c : ℂ) + τ * I)) =
      ∫ t in Ioi (0 : ℝ), k (w / t) * φ t / t := by
  set ν := volume.restrict (Ioi (0 : ℝ))
  set F : ℝ → ℝ → ℂ := fun τ t ↦ mellin k (c + τ * I) *
    ((t : ℂ) ^ ((c : ℂ) + τ * I - 1) * φ t) * (w : ℂ) ^ (-((c : ℂ) + τ * I))
  -- integrability on the product
  have hpos : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod ν), 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)).2
      (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioi)
  have hG : Integrable (fun p : ℝ × ℝ ↦ ‖mellin k (c + p.1 * I)‖ *
      ‖(p.2 : ℂ) ^ ((c : ℂ) - 1) • φ p.2‖ * w ^ (-c)) (volume.prod ν) :=
    (hK.norm.mul_prod hφ.norm).mul_const _
  have hmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod ν) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ mellin k (c + p.1 * I)) (volume.prod ν) :=
      hK.aestronglyMeasurable.comp_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ φ p.2) (volume.prod ν) :=
      (hφc.aestronglyMeasurable measurableSet_Ioi).comp_snd
    have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ ((c : ℂ) + p.1 * I - 1))
        (volume.prod ν) := by
      refine (Measurable.aestronglyMeasurable ?_)
      fun_prop
    have h4 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (w : ℂ) ^ (-((c : ℂ) + p.1 * I)))
        (volume.prod ν) := by
      refine (Measurable.aestronglyMeasurable ?_)
      fun_prop
    exact (h1.mul (h3.mul h2)).mul h4
  have hint : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine hG.mono' hmeas (hpos.mono fun p hp ↦ ?_)
    simp only [Function.uncurry, F, norm_mul, norm_smul]
    rw [norm_cpow_eq_rpow_re_of_pos hp, norm_cpow_eq_rpow_re_of_pos hp,
      norm_cpow_eq_rpow_re_of_pos hw]
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, one_re, neg_re, le_refl, sub_self, add_zero]
  -- the left side as an iterated integral
  have hL : ∫ τ : ℝ, mellin k (c + τ * I) * mellin φ (c + τ * I) *
      (w : ℂ) ^ (-((c : ℂ) + τ * I)) = ∫ τ : ℝ, ∫ t, F τ t ∂ν := by
    refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
    simp only [F, mellin, smul_eq_mul]
    rw [← integral_const_mul, ← integral_mul_const]
  rw [hL, integral_integral_swap hint]
  -- the inner integral by Mellin inversion
  rw [mul_comm, ← smul_eq_mul, ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have hx : 0 < w / t := div_pos hw ht0
  have hinv := mellinInv_mellin_eq c k hx hk hK (hkc _ hx)
  rw [mellinInv] at hinv
  have e : ∀ τ : ℝ, F τ t = (φ t / t) *
      ((((w / t : ℝ)) : ℂ) ^ (-((c : ℂ) + τ * I)) • mellin k (c + τ * I)) := fun τ ↦ by
    simp only [F, smul_eq_mul]
    rw [show mellin k (c + τ * I) * ((t : ℂ) ^ ((c : ℂ) + τ * I - 1) * φ t) *
      (w : ℂ) ^ (-((c : ℂ) + τ * I)) = mellin k (c + τ * I) * φ t *
        ((t : ℂ) ^ ((c : ℂ) + τ * I - 1) * (w : ℂ) ^ (-((c : ℂ) + τ * I))) by ring,
      cpow_sub_one_mul_cpow_neg ht0 hw]
    ring
  simp only [e]
  rw [integral_const_mul, smul_eq_mul]
  have h2 : ∫ τ : ℝ, (((w / t : ℝ)) : ℂ) ^ (-((c : ℂ) + τ * I)) • mellin k (c + τ * I) =
      2 * π * k (w / t) := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [← hinv, Complex.real_smul, ← mul_assoc,
      show (2 * (π : ℂ)) * ((1 / (2 * π) : ℝ) : ℂ) = 1 by push_cast; field_simp, one_mul]
  rw [h2]
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### Mellin convergence of `φ₀`, `φ₁` -/

/-- Under a functional equation `f(1/y) = εyWf(y)` the Mellin transforms converge absolutely
everywhere (the convergence part of `mellin_props`). -/
theorem mellinConvergent_of_funcEq {ι : Type*} [Fintype ι] (f : ι → ℂ → ℂ) (W : Matrix ι ι ℂ)
    {ε : ℂ} (hε : ‖ε‖ = 1)
    (hd : ∀ k, DifferentiableOn ℂ (f k) {t | 0 < t.re})
    (hdec : ∀ k, ∃ A c : ℝ, 0 < c ∧ ∀ t : ℂ, Real.cos (1 / 4) * ‖t‖ ≤ t.re → 1 ≤ ‖t‖ →
      ‖f k t‖ ≤ A * (1 + ‖t‖) * Real.exp (-(c * ‖t‖)))
    (hfe : ∀ k (y : ℝ), 0 < y → f k ((y : ℂ)⁻¹) = ε * y * ∑ j, W k j * f j y) (k : ι) (ρ : ℂ) :
    MellinConvergent (fun t : ℝ ↦ f k t) ρ := by
  have hU : IsOpen {t : ℂ | 0 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {t : ℂ | 0 < t.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hfe' : ∀ k t, 0 < t.re → f k t⁻¹ = ε * t * ∑ j, W k j * f j t := by
    intro k
    have hinv : DifferentiableOn ℂ (fun t ↦ f k t⁻¹) {t | 0 < t.re} := by
      refine (hd k).comp (differentiableOn_inv.mono fun t (ht : 0 < t.re) ↦ ?_) fun t ht ↦ ?_
      · exact fun h ↦ by simp [h] at ht
      · simp only [mem_setOf_eq, inv_re] at ht ⊢
        exact div_pos ht (normSq_pos.2 fun h ↦ by simp [h] at ht)
    have hrhs : DifferentiableOn ℂ (fun t ↦ ε * t * ∑ j, W k j * f j t) {t | 0 < t.re} :=
      ((differentiableOn_const ε).mul differentiableOn_id).mul
        (DifferentiableOn.fun_sum fun j _ ↦ (differentiableOn_const _).mul (hd j))
    have := eqOn_of_seq hU hUc hinv hrhs (z₀ := 1) (v := 1) (by simp) one_ne_zero
      (fun n ↦ by
        have hy : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
        have := hfe k (1 + 1 / (n + 1)) hy
        push_cast at this
        simpa using this)
    exact fun t ht ↦ this ht
  obtain ⟨A, c, hc, hb⟩ := exists_common_decay
    (P := fun t ↦ Real.cos (1 / 4) * ‖t‖ ≤ t.re ∧ 1 ≤ ‖t‖) (fun k ↦ by
      obtain ⟨A, c, hc, h⟩ := hdec k; exact ⟨A, c, hc, fun t ht ↦ h t ht.1 ht.2⟩)
  have h2 := fun X ↦ two_sided_of_funcEq f W hε hfe' hc (fun k t h1 h2 ↦ hb k t ⟨h1, h2⟩) X
  refine mellinConvergent_of_two_sided (hd k).continuousOn (fun X ↦ ?_) ρ
  obtain ⟨C, hC⟩ := h2 X
  exact ⟨C, fun u x hx ↦ by simpa using hC k u 0 x (by simp) hx⟩

section Phi

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {s : ℂ} {W : Matrix ι ι ℂ}

theorem mellinConvergent_maassPhi0 (h : MaassFE D s W) (k : ι) (ρ : ℂ) :
    MellinConvergent (fun t : ℝ ↦ maassPhi0 D (s - 1 / 2) k t) ρ :=
  mellinConvergent_of_funcEq (maassPhi0 D (s - 1 / 2)) W (by simp)
    (differentiableOn_maassPhi0 D _) (decay_maassPhi0 D _) h.1 k ρ

theorem mellinConvergent_maassPhi1 (h : MaassFE D s W) (k : ι) (ρ : ℂ) :
    MellinConvergent (fun t : ℝ ↦ maassPhi1 D (s - 1 / 2) k t) ρ :=
  mellinConvergent_of_funcEq (maassPhi1 D (s - 1 / 2)) W (by simp)
    (differentiableOn_maassPhi1 D _) (decay_maassPhi1 D _) h.2 k ρ

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma continuousOn_maassPhi0 (ν : ℂ) (k : ι) :
    ContinuousOn (fun t : ℝ ↦ maassPhi0 D ν k t) (Ioi 0) :=
  ((differentiableOn_maassPhi0 D ν k).continuousOn).comp continuous_ofReal.continuousOn
    fun t (ht : 0 < t) ↦ by simpa using ht

omit [Fintype ι] [Countable J] [DecidableEq ι] in
lemma continuousOn_maassPhi1 (ν : ℂ) (k : ι) :
    ContinuousOn (fun t : ℝ ↦ maassPhi1 D ν k t) (Ioi 0) :=
  ((differentiableOn_maassPhi1 D ν k).continuousOn).comp continuous_ofReal.continuousOn
    fun t (ht : 0 < t) ↦ by simpa using ht

end Phi

/-! ### The period function on the positive reals -/

/-- A continuous function with `‖g τ‖ ≤ Ke^{−θ|τ|}` for `|τ| ≥ 1` has a global such bound. -/
lemma global_bound_of_far {g : ℝ → ℂ} (hg : Continuous g) {K θ : ℝ} (hθ : 0 < θ)
    (hK : ∀ τ : ℝ, 1 ≤ |τ| → ‖g τ‖ ≤ K * Real.exp (-(θ * |τ|))) :
    ∃ K' : ℝ, ∀ τ : ℝ, ‖g τ‖ ≤ K' * Real.exp (-(θ * |τ|)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max |K| (|B| * Real.exp θ), fun τ ↦ ?_⟩
  rcases le_or_gt 1 |τ| with hτ | hτ
  · exact (hK τ hτ).trans (by gcongr; exact (le_abs_self _).trans (le_max_left _ _))
  · have hb : ‖g τ‖ ≤ |B| := (hB τ ⟨by linarith [neg_abs_le τ], by linarith [le_abs_self τ]⟩).trans
      (le_abs_self _)
    have he : 1 ≤ Real.exp θ * Real.exp (-(θ * |τ|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [abs_nonneg τ])
    calc ‖g τ‖ ≤ |B| := hb
      _ ≤ |B| * (Real.exp θ * Real.exp (-(θ * |τ|))) := le_mul_of_one_le_right (abs_nonneg _) he
      _ = |B| * Real.exp θ * Real.exp (-(θ * |τ|)) := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

lemma integrable_maassC_line {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    Integrable (fun τ : ℝ ↦ maassC0 (1 / 2) (c + τ * I)) ∧
      Integrable (fun τ : ℝ ↦ maassC1 (1 / 2) (c + τ * I)) := by
  obtain ⟨K, hK⟩ := norm_maassC_half_le c c (θ := 1) zero_le_one (by linarith [Real.pi_gt_three])
  have hre : ∀ τ : ℝ, ((c : ℂ) + τ * I).re = c := fun τ ↦ by simp
  have him : ∀ τ : ℝ, ((c : ℂ) + τ * I).im = τ := fun τ ↦ by simp
  have h2 : ∀ τ : ℝ, ((c : ℂ) + τ * I).re < 2 * (1 / 2 : ℂ).re := fun τ ↦ by
    rw [hre]; norm_num; exact h1
  have hc0 : Continuous fun τ : ℝ ↦ maassC0 (1 / 2) (c + τ * I) :=
    continuous_line fun τ ↦ differentiableAt_maassC0 _ (by rw [hre]; exact h0) (h2 τ)
  have hc1 : Continuous fun τ : ℝ ↦ maassC1 (1 / 2) (c + τ * I) :=
    continuous_line fun τ ↦ differentiableAt_maassC1 _ (by rw [hre]; exact h0) (h2 τ)
  obtain ⟨K0, hK0⟩ := global_bound_of_far hc0 one_pos (K := K) fun τ hτ ↦ by
    simpa [him] using (hK ((c : ℂ) + τ * I) (by rw [hre]) (by rw [hre]) (by rw [him]; exact hτ)).1
  obtain ⟨K1, hK1⟩ := global_bound_of_far hc1 one_pos (K := K) fun τ hτ ↦ by
    simpa [him] using (hK ((c : ℂ) + τ * I) (by rw [hre]) (by rw [hre]) (by rw [him]; exact hτ)).2
  exact ⟨((integrable_exp_neg_mul_abs one_pos).const_mul K0).mono' hc0.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ by simpa using hK0 τ),
    ((integrable_exp_neg_mul_abs one_pos).const_mul K1).mono' hc1.aestronglyMeasurable
      (Eventually.of_forall fun τ ↦ by simpa using hK1 τ)⟩

lemma continuous_kerA : Continuous kerA := by
  unfold kerA
  refine continuous_ofReal.mul (Continuous.cpow (by fun_prop) continuous_const fun u ↦ ?_)
  exact ofReal_mem_slitPlane.2 (by positivity)

lemma continuous_kerB : Continuous kerB := by
  unfold kerB
  refine Continuous.cpow (by fun_prop) continuous_const fun u ↦ ?_
  exact ofReal_mem_slitPlane.2 (by positivity)

section Real

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

/-- A product `M(c + iτ)·L(c + iτ)·w^{−(c+iτ)}` with `M` integrable, `L` bounded and continuous. -/
lemma integrable_line_prod {M L : ℂ → ℂ} {c : ℝ} (hM : Integrable fun τ : ℝ ↦ M (c + τ * I))
    (hLc : Continuous fun τ : ℝ ↦ L (c + τ * I)) {B : ℝ} (hB : ∀ τ : ℝ, ‖L (c + τ * I)‖ ≤ B)
    {w : ℝ} (hw : 0 < w) :
    Integrable fun τ : ℝ ↦ M (c + τ * I) * L (c + τ * I) * (w : ℂ) ^ (-((c : ℂ) + τ * I)) := by
  have hw0 : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  refine (hM.norm.mul_const (B * w ^ (-c))).mono'
    ((hM.aestronglyMeasurable.mul hLc.aestronglyMeasurable).mul
      (continuous_cpow_line hw0 c).aestronglyMeasurable) (Eventually.of_forall fun τ ↦ ?_)
  rw [norm_mul, norm_mul, norm_cpow_line hw0, arg_ofReal_of_nonneg hw.le, Complex.norm_real,
    Real.norm_of_nonneg hw.le, mul_zero, Real.exp_zero, mul_one, ← mul_assoc]
  gcongr
  exact hB τ

/-- **The period function on the positive reals as a Mellin convolution**:
`Φ_k(w) = (i/π)∫₀^∞ k_A(w/t)φ₀_k(t) dt/t + 2∫₀^∞ k_B(w/t)φ₁_k(t) dt/t` for `w > 0`. -/
theorem maass_period_eq_integral_real (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    {Φ : ι → ℂ → ℂ} (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z) (k : ι) {w : ℝ} (hw : 0 < w) :
    Φ k w = I / π * (∫ t in Ioi (0 : ℝ), kerA (w / t) * maassPhi0 D 0 k t / t) +
      2 * ∫ t in Ioi (0 : ℝ), kerB (w / t) * maassPhi1 D 0 k t / t := by
  set c : ℝ := 1 / 2
  have hc0 : 0 < c := by norm_num
  have hc1 : c < 1 := by norm_num
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hmem : (w : ℂ) ∈ sectorSet (-(π / 2)) (π / 2) :=
    ⟨ofReal_ne_zero.2 hw.ne', by rw [arg_ofReal_of_nonneg hw.le]; linarith [Real.pi_pos],
      by rw [arg_ofReal_of_nonneg hw.le]; linarith [Real.pi_pos]⟩
  rw [maass_period_eq_lineInt h hW hΦd hΦ hc0 hc1 (θ := π / 2) (by linarith [Real.pi_pos]) k hmem]
  unfold lineInt
  beta_reduce
  have hre : ∀ τ : ℝ, ((c : ℂ) + τ * I).re = c := fun τ ↦ by simp
  have hA : ∀ τ : ℝ, mellin kerA (c + τ * I) = -I * π * maassC0 (1 / 2) (c + τ * I) := fun τ ↦
    (mellin_kerA (by rw [hre]; exact hc0) (by rw [hre]; exact hc1)).2
  have hB : ∀ τ : ℝ, mellin kerB (c + τ * I) = maassC1 (1 / 2) (c + τ * I) / 2 := fun τ ↦
    (mellin_kerB (by rw [hre]; exact hc0) (by rw [hre]; exact hc1)).2
  obtain ⟨hC0, hC1⟩ := integrable_maassC_line hc0 hc1
  have hKA : Integrable fun τ : ℝ ↦ mellin kerA (c + τ * I) :=
    (hC0.const_mul (-I * π)).congr (Eventually.of_forall fun τ ↦ (hA τ).symm)
  have hKB : Integrable fun τ : ℝ ↦ mellin kerB (c + τ * I) :=
    (hC1.div_const 2).congr (Eventually.of_forall fun τ ↦ (hB τ).symm)
  -- bounds for `L₀`, `L₁` on the line
  obtain ⟨K0, hK0⟩ := (maassL0_props h).2.2 1
  obtain ⟨K1, hK1⟩ := (maassL1_props h).2.2 1
  have hb0 : ∀ τ : ℝ, ‖maassL0 D (1 / 2) k (c + τ * I)‖ ≤ |K0| := fun τ ↦
    (hK0 k _ (by rw [hre]; norm_num)).trans (by
      calc K0 * Real.exp (-(|((c : ℂ) + τ * I).im| / 4)) ≤ |K0| * 1 := by
            gcongr
            · exact le_abs_self _
            · exact Real.exp_le_one_iff.2 (by have := abs_nonneg (((c : ℂ) + τ * I).im); linarith)
        _ = |K0| := mul_one _)
  have hb1 : ∀ τ : ℝ, ‖maassL1 D (1 / 2) k (c + τ * I)‖ ≤ |K1| := fun τ ↦
    (hK1 k _ (by rw [hre]; norm_num)).trans (by
      calc K1 * Real.exp (-(|((c : ℂ) + τ * I).im| / 4)) ≤ |K1| * 1 := by
            gcongr
            · exact le_abs_self _
            · exact Real.exp_le_one_iff.2 (by have := abs_nonneg (((c : ℂ) + τ * I).im); linarith)
        _ = |K1| := mul_one _)
  have hL0c : Continuous fun τ : ℝ ↦ maassL0 D (1 / 2) k (c + τ * I) :=
    continuous_line fun τ ↦ ((maassL0_props h).1 k).differentiableAt
  have hL1c : Continuous fun τ : ℝ ↦ maassL1 D (1 / 2) k (c + τ * I) :=
    continuous_line fun τ ↦ ((maassL1_props h).1 k).differentiableAt
  have i0 := integrable_line_prod hKA hL0c hb0 hw
  have i1 := integrable_line_prod hKB hL1c hb1 hw
  -- the convolutions
  have conv0 := lineInt_mellin_mul (mellin_kerA (ρ := c) (by simp; norm_num)
    (by simp; norm_num)).1 (fun x _ ↦ continuous_kerA.continuousAt) hKA
    (mellinConvergent_maassPhi0 h k c) (continuousOn_maassPhi0 _ k) hw
  have conv1 := lineInt_mellin_mul (mellin_kerB (ρ := c) (by simp; norm_num)
    (by simp; norm_num)).1 (fun x _ ↦ continuous_kerB.continuousAt) hKB
    (mellinConvergent_maassPhi1 h k c) (continuousOn_maassPhi1 _ k) hw
  rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num] at conv0 conv1
  have hsplit : ∀ τ : ℝ, maassG D (1 / 2) k (c + τ * I) * (w : ℂ) ^ (-((c : ℂ) + τ * I)) =
      I / π * (mellin kerA (c + τ * I) * maassL0 D (1 / 2) k (c + τ * I) *
        (w : ℂ) ^ (-((c : ℂ) + τ * I))) + 2 * (mellin kerB (c + τ * I) *
        maassL1 D (1 / 2) k (c + τ * I) * (w : ℂ) ^ (-((c : ℂ) + τ * I))) := fun τ ↦ by
    rw [maassG_half, hA, hB]
    field_simp
    rw [I_sq]; ring
  rw [integral_congr_ae (Eventually.of_forall hsplit)]
  rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul]
  have e0 : ∫ τ : ℝ, mellin kerA (c + τ * I) * maassL0 D (1 / 2) k (c + τ * I) *
      (w : ℂ) ^ (-((c : ℂ) + τ * I)) = 2 * π *
        ∫ t in Ioi (0 : ℝ), kerA (w / t) * maassPhi0 D 0 k t / t := by
    rw [← conv0]; simp only [maassL0, show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num]
    rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hpi), one_mul]
  have e1 : ∫ τ : ℝ, mellin kerB (c + τ * I) * maassL1 D (1 / 2) k (c + τ * I) *
      (w : ℂ) ^ (-((c : ℂ) + τ * I)) = 2 * π *
        ∫ t in Ioi (0 : ℝ), kerB (w / t) * maassPhi1 D 0 k t / t := by
    rw [← conv1]; simp only [maassL1, show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num]
    rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hpi), one_mul]
  rw [e0, e1]
  have key : ∀ X Y : ℂ, 1 / (2 * π) * (I / π * (2 * π * X) + 2 * (2 * π * Y)) =
      I / π * X + 2 * Y := fun X Y ↦ by field_simp
  exact key _ _

end Real

/-! ### Extension to `Re w > 0` -/

lemma norm_sq_add_sq_ge {w : ℂ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hw : δ ≤ w.re) :
    δ ^ 2 ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
  have e : (t : ℂ) ^ 2 + w ^ 2 = (w + t * I) * (w - t * I) := by ring_nf; rw [I_sq]; ring
  rw [e, norm_mul, sq]
  have h1 : δ ≤ ‖w + t * I‖ := hw.trans (by
    have := Complex.abs_re_le_norm (w + t * I); simp at this; exact (le_abs_self _).trans this)
  have h2 : δ ≤ ‖w - t * I‖ := hw.trans (by
    have := Complex.abs_re_le_norm (w - t * I); simp at this; exact (le_abs_self _).trans this)
  exact mul_le_mul h1 h2 hδ (hδ.trans h1)

lemma sq_add_sq_mem_slitPlane {w : ℂ} (t : ℝ) (hw : 0 < w.re) :
    (t : ℂ) ^ 2 + w ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have hi : ((t : ℂ) ^ 2 + w ^ 2).im = 2 * w.re * w.im := by simp [sq]; ring
  have hr : ((t : ℂ) ^ 2 + w ^ 2).re = t ^ 2 + w.re ^ 2 - w.im ^ 2 := by simp [sq]; ring
  by_cases him : w.im = 0
  · left; rw [hr, him]; nlinarith [sq_nonneg t]
  · right; rw [hi]; exact mul_ne_zero (mul_ne_zero two_ne_zero hw.ne') him

lemma norm_cpow_real_neg {x : ℂ} (hx : x ≠ 0) (a : ℝ) : ‖x ^ (-(a : ℂ))‖ = ‖x‖ ^ (-a) := by
  rw [norm_cpow_of_ne_zero hx]; simp

/-- **Holomorphy of `∫₀^∞ w^m (t² + w²)^{−a} ψ(t) dt`** on `Re w > 0` for integrable `ψ`,
`a ≥ 0`. -/
theorem differentiableOn_integral_sq_add_sq (m : ℕ) {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℂ}
    (hψc : ContinuousOn ψ (Ioi 0)) (hψ : IntegrableOn ψ (Ioi 0)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ ∫ t in Ioi (0 : ℝ), w ^ m * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(a : ℂ)) *
      ψ t) {w | 0 < w.re} := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine differentiableOn_integral_of_locally_bounded_complex hU (fun w hw ↦ ?_) (fun t ↦ ?_)
    (fun z₀ hz₀ ↦ ?_)
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_const.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const
      fun t _ ↦ sq_add_sq_mem_slitPlane t hw)).mul hψc
  · intro w hw
    refine (((differentiableAt_id.pow m).mul ?_).mul
      (differentiableAt_const _)).differentiableWithinAt
    exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ (t : ℂ) ^ 2 + w ^ 2) w).cpow
      (differentiableAt_const _) (sq_add_sq_mem_slitPlane t hw)
  · have hz : 0 < z₀.re := hz₀
    set r := z₀.re / 2
    refine ⟨r, by positivity, fun t ↦ (‖z₀‖ + r) ^ m * (r ^ 2) ^ (-a) * ‖ψ t‖,
      hψ.norm.const_mul _, fun w hw t ↦ ?_⟩
    have hwz : ‖w - z₀‖ < r := by rw [← dist_eq_norm]; exact hw
    have hre : r ≤ w.re := by
      have := Complex.abs_re_le_norm (w - z₀)
      simp only [sub_re] at this
      have := neg_abs_le (w.re - z₀.re)
      simp only [r] at hwz ⊢; linarith
    have hnw : ‖w‖ ≤ ‖z₀‖ + r := by
      have := norm_le_norm_add_norm_sub' w z₀
      linarith
    have hge := norm_sq_add_sq_ge t (by positivity) hre
    have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 := fun h ↦ by
      rw [h, norm_zero] at hge; have : 0 < r ^ 2 := by positivity
      linarith
    rw [norm_mul, norm_mul, norm_pow, norm_cpow_real_neg hne]
    dsimp only
    refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnw m)
      (Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.2 ha)) (by positivity)
      (by positivity)) (norm_nonneg _)

lemma ofReal_inv_sq_cpow_half {t : ℝ} (ht : 0 < t) :
    ((((t ^ 2)⁻¹ : ℝ)) : ℂ) ^ (-(1 / 2 : ℂ)) = t := by
  rw [cpow_ofReal_pos_eq_exp (by positivity), Real.log_inv, Real.log_pow]
  rw [show (-(1 / 2 : ℂ)) * ((-((2 : ℕ) * Real.log t) : ℝ) : ℂ) = ((Real.log t : ℝ) : ℂ) by
    push_cast; ring, ← ofReal_exp, Real.exp_log ht]

lemma ofReal_inv_sq_cpow_three_half {t : ℝ} (ht : 0 < t) :
    ((((t ^ 2)⁻¹ : ℝ)) : ℂ) ^ (-(3 / 2 : ℂ)) = (t : ℂ) ^ 3 := by
  rw [cpow_ofReal_pos_eq_exp (by positivity), Real.log_inv, Real.log_pow]
  rw [show (-(3 / 2 : ℂ)) * ((-((2 : ℕ) * Real.log t) : ℝ) : ℂ) = (3 : ℕ) * ((Real.log t : ℝ) : ℂ)
    by push_cast; ring, Complex.exp_nat_mul, ← ofReal_exp, Real.exp_log ht]

lemma kerB_div {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    kerB (w / t) / t = ((t : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ (-(1 / 2 : ℂ)) := by
  have e : 1 + (w / t) ^ 2 = (t ^ 2 + w ^ 2) * (t ^ 2)⁻¹ := by field_simp
  rw [kerB, e, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_inv_sq_cpow_half ht]
  have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  push_cast; field_simp

lemma kerA_div {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    kerA (w / t) / t = (w : ℂ) ^ 1 * ((t : ℂ) ^ 2 + (w : ℂ) ^ 2) ^ (-(3 / 2 : ℂ)) * t := by
  have e : 1 + (w / t) ^ 2 = (t ^ 2 + w ^ 2) * (t ^ 2)⁻¹ := by field_simp
  rw [kerA, e, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ofReal_inv_sq_cpow_three_half ht]
  have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  push_cast; field_simp

/-- `t ↦ w^m (t² + w²)^{−a} ψ(t)` is integrable on `(0, ∞)` for `Re w > 0`, `a ≥ 0`. -/
theorem integrableOn_sq_add_sq (m : ℕ) {a : ℝ} (ha : 0 ≤ a) {ψ : ℝ → ℂ}
    (hψc : ContinuousOn ψ (Ioi 0)) (hψ : IntegrableOn ψ (Ioi 0)) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ w ^ m * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(a : ℂ)) * ψ t) (Ioi 0) := by
  have hmeas : ContinuousOn (fun t : ℝ ↦ w ^ m * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(a : ℂ)) * ψ t)
      (Ioi 0) :=
    (continuousOn_const.mul (ContinuousOn.cpow (by fun_prop) continuousOn_const
      fun t _ ↦ sq_add_sq_mem_slitPlane t hw)).mul hψc
  refine (hψ.norm.const_mul (‖w‖ ^ m * (w.re ^ 2) ^ (-a))).mono'
    (hmeas.aestronglyMeasurable measurableSet_Ioi) (Eventually.of_forall fun t ↦ ?_)
  have hge := norm_sq_add_sq_ge t hw.le le_rfl
  have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 := slitPlane_ne_zero (sq_add_sq_mem_slitPlane t hw)
  rw [norm_mul, norm_mul, norm_pow, norm_cpow_real_neg hne]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hge (neg_nonpos.2 ha)) (by positivity))
    (norm_nonneg _)

section Complex

variable {ι J : Type*} [Fintype ι] [Countable J] [DecidableEq ι] {D : ι → MaassCoeffs J}
  {W : Matrix ι ι ℂ}

lemma integrableOn_mul_maassPhi0 (h : MaassFE D (1 / 2) W) (k : ι) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) * maassPhi0 D 0 k t) (Ioi 0) := by
  have := mellinConvergent_maassPhi0 h k 2
  rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num] at this
  refine this.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul]; norm_num

lemma integrableOn_maassPhi1 (h : MaassFE D (1 / 2) W) (k : ι) :
    IntegrableOn (fun t : ℝ ↦ maassPhi1 D 0 k t) (Ioi 0) := by
  have := mellinConvergent_maassPhi1 h k 1
  rw [show (1 / 2 : ℂ) - 1 / 2 = 0 by norm_num] at this
  refine this.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, sub_self, cpow_zero, one_mul]

/-- **The period function as an integral along the imaginary axis** (Lewis–Zagier): for
`Re w > 0`, `Φ_k(w) = (i/π)∫₀^∞ w(t² + w²)^{−3/2} tφ₀_k(t) dt + 2∫₀^∞ (t² + w²)^{−1/2} φ₁_k(t) dt`;
both integrals are holomorphic on `Re w > 0`. -/
theorem maass_period_eq_integral (h : MaassFE D (1 / 2) W) (hW : W * W = 1)
    {Φ : ι → ℂ → ℂ} (hΦd : ∀ k, DifferentiableOn ℂ (Φ k) slitPlane)
    (hΦ : ∀ k z, 0 < z.im → Φ k z = maassPsiPlus D (1 / 2) W k z) (k : ι) {w : ℂ}
    (hw : 0 < w.re) :
    Φ k w = I / π * (∫ t in Ioi (0 : ℝ), w ^ 1 * ((t : ℂ) ^ 2 + w ^ 2) ^ (-((3 / 2 : ℝ) : ℂ)) *
        ((t : ℂ) * maassPhi0 D 0 k t)) +
      2 * ∫ t in Ioi (0 : ℝ), w ^ 0 * ((t : ℂ) ^ 2 + w ^ 2) ^ (-((1 / 2 : ℝ) : ℂ)) *
        maassPhi1 D 0 k t := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hsub : {w : ℂ | 0 < w.re} ⊆ slitPlane := fun w hw ↦ mem_slitPlane_iff.2 (Or.inl hw)
  have hc0 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) * maassPhi0 D 0 k t) (Ioi 0) :=
    continuous_ofReal.continuousOn.mul (continuousOn_maassPhi0 0 k)
  have hdA := differentiableOn_integral_sq_add_sq 1 (by norm_num : (0 : ℝ) ≤ 3 / 2) hc0
    (integrableOn_mul_maassPhi0 h k)
  have hdB := differentiableOn_integral_sq_add_sq 0 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (continuousOn_maassPhi1 0 k) (integrableOn_maassPhi1 h k)
  refine eqOn_of_seq hU hUc ((hΦd k).mono hsub) ((hdA.const_mul _).add (hdB.const_mul _))
    (z₀ := 1) (v := 1) (by simp) one_ne_zero (fun n ↦ ?_) hw
  have hx : (0 : ℝ) < 1 + 1 / (n + 1) := by positivity
  have e : (1 : ℂ) + 1 / ((n : ℂ) + 1) = ((1 + 1 / (n + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e, maass_period_eq_integral_real h hW hΦd hΦ k hx]
  congr 2
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mul_div_right_comm, kerA_div ht hx]; push_cast; ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [mul_div_right_comm, kerB_div ht hx]; push_cast; ring

end Complex

end QSeries.Analytic
