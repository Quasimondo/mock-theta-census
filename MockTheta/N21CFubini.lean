module

public import MockTheta.N21CFourier
import Mathlib.Tactic

/-!
# v12 Theorem C, steps (Lin), (Fub), (Chain): from Theorem 120 to the state integral

Notation of `MockTheta.N21Defs`, `MockTheta.N21CFourier`. `F(y) = Φ_b(y)e^{−πiy²/2 + 2πiu′y}` is
the integrand of Theorem 120 of v110 (`MockTheta.Z9.z9_F`), `𝓡(u′)` its closed form
(`MockTheta.Z7.z7_R120`).

* `n21_c_lin`: the Gaussian linearisation
  `e^{πiy²/2} = −(1 + i)·∫_ℝ e^{−2πiσ² − 2πiσy}·(ib) dρ`, `σ = σ₀ + ibρ`
  (`−(1 + i) = √2·e^{−3πi/4}`; Mathlib's `integral_cexp_quadratic`).
* `n21_c_fubini_ray`, `n21_c_R120_eq`: inserting it into `F` and exchanging the integrals on
  each ray of `Γ(½, ½)` (the double integrals converge absolutely by `n21_c_bound`), then
  Theorem 120 (`z9_theorem120_Gamma`) and the Fourier transform (`n21_c_fourier`) give
  `𝓡(u′) = −(1 + i)(ib)·∫_ℝ e^{−2πiσ²}·C_g·e^{−2πiwc_b}·Φ_b(w + c_b) dμ`, `σ = u′ + w`,
  `w = i(μb + n/b)`, for every `n < −½`.
* `n21_c_R120_Il`: with `n = −ν − ½`, `u′ = (c_b − iu)/2`, the point `z = w + c_b` is
  `i((μ + ½)b − ν/b)`, and the inversion relation `Φ_b(z) = K₀e^{πiz²}/Φ_b(−z)` turns the
  integrand into a constant times `g_u(−z)`:
  `𝓡(u′) = (1 + i)·C_g·K₀·e^{−2πi(u′−c_b)² + 2πic_b²}·I(u)`, `I(u)` over the line
  `{i(Mb + ν/b)}` (`n21_Il`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 MockTheta.Z7 MockTheta.V118C QSeries.Modular

variable {x : ℂ}

/-! ### The Gaussian linearisation -/

/-- `(π/(−2πix))^{1/2} = (1 + i)/(2b)`. -/
lemma n21_c_cpow (hx : 0 < x.im) :
    ((π : ℂ) / -(2 * π * I * x)) ^ (1 / 2 : ℂ) = (1 + I) / (2 * z9_b x) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hre : 0 < ((1 + I) / (2 * z9_b x)).re := by
    obtain ⟨hr, hi⟩ := z9_b_re_im_pos hx
    have hn : 0 < normSq (2 * z9_b x) := normSq_pos.2 (mul_ne_zero two_ne_zero hb)
    rw [div_re]
    simp only [add_re, one_re, I_re, add_zero, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      add_im, one_im, I_im, zero_add, mul_im, one_mul]
    positivity
  have e : (π : ℂ) / -(2 * π * I * x) = ((1 + I) / (2 * z9_b x)) ^ 2 := by
    generalize z9_b x = c at hb h2 ⊢; subst h2
    field_simp
    linear_combination (-(2 + I)) * I_sq
  rw [e, show (1 / 2 : ℂ) = 2⁻¹ by norm_num, Complex.sq_cpow_two_inv hre]

/-- **Gaussian linearisation**: `e^{πiy²/2} = −(1 + i)·∫_ℝ e^{−2πiσ² − 2πiσy}·(ib) dρ`,
`σ = σ₀ + ibρ` (`−(1 + i) = √2·e^{−3πi/4}`). -/
lemma n21_c_lin (hx : 0 < x.im) (y σ₀ : ℂ) :
    -(1 + I) * (I * z9_b x) * ∫ ρ : ℝ, cexp (-(2 * π * I * (σ₀ + I * z9_b x * ρ) ^ 2) -
      2 * π * I * (σ₀ + I * z9_b x * ρ) * y) = cexp (π * I * y ^ 2 / 2) := by
  have hb := z9_b_ne_zero hx
  have h2 := z9_b_sq hx
  have hx0 := z9_ne_zero hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hB : (2 * π * I * x).re < 0 := by
    have : (2 * π * I * x).re = -(2 * π * x.im) := by simp [mul_re]
    rw [this]; have := Real.pi_pos; nlinarith
  have e : ∀ ρ : ℝ, cexp (-(2 * π * I * (σ₀ + I * z9_b x * ρ) ^ 2) -
      2 * π * I * (σ₀ + I * z9_b x * ρ) * y) = cexp (2 * π * I * x * ρ ^ 2 +
      2 * π * z9_b x * (2 * σ₀ + y) * ρ + -(2 * π * I * σ₀ * (σ₀ + y))) := fun ρ ↦ by
    congr 1; generalize z9_b x = c at hb h2 ⊢; subst h2
    linear_combination (-(4 * π * σ₀ * c * ρ) - 2 * π * I * c ^ 2 * ρ ^ 2 -
      2 * π * c * ρ * y) * I_sq
  simp_rw [e]
  rw [integral_cexp_quadratic hB, n21_c_cpow hx]
  have e2 : -(2 * π * I * σ₀ * (σ₀ + y)) - (2 * π * z9_b x * (2 * σ₀ + y)) ^ 2 /
      (4 * (2 * π * I * x)) = π * I * y ^ 2 / 2 := by
    generalize z9_b x = c at hb h2 hx0 ⊢; subst h2; field_simp
    linear_combination (-(4 * (2 * σ₀ + y) ^ 2) : ℂ) * I_sq
  rw [e2]
  have e3 : -(1 + I) * (I * z9_b x) * ((1 + I) / (2 * z9_b x)) = 1 := by
    field_simp
    linear_combination (-(2 + I)) * I_sq
  rw [← mul_assoc, e3, one_mul]

/-- The linearisation applied to `E_w`: with `σ = u′ + w`, `w = i(μb + n/b)`,
`e^{−πiy²/2 + 2πiu′y} = −(1 + i)·(ib)·∫_ℝ e^{−2πiσ²}·E_w(y) dμ`. -/
lemma n21_c_lin_E (hx : 0 < x.im) (u' : ℂ) (n : ℝ) (y : ℂ) :
    -(1 + I) * (I * z9_b x) * ∫ μ : ℝ, cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
      n21_c_E (z9_pt x μ n) y = z9_gauss u' y := by
  have e : ∀ μ : ℝ, cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) * n21_c_E (z9_pt x μ n) y =
      cexp (-(π * I * y ^ 2) + 2 * π * I * u' * y) *
        cexp (-(2 * π * I * (u' + z9_pt x 0 n + I * z9_b x * μ) ^ 2) -
          2 * π * I * (u' + z9_pt x 0 n + I * z9_b x * μ) * y) := fun μ ↦ by
    rw [n21_c_E, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; simp only [z9_pt]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, mul_left_comm, n21_c_lin hx, z9_gauss, ← Complex.exp_add]
  congr 1; ring


/-! ### The exchange of integrals -/

lemma n21_c_continuousAt_Phi (hx : 0 < x.im) {y : ℂ}
    (hD : ∀ i : ℕ, z9_aD x y * z9_Qt x ^ i ≠ 1) : ContinuousAt (z9_Phi x) y := by
  have : z9_Phi x = fun y ↦ z9_N x y / z9_D x y := rfl
  rw [this]
  exact ((z9_differentiable_N hx) y).continuousAt.div ((z9_differentiable_D hx) y).continuousAt
    (qPochhammerInf_ne_zero _ (z9_norm_Qt_lt_one hx) hD)

/-- Fubini on a ray `γ` in the cone: if `e^{−2πiσ²}·Φ_b(γ(s))·E_w(γ(s))`, `σ = u′ + w`,
`w = i(μb + n/b)`, is bounded by `C·e^{−aμ²}·G(s)` with `G` integrable, then
`∫ F(γ(s))·e ds = −(1 + i)(ib)·∫_ℝ e^{−2πiσ²}·[∫ Φ_b(γ(s))E_w(γ(s))·e ds] dμ`
(`F` the integrand `z9_F x u′` of Theorem 120). -/
lemma n21_c_fubini_ray (hx : 0 < x.im) (u' : ℂ) (n : ℝ) {γ : ℝ → ℂ} (hγ : Continuous γ) (e : ℂ)
    {C a : ℝ} (ha : 0 < a) {G : ℝ → ℝ} (hG : IntegrableOn G (Ioi 0))
    (hΦ : AEStronglyMeasurable (fun s ↦ z9_Phi x (γ s)) (volume.restrict (Ioi 0)))
    (hb : ∀ μ s : ℝ, 0 < s → ‖cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
      n21_c_FE x (z9_pt x μ n) (γ s)‖ ≤ C * (Real.exp (-(a * μ ^ 2)) * G s)) :
    Integrable (fun μ : ℝ ↦ cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
      ∫ s in Ioi (0 : ℝ), n21_c_FE x (z9_pt x μ n) (γ s) * e) ∧
    ∫ s in Ioi (0 : ℝ), z9_F x u' (γ s) * e = -(1 + I) * (I * z9_b x) *
      ∫ μ : ℝ, cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
        ∫ s in Ioi (0 : ℝ), n21_c_FE x (z9_pt x μ n) (γ s) * e := by
  have hb0 := z9_b_ne_zero hx
  have hI1 : (1 + I : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  set h : ℝ → ℝ → ℂ := fun μ s ↦ cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
    (n21_c_FE x (z9_pt x μ n) (γ s) * e) with hh
  have hI : Integrable (Function.uncurry h) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom : Integrable (fun z : ℝ × ℝ ↦ (C * ‖e‖ * Real.exp (-a * z.1 ^ 2)) * G z.2)
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      ((integrable_exp_neg_mul_sq ha).const_mul (C * ‖e‖)).mul_prod hG
    refine hdom.mono' ?_ ?_
    · have h1 : Continuous fun z : ℝ × ℝ ↦ cexp (-(2 * π * I * (u' + z9_pt x z.1 n) ^ 2)) *
          n21_c_E (z9_pt x z.1 n) (γ z.2) * e := by
        unfold n21_c_E z9_pt; fun_prop
      have h2 : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ z9_Phi x (γ z.2))
          (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := hΦ.comp_snd
      refine (h1.aestronglyMeasurable.mul h2).congr (Eventually.of_forall fun z ↦ ?_)
      simp only [Function.uncurry, hh, n21_c_FE, Pi.mul_apply]; ring
    · have h0 : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), s ∈ Ioi (0 : ℝ) :=
        ae_restrict_mem measurableSet_Ioi
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h0] with z hz
      simp only [Function.uncurry, hh]
      rw [← mul_assoc, norm_mul]
      calc _ ≤ C * (Real.exp (-(a * z.1 ^ 2)) * G z.2) * ‖e‖ :=
            mul_le_mul_of_nonneg_right (hb z.1 z.2 hz) (norm_nonneg _)
        _ = _ := by rw [neg_mul]; ring
  refine ⟨?_, ?_⟩
  · refine hI.integral_prod_left.congr (Eventually.of_forall fun μ ↦ ?_)
    simp only [Function.uncurry, hh]
    rw [integral_const_mul]
  · have hsw := integral_integral_swap hI
    have hL : ∀ μ : ℝ, ∫ s in Ioi (0 : ℝ), h μ s =
        cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
          ∫ s in Ioi (0 : ℝ), n21_c_FE x (z9_pt x μ n) (γ s) * e := fun μ ↦
      integral_const_mul _ _
    have hR : ∀ s : ℝ, ∫ μ : ℝ, h μ s =
        z9_F x u' (γ s) * e / (-(1 + I) * (I * z9_b x)) := fun s ↦ by
      have e1 : ∀ μ : ℝ, h μ s = cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
          n21_c_E (z9_pt x μ n) (γ s) * (z9_Phi x (γ s) * e) := fun μ ↦ by
        simp only [hh, n21_c_FE]; ring
      simp_rw [e1]
      rw [integral_mul_const, z9_F, ← n21_c_lin_E hx u' n (γ s)]
      field_simp
    simp_rw [hL, hR] at hsw
    have hc : -(1 + I) * (I * z9_b x) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 hI1) (mul_ne_zero I_ne_zero hb0)
    rw [hsw, integral_div, mul_div_cancel₀ _ hc]

/-- `c_b = i(b + 1/b)/2` is the point `(½, ½)`. -/
lemma n21_c_cb_eq (x : ℂ) : z7_cb x = z9_pt x (1 / 2) (1 / 2) := by
  rw [z7_cb, z9_pt, z9_b]; push_cast; ring

/-- **Steps (Lin), (Fub) and (G)**: for `n < −½`, with `σ = u′ + w`, `w = i(μb + n/b)`,
`𝓡(u′) = −(1 + i)(ib)·∫_ℝ e^{−2πiσ²}·C_g·e^{−2πiwc_b}·Φ_b(w + c_b) dμ`. -/
theorem n21_c_R120_eq (hx : 0 < x.im) (u' : ℂ) {n : ℝ} (hn : n < -1 / 2) :
    z7_R120 x u' = -(1 + I) * (I * z9_b x) *
      ∫ μ : ℝ, cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
        (n21_c_Cg x * cexp (-(2 * π * I * z9_pt x μ n * z7_cb x)) *
          z9_Phi x (z9_pt x μ n + z7_cb x)) := by
  have h1 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1' : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  obtain ⟨δ, hδ0, hδ1, hL1, hL2⟩ := z9_line_lower hx h1 h1' h1 h1'
  obtain ⟨C, hC, hbd⟩ := n21_c_bound hx u' n hδ0 hδ1
  have hlam := z9_lam_pos hx
  set a := π / 4 * x.im with ha_def
  set B := -(z9_lam x * (n + 1 / 2)) with hB_def
  have ha : 0 < a := by have := Real.pi_pos; positivity
  have hB : 0 < B := by
    have : n + 1 / 2 < 0 := by linarith
    have := mul_neg_of_pos_of_neg hlam this
    simp only [hB_def]; linarith
  set y₀ := z9_y0 x (1 / 2) (1 / 2)
  have hr1 : ∀ σ : ℝ, y₀ + σ * z9_e1 x = y₀ + σ * z9_e1 x + ((0 : ℕ) : ℝ) * z9_e2 x :=
    fun σ ↦ by simp
  have hr2 : ∀ τ : ℝ, y₀ + τ * z9_e2 x = y₀ + ((0 : ℕ) : ℝ) * z9_e1 x + τ * z9_e2 x :=
    fun τ ↦ by simp
  -- the outgoing ray
  have hγ1 : Continuous fun s : ℝ ↦ y₀ + (s : ℂ) * z9_e1 x :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hγ2 : Continuous fun s : ℝ ↦ y₀ + (s : ℂ) * z9_e2 x :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hΦ1 : Continuous fun s : ℝ ↦ z9_Phi x (y₀ + s * z9_e1 x) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ContinuousAt.comp (g := z9_Phi x)
      (f := fun s : ℝ ↦ y₀ + (s : ℂ) * z9_e1 x) ?_ hγ1.continuousAt
    rw [hr1, z9_y0_add hx]
    exact n21_c_continuousAt_Phi hx fun i ↦ z9_ne_one_of_le hδ0 (hL1 0 s i)
  have hb1 : ∀ μ s : ℝ, 0 < s → ‖cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
      n21_c_FE x (z9_pt x μ n) (y₀ + s * z9_e1 x)‖ ≤
      C * (Real.exp (-(a * μ ^ 2)) * Real.exp (-B * s)) := fun μ s hs ↦ by
    rw [hr1, z9_y0_add hx]
    refine (hbd μ _ _ (by simp) (by linarith) (hL1 0 s)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le) hC.le
    simp only [hB_def]
    nlinarith [mul_nonneg ha.le (sq_nonneg (1 / 2 - 1 / 2 + ((0 : ℕ) : ℝ)))]
  obtain ⟨i1, f1⟩ := n21_c_fubini_ray hx u' n hγ1 (z9_e1 x) ha
    (exp_neg_integrableOn_Ioi 0 hB) hΦ1.aestronglyMeasurable hb1
  -- the incoming ray
  have hΦ2 : Continuous fun s : ℝ ↦ z9_Phi x (y₀ + s * z9_e2 x) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ContinuousAt.comp (g := z9_Phi x)
      (f := fun s : ℝ ↦ y₀ + (s : ℂ) * z9_e2 x) ?_ hγ2.continuousAt
    rw [hr2, z9_y0_add hx]
    exact n21_c_continuousAt_Phi hx fun i ↦ z9_ne_one_of_le hδ0 (hL2 0 s i)
  have hb2 : ∀ μ s : ℝ, 0 < s → ‖cexp (-(2 * π * I * (u' + z9_pt x μ n) ^ 2)) *
      n21_c_FE x (z9_pt x μ n) (y₀ + s * z9_e2 x)‖ ≤
      C * (Real.exp (-(a * μ ^ 2)) * Real.exp (-a * s ^ 2)) := fun μ s hs ↦ by
    rw [hr2, z9_y0_add hx]
    refine (hbd μ _ _ (by linarith) (by simp) (hL2 0 s)).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le) hC.le
    have e0 : (1 / 2 - 1 / 2 + ((0 : ℕ) : ℝ)) = 0 := by simp
    have e1 : (1 / 2 - 1 / 2 + s) = s := by ring
    rw [e0, e1, mul_zero, add_zero, neg_mul]
  obtain ⟨i2, f2⟩ := n21_c_fubini_ray hx u' n hγ2 (z9_e2 x) ha
    (integrable_exp_neg_mul_sq ha).integrableOn hΦ2.aestronglyMeasurable hb2
  rw [← z9_theorem120_Gamma hx u' h1 h1' h1 h1', z9_IGamma, f1, f2, ← mul_sub,
    ← integral_sub i1 i2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun μ ↦ ?_)
  simp only
  rw [← mul_sub, ← n21_c_fourier hx h1 h1' h1 h1' μ hn, n21_c_IG]


/-! ### The inversion relation and the state integral -/

/-- `N(i(Mb + N/b)) ≠ 0` when `N + ½` is not an integer. -/
lemma n21_c_N_ne_zero (hx : 0 < x.im) {M N : ℝ} (hN : ∀ k : ℤ, N + 1 / 2 ≠ k) :
    z9_N x (z9_pt x M N) ≠ 0 := by
  rw [z9_N]
  refine qPochhammerInf_ne_zero _ (z9_norm_Q_lt_one hx) fun i h ↦ ?_
  rw [z9_aN_pt hx, z9_Q, ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : ((M + 1 / 2 + i : ℝ) : ℂ) * x + ((N + 1 / 2 - k : ℝ) : ℂ) = 0 := by
    apply mul_left_cancel₀ hpi
    push_cast
    rw [mul_zero, ← sub_eq_zero.2 hk]
    ring
  have e1 := congrArg Complex.im e
  simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at e1
  have hM : M + 1 / 2 + i = 0 := (mul_eq_zero.1 e1).resolve_right hx.ne'
  have e2 := congrArg Complex.re e
  simp only [hM, ofReal_zero, zero_mul, zero_add, ofReal_re, zero_re] at e2
  exact hN k (by linarith)

/-- The inversion relation in the form `Φ_b(z) = K₀·e^{πiz²}/Φ_b(−z)`. -/
lemma n21_c_Phi_inv (hx : 0 < x.im) {z : ℂ} (hD : z9_D x z ≠ 0) (hN : z9_N x (-z) ≠ 0) :
    z9_Phi x z = z9_K0 x * cexp (π * I * z ^ 2) / z9_Phi x (-z) := by
  have h := z9_inversion hx z
  rw [z9_Phi, z9_Phi, div_div_eq_mul_div, div_eq_div_iff hD hN]
  linear_combination h

/-- **Step (Chain)**: for `0 < ν < ½` and `u′ = (c_b − iu)/2`,
`𝓡(u′) = (1 + i)·C_g·K₀·e^{−2πi(u′−c_b)² + 2πic_b²}·I(u)`, `I(u)` the state integral over the
line `{i(Mb + ν/b)}` (`n21_Il`). -/
theorem n21_c_R120_Il (hx : 0 < x.im) (u : ℂ) {ν : ℝ} (hν : 0 < ν) (hν' : ν < 1 / 2) :
    z7_R120 x ((z7_cb x - I * u) / 2) = (1 + I) * n21_c_Cg x * z9_K0 x *
      cexp (-(2 * π * I * ((z7_cb x - I * u) / 2 - z7_cb x) ^ 2) + 2 * π * I * z7_cb x ^ 2) *
      n21_Il x ν u := by
  set u' := (z7_cb x - I * u) / 2 with hu'
  have hn : -ν - 1 / 2 < -1 / 2 := by linarith
  rw [n21_c_R120_eq hx u' hn]
  have hint : ∀ μ : ℝ, cexp (-(2 * π * I * (u' + z9_pt x μ (-ν - 1 / 2)) ^ 2)) *
      (n21_c_Cg x * cexp (-(2 * π * I * z9_pt x μ (-ν - 1 / 2) * z7_cb x)) *
        z9_Phi x (z9_pt x μ (-ν - 1 / 2) + z7_cb x)) =
      n21_c_Cg x * z9_K0 x *
        cexp (-(2 * π * I * (u' - z7_cb x) ^ 2) + 2 * π * I * z7_cb x ^ 2) *
        n21_g x u (z9_pt x (-1 / 2 - μ) ν) := fun μ ↦ by
    have hz : z9_pt x μ (-ν - 1 / 2) + z7_cb x = z9_pt x (μ + 1 / 2) (-ν) := by
      rw [n21_c_cb_eq, ← z9_pt_add]; congr 1; ring
    have hy : z9_pt x (-1 / 2 - μ) ν = -z9_pt x (μ + 1 / 2) (-ν) := by
      rw [z9_neg_pt]; congr 1 <;> ring
    have hw : z9_pt x μ (-ν - 1 / 2) = z9_pt x (μ + 1 / 2) (-ν) - z7_cb x := by
      rw [← hz]; ring
    have hD : z9_D x (z9_pt x (μ + 1 / 2) (-ν)) ≠ 0 :=
      z9_D_ne_zero hx (by rw [z9_cN_pt hx]; linarith)
    have hN : z9_N x (-z9_pt x (μ + 1 / 2) (-ν)) ≠ 0 := by
      rw [← hy]
      refine n21_c_N_ne_zero hx fun k hk ↦ ?_
      rcases le_or_gt k 0 with h | h
      · have : (k : ℝ) ≤ 0 := by exact_mod_cast h
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        linarith
    rw [hz, n21_c_Phi_inv hx hD hN, n21_g, hy, hw]
    set z := z9_pt x (μ + 1 / 2) (-ν)
    have he : cexp (-(2 * π * I * (u' + (z - z7_cb x)) ^ 2)) *
        (cexp (-(2 * π * I * (z - z7_cb x) * z7_cb x)) * cexp (π * I * z ^ 2)) =
        cexp (-(2 * π * I * (u' - z7_cb x) ^ 2) + 2 * π * I * z7_cb x ^ 2) *
          cexp (-(π * I * (-z) ^ 2) + 2 * π * u * -z) := by
      have hu : u = I * (2 * u' - z7_cb x) := by
        rw [hu']; linear_combination u * I_sq
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      refine congrArg cexp ?_
      linear_combination (2 * π * z) * hu
    linear_combination (n21_c_Cg x * z9_K0 x / z9_Phi x (-z)) * he
  simp_rw [hint]
  rw [integral_const_mul,
    integral_sub_left_eq_self (fun M : ℝ ↦ n21_g x u (z9_pt x M ν)) volume (-1 / 2), n21_Il]
  ring

end MockTheta.N21
