module

public import MockTheta.N77PV274E
import Mathlib.Tactic

/-!
# Wirtinger calculus and holomorphic parameter integrals (for v274 Lemmas P370 (ii), P371 (i))

* `n77_pp_hol_of_dbar`: a real differentiable function with `∂f/∂τ̄ = 0` is holomorphic;
* `n77_pp_dbar_of_hasFDerivAt`, `n77_pp_dbar_hol`, `n77_pp_hasFDeriv_mul_hol`,
  `n77_pp_hasFDeriv_im`: the rules used for `∂/∂τ̄`;
* `n77_pp_hasFDeriv_param`: the real derivative of `τ ↦ Φ(τ; Im τ)` for
  `Φ(τ; t) = Φ(τ; y₀) − ∫_{y₀}^t φ(τ; u) du` holomorphic in `τ`;
* `n77_pp_hol_param`: holomorphy of `τ ↦ ∫ φ(τ, u) dμ(u)` under a local integrable bound
  (Cauchy's estimate for the derivative).
-/

@[expose] public section

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real ComplexConjugate Interval

noncomputable section

namespace MockTheta.N77

lemma n77_pp_dbar_of_hasFDerivAt {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {τ : ℂ} (hf : HasFDerivAt f L τ) :
    n77_pp_dbar f τ = (L 1 + I * L I) / 2 := by
  rw [n77_pp_dbar, hf.fderiv]

/-- A real differentiable function with `∂f/∂τ̄ = 0` at `τ` is complex differentiable at `τ`. -/
lemma n77_pp_hol_of_dbar {f : ℂ → ℂ} {τ : ℂ} (hd : DifferentiableAt ℝ f τ)
    (h0 : n77_pp_dbar f τ = 0) : DifferentiableAt ℂ f τ := by
  set L := fderiv ℝ f τ
  have h0' : L 1 + I * L I = 0 := by
    rw [n77_pp_dbar] at h0; linear_combination 2 * h0
  have hI : L I = I * L 1 := by
    linear_combination (-I) * h0' + L I * I_mul_I
  have hL : ((1 : ℂ →L[ℂ] ℂ).smulRight (L 1)).restrictScalars ℝ = L := by
    ext1 z
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_eq_mul]
    conv_rhs => rw [← re_add_im z]
    have e : (z.re : ℂ) + z.im * I = z.re • (1 : ℂ) + z.im • I := by
      simp [Complex.real_smul]
    rw [e, map_add, map_smul, map_smul, hI, Complex.real_smul, Complex.real_smul]
    conv_lhs => rw [← re_add_im z]
    ring
  exact (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt hL).differentiableAt

lemma n77_pp_dbar_hol {f : ℂ → ℂ} {τ : ℂ} (hf : DifferentiableAt ℂ f τ) :
    n77_pp_dbar f τ = 0 := by
  rw [n77_pp_dbar_of_hasFDerivAt (hf.hasFDerivAt.restrictScalars ℝ)]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have : (fderiv ℂ f τ) I = I * fderiv ℂ f τ 1 := by
    rw [show I = I • (1 : ℂ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  rw [this]
  linear_combination (fderiv ℂ f τ 1) * I_mul_I / 2

/-- The real derivative of `h·k` for `h` holomorphic. -/
lemma n77_pp_hasFDeriv_mul_hol {h k : ℂ → ℂ} {τ : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hh : DifferentiableAt ℂ h τ) (hk : HasFDerivAt k L τ) :
    HasFDerivAt (fun z ↦ h z * k z) (h τ • L + k τ • (fderiv ℂ h τ).restrictScalars ℝ) τ :=
  (hh.hasFDerivAt.restrictScalars ℝ).mul hk

lemma n77_pp_dbar_mul_hol {h k : ℂ → ℂ} {τ : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hh : DifferentiableAt ℂ h τ) (hk : HasFDerivAt k L τ) :
    n77_pp_dbar (fun z ↦ h z * k z) τ = h τ * ((L 1 + I * L I) / 2) := by
  rw [n77_pp_dbar_of_hasFDerivAt (n77_pp_hasFDeriv_mul_hol hh hk)]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
  have : (fderiv ℂ h τ) I = I * fderiv ℂ h τ 1 := by
    rw [show I = I • (1 : ℂ) by simp, map_smul, smul_eq_mul, smul_eq_mul, mul_one]
  rw [this]
  linear_combination k τ * (fderiv ℂ h τ 1) * I_mul_I / 2

/-- The real derivative of `τ ↦ Q(Im τ)`. -/
lemma n77_pp_hasFDeriv_im {Q : ℝ → ℂ} {q : ℂ} {τ : ℂ} (hQ : HasDerivAt Q q τ.im) :
    HasFDerivAt (fun z : ℂ ↦ Q z.im) ((ContinuousLinearMap.toSpanSingleton ℝ q).comp imCLM) τ := by
  have := hQ.hasFDerivAt.comp τ imCLM.hasFDerivAt
  simpa [Function.comp_def] using this

lemma n77_pp_im_apply (q : ℂ) :
    (((ContinuousLinearMap.toSpanSingleton ℝ q).comp imCLM) 1 = 0) ∧
      (((ContinuousLinearMap.toSpanSingleton ℝ q).comp imCLM) I = q) := by
  simp

/-! ### `τ ↦ Φ(τ; Im τ)` -/

/-- The real derivative of `τ ↦ Φ(τ; Im τ)`, where `Φ(·; y₀)` has complex derivative `c` at `τ₀`
and `Φ(τ; s) = Φ(τ; y₀) − ∫_{y₀}^s φ(τ; u) du` near `(τ₀, y₀)`, `φ` continuous near
`(τ₀, y₀)`: it is `h ↦ c·h − φ(τ₀; y₀)·Im h`. -/
lemma n77_pp_hasFDeriv_param {φ Φ : ℂ → ℝ → ℂ} {τ₀ c : ℂ} {S : Set (ℂ × ℝ)}
    (hΦ : HasDerivAt (fun τ ↦ Φ τ τ₀.im) c τ₀) (hS : S ∈ 𝓝 (τ₀, τ₀.im))
    (hφ : ContinuousOn (fun p : ℂ × ℝ ↦ φ p.1 p.2) S)
    (hdiff : ∀ᶠ h in 𝓝 (0 : ℂ), Φ (τ₀ + h) (τ₀.im + h.im) =
      Φ (τ₀ + h) τ₀.im - ∫ u in τ₀.im..(τ₀.im + h.im), φ (τ₀ + h) u) :
    HasFDerivAt (fun τ ↦ Φ τ τ.im)
      (((1 : ℂ →L[ℂ] ℂ).smulRight c).restrictScalars ℝ -
        ((1 : ℝ →L[ℝ] ℝ).smulRight (φ τ₀ τ₀.im)).comp imCLM) τ₀ := by
  set y₀ := τ₀.im
  set φ₀ := φ τ₀ y₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hA : (fun h : ℂ ↦ Φ (τ₀ + h) y₀ - Φ τ₀ y₀ - h * c) =o[𝓝 0] fun h ↦ h := by
    have := hasDerivAt_iff_isLittleO_nhds_zero.1 hΦ
    simpa [smul_eq_mul] using this
  have hB : (fun h : ℂ ↦ -(∫ u in y₀..(y₀ + h.im), φ (τ₀ + h) u) + h.im * φ₀) =o[𝓝 0]
      fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨ρ, hρ, hρS⟩ := Metric.mem_nhds_iff.1 hS
    have hcont : ContinuousAt (fun p : ℂ × ℝ ↦ φ p.1 p.2) (τ₀, y₀) :=
      hφ.continuousAt hS
    obtain ⟨ρ₂, hρ₂, hc⟩ := Metric.continuousAt_iff.1 hcont ε hε
    have hball : ball (0 : ℂ) (min ρ ρ₂) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (lt_min hρ hρ₂)
    filter_upwards [hball] with h hh
    rw [mem_ball_zero_iff] at hh
    have hmem : ∀ u ∈ uIcc y₀ (y₀ + h.im), dist ((τ₀ + h, u) : ℂ × ℝ) (τ₀, y₀) < min ρ ρ₂ := by
      intro u hu
      have hu' : |u - y₀| ≤ |h.im| := by
        rcases le_total y₀ (y₀ + h.im) with hl | hl
        · rw [uIcc_of_le hl] at hu
          rw [abs_of_nonneg (by linarith [hu.1]), abs_of_nonneg (by linarith)]; linarith [hu.2]
        · rw [uIcc_of_ge hl] at hu
          rw [abs_of_nonpos (by linarith [hu.2]), abs_of_nonpos (by linarith)]; linarith [hu.1]
      have him : |h.im| ≤ ‖h‖ := abs_im_le_norm h
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [dist_eq_norm] using hh, ?_⟩
      rw [Real.dist_eq]; linarith
    have hcon : ContinuousOn (fun u ↦ φ (τ₀ + h) u) (uIcc y₀ (y₀ + h.im)) := by
      refine hφ.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ hρS ?_
      exact lt_of_lt_of_le (hmem u hu) (min_le_left _ _)
    have hint : IntervalIntegrable (fun u ↦ φ (τ₀ + h) u) volume y₀ (y₀ + h.im) :=
      hcon.intervalIntegrable
    have e : -(∫ u in y₀..(y₀ + h.im), φ (τ₀ + h) u) + h.im * φ₀ =
        -∫ u in y₀..(y₀ + h.im), (φ (τ₀ + h) u - φ₀) := by
      rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
        intervalIntegral.integral_const, Complex.real_smul]
      push_cast; ring
    rw [e, norm_neg]
    have hle : ∀ u ∈ Ι y₀ (y₀ + h.im), ‖φ (τ₀ + h) u - φ₀‖ ≤ ε := by
      intro u hu
      have := hc (lt_of_lt_of_le (hmem u (uIoc_subset_uIcc hu)) (min_le_right _ _))
      rw [dist_eq_norm] at this
      exact this.le
    calc ‖∫ u in y₀..(y₀ + h.im), (φ (τ₀ + h) u - φ₀)‖ ≤ ε * |y₀ + h.im - y₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ ≤ ε * ‖h‖ := by
          gcongr
          rw [add_sub_cancel_left]; exact abs_im_le_norm h
  refine (hA.add hB).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [hdiff] with h hh
  simp only [sub_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, imCLM_apply, Complex.real_smul,
    add_im]
  rw [hh]
  ring

/-! ### Holomorphic parameter integrals -/

/-- `τ ↦ ∫ φ(τ, u) dμ(u)` is holomorphic on an open set `U` if every `φ(·, u)` is, the `φ(τ, ·)`
are measurable, and `φ` has a local integrable bound. -/
lemma n77_pp_hol_param {μ : Measure ℝ} {φ : ℂ → ℝ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hd : ∀ᵐ u ∂μ, DifferentiableOn ℂ (fun τ ↦ φ τ u) U)
    (hm : ∀ τ ∈ U, AEStronglyMeasurable (φ τ) μ)
    (hb : ∀ τ₀ ∈ U, ∃ r > 0, closedBall τ₀ r ⊆ U ∧ ∃ bound : ℝ → ℝ, Integrable bound μ ∧
      ∀ᵐ u ∂μ, ∀ τ ∈ closedBall τ₀ r, ‖φ τ u‖ ≤ bound u) :
    DifferentiableOn ℂ (fun τ ↦ ∫ u, φ τ u ∂μ) U := by
  intro τ₀ hτ₀
  obtain ⟨r, hr, hrU, bound, hbi, hbd⟩ := hb τ₀ hτ₀
  have hr2 : 0 < r / 2 := half_pos hr
  have hsub : ∀ x ∈ ball τ₀ (r / 2), closedBall x (r / 2) ⊆ closedBall τ₀ r := by
    intro x hx z hz
    rw [mem_closedBall] at hz ⊢
    rw [mem_ball] at hx
    linarith [dist_triangle z x τ₀]
  have hdiff : ∀ᵐ u ∂μ, ∀ x ∈ ball τ₀ (r / 2),
      HasDerivAt (fun τ ↦ φ τ u) (deriv (fun τ ↦ φ τ u) x) x := by
    filter_upwards [hd] with u hu x hx
    have : x ∈ U := hrU (hsub x hx (mem_closedBall_self hr2.le))
    exact ((hu x this).differentiableAt (hU.mem_nhds this)).hasDerivAt
  have hbound : ∀ᵐ u ∂μ, ∀ x ∈ ball τ₀ (r / 2),
      ‖deriv (fun τ ↦ φ τ u) x‖ ≤ bound u / (r / 2) := by
    filter_upwards [hd, hbd] with u hu hbu x hx
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hr2 ?_ fun z hz ↦
      hbu z (hsub x hx (sphere_subset_closedBall hz))
    refine DifferentiableOn.diffContOnCl ?_
    refine hu.mono fun z hz ↦ hrU (hsub x hx ?_)
    exact closure_ball_subset_closedBall hz
  have hτ₀m : AEStronglyMeasurable (φ τ₀) μ := hm τ₀ hτ₀
  have hint : Integrable (φ τ₀) μ := by
    refine Integrable.mono' hbi hτ₀m ?_
    filter_upwards [hbd] with u hu using hu τ₀ (mem_closedBall_self hr.le)
  -- measurability of the derivative, as a limit of difference quotients
  have hF'm : AEStronglyMeasurable (fun u ↦ deriv (fun τ ↦ φ τ u) τ₀) μ := by
    set s : ℕ → ℂ := fun n ↦ ((r / (2 * (n + 2)) : ℝ) : ℂ)
    have hs0 : ∀ n : ℕ, 0 < r / (2 * ((n : ℝ) + 2)) := fun n ↦ by positivity
    have hsmall : ∀ n : ℕ, r / (2 * ((n : ℝ) + 2)) < r / 2 := fun n ↦ by
      rw [div_lt_div_iff_of_pos_left hr (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hsU : ∀ n : ℕ, τ₀ + s n ∈ U := fun n ↦ by
      refine hrU ?_
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_real,
        Real.norm_of_nonneg (hs0 n).le]
      linarith [hsmall n]
    have hst : Tendsto s atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have : Tendsto (fun n : ℕ ↦ r / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          refine Tendsto.const_mul_atTop two_pos ?_
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h2 := (continuous_ofReal.tendsto 0).comp this
        rw [ofReal_zero] at h2
        exact h2
      · simp only [mem_compl_iff, mem_singleton_iff, s, ofReal_eq_zero]
        exact (hs0 n).ne'
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n u ↦ (s n)⁻¹ • (φ (τ₀ + s n) u - φ τ₀ u)) (fun n ↦ ?_) ?_
    · exact ((hm _ (hsU n)).sub hτ₀m).const_smul ((s n)⁻¹)
    · filter_upwards [hdiff] with u hu
      exact ((hu τ₀ (mem_ball_self hr2)).tendsto_slope_zero).comp hst
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds τ₀ hr2)
    (Filter.eventually_of_mem (hU.mem_nhds hτ₀) fun x hx ↦ hm x hx) hint hF'm hbound
    (hbi.div_const _) hdiff
  exact key.2.differentiableAt.differentiableWithinAt

end MockTheta.N77

end
