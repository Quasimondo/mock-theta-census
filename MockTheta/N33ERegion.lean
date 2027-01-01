module

public import MockTheta.N33EHolo
import Mathlib.Tactic

/-!
# `I` and `J` on `e^{−iδ}ℝ` off the real axis: holomorphy in `(x, u)` and integrability

* `n33_upper`: near `x₀` with `Im x₀ > 0` and `0 < δ < π/2 − |arg b|`, `n29_FI δ = n21_I · δ` and
  `n29_FJ δ = n21_J · δ` are holomorphic in `(x, u)`, and the integrands are integrable at `x₀`;
* `n33_lower`: the same below the axis, for `n21_I x⁻¹ δ u` and `n28_Jline x 1 δ 0 u`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N21 MockTheta.N28 MockTheta.N29

variable {δ : ℝ}

lemma n33_norm_e (δ : ℝ) : ‖cexp (-(δ * I))‖ = 1 := norm_cexp_neg_mul_I δ

lemma n33_gauss_zero (u : ℂ) (r δ : ℝ) :
    cexp (-(π * I * (0 + r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (0 + r * cexp (-(δ * I)))) =
      cexp (-(π * I * (r * cexp (-(δ * I))) ^ 2) + 2 * π * u * (r * cexp (-(δ * I)))) := by
  rw [zero_add]

/-- The integrals with the holomorphic integrand `A`: holomorphy and integrability. -/
lemma n33_gauss_pkg {V : Set ℂ} (hV : IsOpen V) (hδ : 0 < δ) (hδ2 : δ < π / 2)
    {A : ℂ → ℝ → ℂ} {C : ℝ} (hmeas : ∀ x ∈ V, Measurable (A x))
    (hdiff : ∀ r, ∀ x ∈ V, DifferentiableAt ℂ (fun x' ↦ A x' r) x)
    (hbd : ∀ x ∈ V, ∀ r, ‖A x r‖ ≤ C) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ ∫ r : ℝ, cexp (-(π * I * (0 + r * cexp (-(δ * I))) ^ 2) +
      2 * π * q.2 * (0 + r * cexp (-(δ * I)))) * A q.1 r) (V ×ˢ univ) ∧
    ∀ x ∈ V, ∀ u : ℂ, Integrable (fun r : ℝ ↦ cexp (-(π * I * (0 + r * cexp (-(δ * I))) ^ 2) +
      2 * π * u * (0 + r * cexp (-(δ * I)))) * A x r) := by
  have hbd' : ∀ x ∈ V, ∀ r : ℝ, ‖A x r‖ ≤ C * Real.exp (0 * |r|) := fun x hx r ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]; exact hbd x hx r
  exact ⟨differentiableOn_integral_gaussLine hV hδ hδ2
    (fun x hx ↦ (hmeas x hx).aestronglyMeasurable) hdiff hbd',
    fun x hx u ↦ integrable_gaussLine hδ hδ2 (hmeas x hx).aestronglyMeasurable
      (hbd' x hx)⟩

lemma n33_DifferentiableOn_congr {V : Set ℂ} {f g : ℂ × ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (V ×ˢ univ)) (h : ∀ x ∈ V, ∀ u, f (x, u) = g (x, u)) :
    DifferentiableOn ℂ f (V ×ˢ univ) :=
  hg.congr fun q hq ↦ h q.1 hq.1 q.2

/-- **Above the axis**: `n29_FI δ`, `n29_FJ δ` are holomorphic in `(x, u)` near `x₀`. -/
theorem n33_upper {x₀ : ℂ} (hx₀ : 0 < x₀.im) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x₀)|) :
    ∃ V : Set ℂ, IsOpen V ∧ x₀ ∈ V ∧ (∀ x ∈ V, 0 < x.im) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FI δ p.1 p.2) (V ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FJ δ p.1 p.2) (V ×ˢ univ) ∧
      ∀ u : ℂ, Integrable (fun r : ℝ ↦ n21_g x₀ u (r * cexp (-(δ * I))) * cexp (-(δ * I))) ∧
        Integrable (fun r : ℝ ↦ n21_g x₀ u (r * cexp (-(δ * I))) /
          (1 + n21_w x₀ (r * cexp (-(δ * I)))) * cexp (-(δ * I))) := by
  have hpi := Real.pi_pos
  set e := cexp (-(δ * I))
  rw [← n33_arg_b_upper hx₀] at hδ'
  have hδ2 : δ < π / 2 := by linarith [(z9_arg_b hx₀).1]
  obtain ⟨ε₁, hε₁, C, hA⟩ := n33_A_local hx₀ hδ hδ'
  set ζ : ℂ → ℂ := fun X ↦ ((2 * π : ℝ) : ℂ) * (e / z9_b X)
  have hζc : ContinuousAt ζ x₀ :=
    continuousAt_const.mul (continuousAt_const.div
      (n33_differentiableAt_b (n33_upper_slit hx₀)).continuousAt (z9_b_ne_zero hx₀))
  have hζre : 0 < (ζ x₀).re := by
    simp only [ζ, re_ofReal_mul]
    exact mul_pos (by positivity) (n33_dir_pos (z9_b_ne_zero hx₀) hδ
      (by rwa [← n33_arg_b_upper hx₀])).2
  obtain ⟨ε₂, hε₂, K, hK, hker⟩ := n33_ker_local hζc hζre
  set V := ball x₀ (min ε₁ ε₂)
  have hV1 : ∀ x ∈ V, x ∈ ball x₀ ε₁ := fun x hx ↦ ball_subset_ball (min_le_left _ _) hx
  have hV2 : ∀ x ∈ V, x ∈ ball x₀ ε₂ := fun x hx ↦ ball_subset_ball (min_le_right _ _) hx
  have hw : ∀ X (r : ℝ), n21_w X (r * e) = cexp (r * ζ X) := fun X r ↦ by
    simp only [n21_w, ζ]; congr 1; push_cast; ring
  have hden : ∀ x ∈ V, ∀ r : ℝ, 1 + n21_w x (r * e) ≠ 0 := fun x hx r h0 ↦ by
    have := hker x (hV2 x hx) r
    rw [← hw, h0, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hK))
  set AI : ℂ → ℝ → ℂ := fun X r ↦ n33_A X δ r * e
  set AJ : ℂ → ℝ → ℂ := fun X r ↦ n33_A X δ r * e * (1 + n21_w X (r * e))⁻¹
  have hwc : ∀ X, Continuous (fun r : ℝ ↦ n21_w X (r * e)) := fun X ↦ by
    unfold n21_w; fun_prop
  obtain ⟨hdI, hiI⟩ := n33_gauss_pkg (A := AI) (C := C) isOpen_ball hδ hδ2
    (fun x hx ↦ (n33_measurable_A (hA x (hV1 x hx)).1 δ).mul measurable_const)
    (fun r x hx ↦ (n33_differentiableAt_A (hA x (hV1 x hx)).1 hδ (hA x (hV1 x hx)).2.1
      r).mul_const _)
    (fun x hx r ↦ by simp only [AI]; rw [norm_mul, n33_norm_e, mul_one]
                     exact (hA x (hV1 x hx)).2.2 r)
  obtain ⟨hdJ, hiJ⟩ := n33_gauss_pkg (A := AJ) (C := C * K) isOpen_ball hδ hδ2
    (fun x hx ↦ ((n33_measurable_A (hA x (hV1 x hx)).1 δ).mul measurable_const).mul
      ((continuous_const.add (hwc x)).measurable.inv))
    (fun r x hx ↦ by
      have hXi := (hA x (hV1 x hx)).1
      have hwd : DifferentiableAt ℂ (fun X ↦ n21_w X (r * e)) x := by
        unfold n21_w
        exact ((differentiableAt_const _).div (n33_differentiableAt_b (n33_upper_slit hXi))
          (z9_b_ne_zero hXi)).cexp
      exact ((n33_differentiableAt_A hXi hδ (hA x (hV1 x hx)).2.1 r).mul_const _).mul
        ((differentiableAt_const _).add hwd |>.inv (hden x hx r)))
    (fun x hx r ↦ by
      simp only [AJ]
      rw [norm_mul, norm_mul, n33_norm_e, mul_one, norm_inv]
      have h1 := (hA x (hV1 x hx)).2.2 r
      have h2 : ‖1 + n21_w x (r * e)‖⁻¹ ≤ K := by
        rw [hw]; calc _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hK) (hker x (hV2 x hx) r)
          _ = K := inv_inv K
      exact mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1))
  have aeI : ∀ x ∈ V, ∀ u, (fun r : ℝ ↦ n21_g x u (r * e) * e) =ᵐ[volume]
      fun r : ℝ ↦ cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) * AI x r :=
    fun x hx u ↦ by
      filter_upwards [n33_g_ae (hA x (hV1 x hx)).1 hδ (hA x (hV1 x hx)).2.1 u] with r h
      rw [h]; simp only [AI]; ring
  have aeJ : ∀ x ∈ V, ∀ u, (fun r : ℝ ↦ n21_g x u (r * e) / (1 + n21_w x (r * e)) * e)
      =ᵐ[volume] fun r : ℝ ↦ cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) *
        AJ x r :=
    fun x hx u ↦ by
      filter_upwards [n33_g_ae (hA x (hV1 x hx)).1 hδ (hA x (hV1 x hx)).2.1 u] with r h
      rw [h]; simp only [AJ]; ring
  have hx₀V : x₀ ∈ V := mem_ball_self (lt_min hε₁ hε₂)
  refine ⟨V, isOpen_ball, hx₀V, fun x hx ↦ (hA x (hV1 x hx)).1, ?_, ?_,
    fun u ↦ ⟨(hiI x₀ hx₀V u).congr (aeI x₀ hx₀V u).symm,
      (hiJ x₀ hx₀V u).congr (aeJ x₀ hx₀V u).symm⟩⟩
  · refine n33_DifferentiableOn_congr hdI fun x hx u ↦ ?_
    simp only [n29_FI, if_pos (hA x (hV1 x hx)).1]
    exact integral_congr_ae (aeI x hx u)
  · refine n33_DifferentiableOn_congr hdJ fun x hx u ↦ ?_
    simp only [n29_FJ, if_pos (hA x (hV1 x hx)).1]
    exact integral_congr_ae (aeJ x hx u)

/-- **Below the axis**: `n29_FI δ = n21_I (·)⁻¹ δ`, `n29_FJ δ = n28_Jline · 1 δ 0` are
holomorphic in `(x, u)` near `x₀`. -/
theorem n33_lower {x₀ : ℂ} (hx₀ : x₀.im < 0) (hδ : 0 < δ)
    (hδ' : δ < π / 2 - |arg (z9_b x₀)|) :
    ∃ V : Set ℂ, IsOpen V ∧ x₀ ∈ V ∧ (∀ x ∈ V, x.im < 0) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FI δ p.1 p.2) (V ×ˢ univ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n29_FJ δ p.1 p.2) (V ×ˢ univ) ∧
      ∀ u : ℂ, Integrable (fun r : ℝ ↦ n21_g x₀⁻¹ u (r * cexp (-(δ * I))) * cexp (-(δ * I))) ∧
        Integrable (fun r : ℝ ↦ n21_g x₀⁻¹ u (r * cexp (-(δ * I))) /
          (1 + cexp (2 * π * z9_b x₀⁻¹ * (r * cexp (-(δ * I))))) * cexp (-(δ * I))) := by
  have hpi := Real.pi_pos
  set e := cexp (-(δ * I))
  set X₀ := x₀⁻¹
  have hX₀ : 0 < X₀.im := n29_im_inv_pos hx₀
  have hx0 : x₀ ≠ 0 := fun h ↦ by rw [h] at hx₀; simp at hx₀
  have hδX : δ < π / 2 - arg (z9_b X₀) := by rwa [n33_arg_b_lower hx₀]
  have hδ2 : δ < π / 2 := by linarith [(z9_arg_b hX₀).1]
  obtain ⟨ε₁, hε₁, C, hA⟩ := n33_A_local hX₀ hδ hδX
  set ζ : ℂ → ℂ := fun x ↦ ((2 * π : ℝ) : ℂ) * (z9_b x⁻¹ * e)
  have hζc : ContinuousAt ζ x₀ :=
    continuousAt_const.mul (((n33_differentiableAt_b (n33_upper_slit hX₀)).continuousAt.comp
      (continuousAt_inv₀ hx0)).mul continuousAt_const)
  have hζre : 0 < (ζ x₀).re := by
    simp only [ζ, re_ofReal_mul]
    exact mul_pos (by positivity) (n33_dir_pos (z9_b_ne_zero hX₀) hδ
      (by rwa [← n33_arg_b_upper hX₀])).1
  obtain ⟨ε₂, hε₂, K, hK, hker⟩ := n33_ker_local hζc hζre
  set V := ({x : ℂ | x.im < 0} ∩ (fun x : ℂ ↦ x⁻¹) ⁻¹' ball X₀ ε₁) ∩ ball x₀ ε₂
  have hVo : IsOpen V := by
    refine IsOpen.inter ?_ isOpen_ball
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_im continuous_const)
      isOpen_ball
    exact continuousOn_inv₀.mono fun x (hx : x.im < 0) h ↦ by rw [h] at hx; simp at hx
  have hx₀V : x₀ ∈ V := ⟨⟨hx₀, mem_ball_self hε₁⟩, mem_ball_self hε₂⟩
  have hV1 : ∀ x ∈ V, x⁻¹ ∈ ball X₀ ε₁ := fun x hx ↦ hx.1.2
  have hV2 : ∀ x ∈ V, x ∈ ball x₀ ε₂ := fun x hx ↦ hx.2
  have hVi : ∀ x ∈ V, x.im < 0 := fun x hx ↦ hx.1.1
  have hVne : ∀ x ∈ V, x ≠ 0 := fun x hx h ↦ by have := hVi x hx; rw [h] at this; simp at this
  have hw : ∀ x (r : ℝ), cexp (2 * π * z9_b x⁻¹ * (r * e)) = cexp (r * ζ x) := fun x r ↦ by
    simp only [ζ]; congr 1; push_cast; ring
  have hden : ∀ x ∈ V, ∀ r : ℝ, 1 + cexp (2 * π * z9_b x⁻¹ * (r * e)) ≠ 0 := fun x hx r h0 ↦ by
    have := hker x (hV2 x hx) r
    rw [← hw, h0, norm_zero] at this
    exact absurd this (not_le.2 (inv_pos.2 hK))
  set AI : ℂ → ℝ → ℂ := fun x r ↦ n33_A x⁻¹ δ r * e
  set AJ : ℂ → ℝ → ℂ := fun x r ↦
    n33_A x⁻¹ δ r * e * (1 + cexp (2 * π * z9_b x⁻¹ * (r * e)))⁻¹
  have hAd : ∀ r, ∀ x ∈ V, DifferentiableAt ℂ (fun x' ↦ n33_A x'⁻¹ δ r) x := fun r x hx ↦
    (n33_differentiableAt_A (hA _ (hV1 x hx)).1 hδ (hA _ (hV1 x hx)).2.1 r).comp x
      (differentiableAt_inv (hVne x hx))
  obtain ⟨hdI, hiI⟩ := n33_gauss_pkg (A := AI) (C := C) hVo hδ hδ2
    (fun x hx ↦ (n33_measurable_A (hA _ (hV1 x hx)).1 δ).mul measurable_const)
    (fun r x hx ↦ (hAd r x hx).mul_const _)
    (fun x hx r ↦ by simp only [AI]; rw [norm_mul, n33_norm_e, mul_one]
                     exact (hA _ (hV1 x hx)).2.2 r)
  obtain ⟨hdJ, hiJ⟩ := n33_gauss_pkg (A := AJ) (C := C * K) hVo hδ hδ2
    (fun x hx ↦ ((n33_measurable_A (hA _ (hV1 x hx)).1 δ).mul measurable_const).mul
      ((continuous_const.add (by fun_prop : Continuous fun r : ℝ ↦
        cexp (2 * π * z9_b x⁻¹ * (r * e)))).measurable.inv))
    (fun r x hx ↦ by
      have hXi := (hA _ (hV1 x hx)).1
      have hwd : DifferentiableAt ℂ (fun x' ↦ cexp (2 * π * z9_b x'⁻¹ * (r * e))) x := by
        have hb : DifferentiableAt ℂ (fun x' : ℂ ↦ z9_b x'⁻¹) x :=
          (n33_differentiableAt_b (n33_upper_slit hXi)).comp x
            (differentiableAt_inv (hVne x hx))
        exact (((differentiableAt_const _).mul hb).mul (differentiableAt_const _)).cexp
      exact ((hAd r x hx).mul_const _).mul
        ((differentiableAt_const _).add hwd |>.inv (hden x hx r)))
    (fun x hx r ↦ by
      simp only [AJ]
      rw [norm_mul, norm_mul, n33_norm_e, mul_one, norm_inv]
      have h1 := (hA _ (hV1 x hx)).2.2 r
      have h2 : ‖1 + cexp (2 * π * z9_b x⁻¹ * (r * e))‖⁻¹ ≤ K := by
        rw [hw]; calc _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hK) (hker x (hV2 x hx) r)
          _ = K := inv_inv K
      exact mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1))
  have aeI : ∀ x ∈ V, ∀ u, (fun r : ℝ ↦ n21_g x⁻¹ u (r * e) * e) =ᵐ[volume]
      fun r : ℝ ↦ cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) * AI x r :=
    fun x hx u ↦ by
      filter_upwards [n33_g_ae (hA _ (hV1 x hx)).1 hδ (hA _ (hV1 x hx)).2.1 u] with r h
      rw [h]; simp only [AI]; ring
  have aeJ : ∀ x ∈ V, ∀ u, (fun r : ℝ ↦ n21_g x⁻¹ u (r * e) /
      (1 + cexp (2 * π * z9_b x⁻¹ * (r * e))) * e) =ᵐ[volume]
      fun r : ℝ ↦ cexp (-(π * I * (0 + r * e) ^ 2) + 2 * π * u * (0 + r * e)) * AJ x r :=
    fun x hx u ↦ by
      filter_upwards [n33_g_ae (hA _ (hV1 x hx)).1 hδ (hA _ (hV1 x hx)).2.1 u] with r h
      rw [h]; simp only [AJ]; ring
  refine ⟨V, hVo, hx₀V, hVi, ?_, ?_,
    fun u ↦ ⟨(hiI x₀ hx₀V u).congr (aeI x₀ hx₀V u).symm,
      (hiJ x₀ hx₀V u).congr (aeJ x₀ hx₀V u).symm⟩⟩
  · refine n33_DifferentiableOn_congr hdI fun x hx u ↦ ?_
    simp only [n29_FI, if_neg (not_lt.2 (hVi x hx).le), if_pos (hVi x hx)]
    exact integral_congr_ae (aeI x hx u)
  · refine n33_DifferentiableOn_congr hdJ fun x hx u ↦ ?_
    simp only [n29_FJ, if_neg (not_lt.2 (hVi x hx).le), if_pos (hVi x hx)]
    rw [← integral_congr_ae (aeJ x hx u), n28_Jline]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    have e1 : cexp (-(δ * I)) * (r + (0 : ℝ) * I) = r * e := by push_cast; ring
    simp only
    rw [e1, div_one]

end MockTheta.N33
