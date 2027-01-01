module

public import QSeries.Modular.EichlerPeriod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-!
# Joint differentiability of `eichlerQ h k a u` and the `ū`-derivative of `R(u)`

* `hasFDerivAt_uncurry_of_hasDerivAt_fst`: if `a ↦ Q(a, u)` has derivative `G(a, u)` on a convex
  open `U` for every `u ∈ V` (open), `G` is jointly continuous on `U × V`, and `u ↦ Q(a₀, u)`
  has derivative `D` at `u₀`, then `(a, u) ↦ Q(a, u)` is (complex) Fréchet differentiable at
  `(a₀, u₀)` with derivative `(da, du) ↦ da·G(a₀, u₀) + du·D`. (Proof: `Q(a, u) = Q(a₀, u) +
  (a − a₀)·∫₀¹ G(a₀ + t(a − a₀), u) dt`, and the parametric integral is continuous.)
* `differentiableOn_eichlerQ_snd`: `u ↦ eichlerQ h k a u` is holomorphic on `ℍ` for `a ∈ ℍ`;
* `hasFDerivAt_eichlerQ_conj_real`: `R(u) = eichlerQ h k (−ū) u` is real differentiable on
  `ℍ`, with derivative `w ↦ w·A + w̄·k(2i·Im u)^{−1/2}h(−ū)` for some `A`: the Wirtinger
  derivative is `∂R/∂ū = k·(2i·Im u)^{−1/2}·h(−ū)`.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology ComplexConjugate
open scoped Real

noncomputable section

namespace QSeries.Modular

/-- Joint differentiability from a derivative in the first variable that is jointly continuous
and a derivative in the second variable at one point. -/
theorem hasFDerivAt_uncurry_of_hasDerivAt_fst {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Q G : ℂ → ℂ → E} {U V : Set ℂ} (hU : IsOpen U)
    (hUc : Convex ℝ U) (hV : IsOpen V)
    (hQ : ∀ a ∈ U, ∀ u ∈ V, HasDerivAt (fun a ↦ Q a u) (G a u) a)
    (hG : ContinuousOn (fun p : ℂ × ℂ ↦ G p.1 p.2) (U ×ˢ V))
    {a₀ u₀ : ℂ} (ha₀ : a₀ ∈ U) (hu₀ : u₀ ∈ V) {D : E}
    (hD : HasDerivAt (fun u ↦ Q a₀ u) D u₀) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ Q p.1 p.2)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (G a₀ u₀) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight D) (a₀, u₀) := by
  set W := U ×ˢ V with hW
  have hWo : IsOpen W := hU.prod hV
  have hp₀ : ((a₀, u₀) : ℂ × ℂ) ∈ W := ⟨ha₀, hu₀⟩
  -- the segment stays in `U`
  have hseg : ∀ a ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, a₀ + (t : ℂ) * (a - a₀) ∈ U := by
    intro a ha t ht
    have := hUc ha₀ ha (sub_nonneg.2 ht.2) ht.1 (by ring)
    convert this using 1
    simp only [real_smul]; push_cast; ring
  set Ψ : ℂ × ℂ → E := fun p ↦ ∫ t in (0 : ℝ)..1, G (a₀ + (t : ℂ) * (p.1 - a₀)) p.2 with hΨ
  -- the integrand is continuous
  have hcont : ContinuousOn (fun q : (ℂ × ℂ) × ℝ ↦ G (a₀ + (q.2 : ℂ) * (q.1.1 - a₀)) q.1.2)
      (W ×ˢ uIcc (0 : ℝ) 1) := by
    have hm : Continuous fun q : (ℂ × ℂ) × ℝ ↦ ((a₀ + (q.2 : ℂ) * (q.1.1 - a₀), q.1.2) : ℂ × ℂ) :=
      by fun_prop
    refine hG.comp hm.continuousOn fun q hq ↦ ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    rw [uIcc_of_le zero_le_one] at h3
    exact ⟨hseg _ h1 _ h3, h2⟩
  -- the decomposition
  have hdec : ∀ p ∈ W, Q p.1 p.2 = Q a₀ p.2 + (p.1 - a₀) • Ψ p := by
    rintro ⟨a, u⟩ ⟨ha, hu⟩
    simp only
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ Q (a₀ + (t : ℂ) * (a - a₀)) u)
        ((a - a₀) • G (a₀ + (t : ℂ) * (a - a₀)) u) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hφ : HasDerivAt (fun t : ℝ ↦ a₀ + (t : ℂ) * (a - a₀)) (a - a₀) t := by
        have := ((hasDerivAt_id t).ofReal_comp.mul_const (a - a₀)).const_add a₀
        simpa using this
      exact (hQ _ (hseg a ha t ht) u hu).scomp t hφ
    have hint : IntervalIntegrable (fun t : ℝ ↦ (a - a₀) • G (a₀ + (t : ℂ) * (a - a₀)) u)
        volume 0 1 := by
      refine (ContinuousOn.intervalIntegrable ?_)
      refine ContinuousOn.const_smul ?_ _
      have hm : Continuous fun t : ℝ ↦ ((a₀ + (t : ℂ) * (a - a₀), u) : ℂ × ℂ) := by fun_prop
      refine hG.comp hm.continuousOn fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      exact ⟨hseg a ha t ht, hu⟩
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    rw [intervalIntegral.integral_smul] at this
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero, add_sub_cancel] at this
    rw [hΨ]; simp only
    rw [this]; abel
  -- `Ψ` is continuous at `(a₀, u₀)` with value `G(a₀, u₀)`
  have hΨc : ContinuousAt Ψ (a₀, u₀) := by
    have h0 : ContDiffOn ℝ 0 (fun p : ℂ × ℂ ↦ Ψ p) W := by
      refine ContDiffOn.parametric_intervalIntegral hWo ?_
      exact contDiffOn_zero.2 hcont
    exact (contDiffOn_zero.1 h0).continuousAt (hWo.mem_nhds hp₀)
  have hΨ0 : Ψ (a₀, u₀) = G a₀ u₀ := by
    simp [hΨ]
  -- the second summand
  have hsnd : HasFDerivAt (fun p : ℂ × ℂ ↦ (p.1 - a₀) • Ψ p)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (G a₀ u₀)) (a₀, u₀) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    have ht : Tendsto (fun h : ℂ × ℂ ↦ Ψ ((a₀, u₀) + h)) (𝓝 0) (𝓝 (G a₀ u₀)) := by
      have hT : Tendsto (fun h : ℂ × ℂ ↦ (a₀, u₀) + h) (𝓝 0) (𝓝 (a₀, u₀)) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ × ℂ))).const_add ((a₀, u₀) : ℂ × ℂ)
      rw [← hΨ0]
      exact hΨc.tendsto.comp hT
    filter_upwards [(Metric.tendsto_nhds.1 ht) c hc] with h hh
    rw [dist_eq_norm] at hh
    simp only [Prod.fst_add, add_sub_cancel_left, sub_self, zero_smul, sub_zero,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst']
    rw [← smul_sub, norm_smul]
    calc ‖h.1‖ * ‖Ψ ((a₀, u₀) + h) - G a₀ u₀‖ ≤ ‖h‖ * c :=
          mul_le_mul (norm_fst_le h) hh.le (norm_nonneg _) (norm_nonneg _)
      _ = c * ‖h‖ := mul_comm _ _
  have hfst : HasFDerivAt (fun p : ℂ × ℂ ↦ Q a₀ p.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight D) (a₀, u₀) := by
    have := hD.hasFDerivAt.comp ((a₀, u₀) : ℂ × ℂ) (hasFDerivAt_snd (𝕜 := ℂ))
    exact this.congr_fderiv (ContinuousLinearMap.ext fun p ↦ by simp)
  have hsum := hfst.add hsnd
  rw [add_comm ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (G a₀ u₀))]
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hWo.mem_nhds hp₀] with p hp
  exact hdec p hp

section Eichler

variable {d : ℕ} {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}

/-- `u ↦ eichlerQ h k a u` is holomorphic on `ℍ` for `a ∈ ℍ`. -/
theorem differentiableOn_eichlerQ_snd (hyp : EichlerHyp h ρ) (k : ℂ) {a : ℂ} (ha : 0 < a.im) :
    DifferentiableOn ℂ (fun u ↦ eichlerQ h k a u) {u | 0 < u.im} := by
  refine DifferentiableOn.const_smul ?_ k
  refine differentiableOn_setIntegral_pi isOpen_upper measurableSet_Ioi
    (fun u hu ↦ ?_) (fun s hs ↦ ?_) (fun u hu ↦ ?_)
  · have hu' : 0 < u.im := hu
    refine (continuousOn_vert hyp ha.le ?_).aestronglyMeasurable measurableSet_Ioi
    rw [add_im]; linarith
  · intro u hu
    have hu' : 0 < u.im := hu
    have hs' : (0 : ℝ) < s := hs
    have hw2 : (a + I * s + u).im ≠ 0 := by rw [add_im, im_add_I_mul]; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have hc : DifferentiableAt ℂ (fun z : ℂ ↦ (a + I * s + z) ^ (-(1 / 2 : ℂ))) u :=
      DifferentiableAt.cpow_const (by fun_prop) (mem_slitPlane_of_im_ne hw2)
    exact (hc.const_mul I).smul_const _
  · have hu' : 0 < u.im := hu
    set m := a.im with hm
    set R := |a.re| with hR
    have hm0 : 0 < m := ha
    have hR0 : 0 ≤ R := abs_nonneg _
    obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
      (div_pos hm0 (by positivity : 0 < R + m)) (cone_param_le hm0 hR0)
    refine ⟨u.im / 2, by positivity, fun s ↦ (u.im / 2) ^ (-(1 / 2 : ℝ)) *
      (M * Real.exp (-ε * s)), ((exp_neg_integrableOn_Ioi 0 hε).const_mul M).const_mul _,
      fun y hy s hs ↦ ?_⟩
    have hs' : (0 : ℝ) < s := hs
    have h1 := abs_im_sub_le hy
    rw [abs_lt] at h1
    have hm1 : m ≤ (a + I * s).im := by rw [im_add_I_mul]; linarith
    have hR1 : |(a + I * s).re| ≤ R := by rw [re_add_I_mul]
    have hpos : 0 < (a + I * s).im := lt_of_lt_of_le hm0 hm1
    have hhb := hMb _ hpos (cone_of_box hm0 hR0 hm1 hR1)
    have hexp : Real.exp (-ε * ‖a + I * s‖) ≤ Real.exp (-ε * s) := by
      refine Real.exp_le_exp.2 ?_
      have : s ≤ ‖a + I * s‖ := by
        have := abs_im_le_norm (a + I * s); rw [im_add_I_mul] at this
        have : a.im + s ≤ |a.im + s| := le_abs_self _
        linarith
      nlinarith
    have hroot : ‖(a + I * s + y) ^ (-(1 / 2 : ℂ))‖ ≤ (u.im / 2) ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half]
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, im_add_I_mul]
      refine le_trans ?_ (le_abs_self _)
      linarith
    rw [norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_mul hroot (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _)
      (by positivity)

/-- `(a, u) ↦ eichlerQ h k a u` is complex differentiable on `ℍ × ℍ`, with
`∂_a = −k·(a + u)^{−1/2}·h(a)`. -/
theorem hasFDerivAt_eichlerQ_uncurry (hyp : EichlerHyp h ρ) (k : ℂ) {a₀ u₀ : ℂ}
    (ha : 0 < a₀.im) (hu : 0 < u₀.im) :
    ∃ D : Fin d → ℂ, HasFDerivAt (fun p : ℂ × ℂ ↦ eichlerQ h k p.1 p.2)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (-(k • ((a₀ + u₀) ^ (-(1 / 2 : ℂ)) • h a₀))) +
        (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight D) (a₀, u₀) := by
  have hconv : Convex ℝ {a : ℂ | 0 < a.im} := convex_halfSpace_im_gt 0
  refine ⟨deriv (fun u ↦ eichlerQ h k a₀ u) u₀,
    hasFDerivAt_uncurry_of_hasDerivAt_fst (G := fun a u ↦ -(k • ((a + u) ^ (-(1 / 2 : ℂ)) • h a)))
      isOpen_upper hconv isOpen_upper (fun a ha u hu ↦ hasDerivAt_eichlerQ hyp k ha hu) ?_ ha hu
      ((differentiableOn_eichlerQ_snd hyp k ha).differentiableAt
        (isOpen_upper.mem_nhds hu)).hasDerivAt⟩
  have h1 : ContinuousOn (fun p : ℂ × ℂ ↦ (p.1 + p.2) ^ (-(1 / 2 : ℂ)))
      ({a : ℂ | 0 < a.im} ×ˢ {a : ℂ | 0 < a.im}) := by
    refine ContinuousOn.cpow_const (by fun_prop) fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := hp
    have h1' : 0 < p.1.im := h1
    have h2' : 0 < p.2.im := h2
    exact mem_slitPlane_of_im_ne (by rw [add_im]; linarith)
  have h2 : ContinuousOn (fun p : ℂ × ℂ ↦ h p.1) ({a : ℂ | 0 < a.im} ×ˢ {a : ℂ | 0 < a.im}) :=
    hyp.holo.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  exact ((h1.smul h2).const_smul k).neg

/-- **The `ū`-derivative of `R`**: `R(u) = eichlerQ h k (−ū) u` is real differentiable at
`u ∈ ℍ` with derivative `w ↦ w·A + w̄·B`, `B = k·(2i·Im u)^{−1/2}·h(−ū)`, for some `A`; that is,
the Wirtinger derivative `∂R/∂ū` is `B`. -/
theorem hasFDerivAt_eichlerQ_conj_real (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ}
    (hu : 0 < u.im) :
    ∃ A : Fin d → ℂ, HasFDerivAt (𝕜 := ℝ) (fun τ ↦ eichlerQ h k (-conj τ) τ)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight A +
        (conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).smulRight
          (k • ((2 * I * u.im) ^ (-(1 / 2 : ℂ)) • h (-conj u)))) u := by
  have ha : 0 < (-conj u).im := by simpa using hu
  obtain ⟨D, hD⟩ := hasFDerivAt_eichlerQ_uncurry hyp k ha hu
  set ι : ℂ →L[ℝ] ℂ × ℂ := (-(conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)).prod
    (ContinuousLinearMap.id ℝ ℂ) with hι
  have hι' : HasFDerivAt (fun τ : ℂ ↦ ((-conj τ, τ) : ℂ × ℂ)) ι u := by
    convert ι.hasFDerivAt using 1
    funext τ; simp [hι]
  have hc := HasFDerivAt.comp (f := fun τ : ℂ ↦ ((-conj τ, τ) : ℂ × ℂ)) u
    (hD.restrictScalars ℝ) hι'
  refine ⟨D, ?_⟩
  have e : -conj u + u = 2 * I * u.im := by
    apply Complex.ext <;> simp; ring
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  funext j
  simp [hι, e]
  ring

end Eichler

end QSeries.Modular

end
