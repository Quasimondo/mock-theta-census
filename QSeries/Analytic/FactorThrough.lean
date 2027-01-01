module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Tactic

/-!
# Holomorphic functions constant on the fibres of a holomorphic map

Let `U ⊆ ℂ` be open and connected, `Z` holomorphic and not constant on `U`, and `F` holomorphic
on `U` with `F a = F b` whenever `Z a = Z b`. Then `F = E ∘ Z` on `U` with `E` holomorphic on the
open set `Z(U)` (`exists_differentiableOn_comp_of_fiber`).

Proof: `E(c) = F(u)` for any `u` with `Z u = c`. Near a value `Z u` with `Z'(u) ≠ 0`, `E = F ∘ g`
for the local inverse `g` of `Z`. The critical points of `Z` are isolated; near a critical
value `Z u₀`, `E` is holomorphic off `Z u₀` and continuous at `Z u₀` (open mapping theorem), so
the singularity is removable.
-/

@[expose] public section

open Filter Topology Set Metric

noncomputable section

namespace QSeries.Analytic

variable {U : Set ℂ} {Z F : ℂ → ℂ}

/-- Local open mapping for a holomorphic `Z`, not constant on the connected open `U`. -/
lemma nhds_le_map_of_nonconst_on (hUc : IsPreconnected U) (hZ : AnalyticOnNhd ℂ Z U)
    (hnc : ∃ a ∈ U, ∃ b ∈ U, Z a ≠ Z b) {u : ℂ} (hu : u ∈ U) : 𝓝 (Z u) ≤ map Z (𝓝 u) := by
  rcases (hZ u hu).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := hnc
    have hc := hZ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hUc hu
      (show Z =ᶠ[𝓝 u] fun _ ↦ Z u from h)
    exact hab ((hc ha).trans (hc hb).symm)
  · exact h

/-- **Factorisation through `Z`**: a holomorphic `F` constant on the fibres of a nonconstant
holomorphic `Z` (on a connected open `U`) is `E ∘ Z` with `E` holomorphic on `Z(U)`. -/
theorem exists_differentiableOn_comp_of_fiber (hU : IsOpen U) (hUc : IsPreconnected U)
    (hZ : AnalyticOnNhd ℂ Z U) (hF : DifferentiableOn ℂ F U)
    (hnc : ∃ a ∈ U, ∃ b ∈ U, Z a ≠ Z b) (hfib : ∀ a ∈ U, ∀ b ∈ U, Z a = Z b → F a = F b) :
    ∃ E : ℂ → ℂ, DifferentiableOn ℂ E (Z '' U) ∧ ∀ u ∈ U, F u = E (Z u) := by
  classical
  let E : ℂ → ℂ := fun c ↦ if h : ∃ u ∈ U, Z u = c then F (Classical.choose h) else 0
  have hE : ∀ u ∈ U, E (Z u) = F u := fun u hu ↦ by
    have h : ∃ v ∈ U, Z v = Z u := ⟨u, hu, rfl⟩
    simp only [E, h, ↓reduceDIte]
    exact hfib _ (Classical.choose_spec h).1 _ hu (Classical.choose_spec h).2
  -- holomorphy at regular values
  have hreg : ∀ u ∈ U, deriv Z u ≠ 0 → DifferentiableAt ℂ E (Z u) := by
    intro u hu hd
    have hs : HasStrictDerivAt Z (deriv Z u) u := (hZ u hu).hasStrictDerivAt
    set g := hs.localInverse Z (deriv Z u) u hd
    have hg : HasStrictDerivAt g (deriv Z u)⁻¹ (Z u) := hs.to_localInverse hd
    have hgt : Tendsto g (𝓝 (Z u)) (𝓝 u) := by
      have := (hs.hasStrictFDerivAt_equiv hd).localInverse_tendsto
      exact this
    have hgu : g (Z u) = u := by
      have := (hs.hasStrictFDerivAt_equiv hd).localInverse_apply_image
      exact this
    have heq : E =ᶠ[𝓝 (Z u)] F ∘ g := by
      filter_upwards [hs.eventually_right_inverse hd, hgt (hU.mem_nhds hu)] with c h1 h2
      rw [Function.comp_apply, ← hE _ h2]
      exact congrArg E h1.symm
    have hFg : DifferentiableAt ℂ (F ∘ g) (Z u) := by
      refine DifferentiableAt.comp _ ?_ hg.hasDerivAt.differentiableAt
      rw [hgu]
      exact hF.differentiableAt (hU.mem_nhds hu)
    exact hFg.congr_of_eventuallyEq heq
  -- holomorphy at every value
  have hall : ∀ u ∈ U, DifferentiableAt ℂ E (Z u) := by
    intro u₀ hu₀
    by_cases hd : deriv Z u₀ ≠ 0
    · exact hreg u₀ hu₀ hd
    push Not at hd
    -- the zeros of `Z'` are isolated
    have hiso : ∀ᶠ z in 𝓝[≠] u₀, deriv Z z ≠ 0 := by
      rcases ((hZ.deriv) u₀ hu₀).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        obtain ⟨a, ha, b, hb, hab⟩ := hnc
        have hc := (hZ.deriv).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hu₀ h
        exact hab (hU.is_const_of_deriv_eq_zero hUc hZ.differentiableOn hc ha hb)
      · exact h
    obtain ⟨r, hr0, hr⟩ : ∃ r > 0, ball u₀ r ⊆ U ∧ ∀ z ∈ ball u₀ r, z ≠ u₀ → deriv Z z ≠ 0 := by
      obtain ⟨r₁, hr₁, h₁⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hu₀)
      obtain ⟨r₂, hr₂, h₂⟩ := Metric.mem_nhdsWithin_iff.1 hiso
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans h₁,
        fun z hz hne ↦ h₂ ⟨ball_subset_ball (min_le_right _ _) hz, hne⟩⟩
    have hV : Z '' ball u₀ r ∈ 𝓝 (Z u₀) :=
      nhds_le_map_of_nonconst_on hUc hZ hnc hu₀ (image_mem_map (ball_mem_nhds u₀ hr0))
    have hdiff : DifferentiableOn ℂ E (Z '' ball u₀ r \ {Z u₀}) := by
      rintro c ⟨⟨u, hu, rfl⟩, hne⟩
      have hne' : u ≠ u₀ := fun h ↦ hne (by rw [h]; rfl)
      exact (hreg u (hr.1 hu) (hr.2 u hu hne')).differentiableWithinAt
    have hcont : ContinuousAt E (Z u₀) := by
      intro W hW
      rw [hE u₀ hu₀] at hW
      have h1 : F ⁻¹' W ∩ ball u₀ r ∈ 𝓝 u₀ :=
        inter_mem ((hF.continuousOn.continuousAt (hU.mem_nhds hu₀)) hW) (ball_mem_nhds u₀ hr0)
      have h2 : Z '' (F ⁻¹' W ∩ ball u₀ r) ∈ 𝓝 (Z u₀) :=
        nhds_le_map_of_nonconst_on hUc hZ hnc hu₀ (image_mem_map h1)
      change E ⁻¹' W ∈ 𝓝 (Z u₀)
      refine mem_of_superset h2 ?_
      rintro c ⟨u, ⟨huW, hub⟩, rfl⟩
      change E (Z u) ∈ W
      rw [hE u (hr.1 hub)]
      exact huW
    have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hV).1 ⟨hdiff, hcont⟩
    exact this.differentiableAt hV
  refine ⟨E, ?_, fun u hu ↦ (hE u hu).symm⟩
  rintro _ ⟨u, hu, rfl⟩
  exact (hall u hu).differentiableWithinAt

/-- **Quotients with simple zeros in the denominator**: if `D` has only simple zeros in `U` and
`y` vanishes there, `Φ = y/D` (with `Φ = y'/D'` at the zeros) is holomorphic on `U` and
`y = Φ·D`. -/
theorem differentiableOn_div_of_simple_zeros (hU : IsOpen U) {y D : ℂ → ℂ}
    (hy : DifferentiableOn ℂ y U) (hD : DifferentiableOn ℂ D U)
    (hz : ∀ u ∈ U, D u = 0 → y u = 0 ∧ deriv D u ≠ 0) :
    DifferentiableOn ℂ (fun u ↦ if D u = 0 then deriv y u / deriv D u else y u / D u) U ∧
      ∀ u ∈ U, y u = (if D u = 0 then deriv y u / deriv D u else y u / D u) * D u := by
  refine ⟨fun u₀ hu₀ ↦ ?_, fun u hu ↦ ?_⟩
  · have hU0 : U ∈ 𝓝 u₀ := hU.mem_nhds hu₀
    by_cases h0 : D u₀ = 0
    · obtain ⟨hy0, hd0⟩ := hz u₀ hu₀ h0
      have hdy : DifferentiableOn ℂ (dslope y u₀) U := (Complex.differentiableOn_dslope hU0).2 hy
      have hdD : DifferentiableOn ℂ (dslope D u₀) U := (Complex.differentiableOn_dslope hU0).2 hD
      have hne : ∀ᶠ z in 𝓝 u₀, dslope D u₀ z ≠ 0 :=
        ((hdD.differentiableAt hU0).continuousAt).eventually_ne (by rwa [dslope_same])
      have heq : (fun u ↦ if D u = 0 then deriv y u / deriv D u else y u / D u) =ᶠ[𝓝 u₀]
          fun z ↦ dslope y u₀ z / dslope D u₀ z := by
        filter_upwards [hne] with z hz'
        by_cases hzu : z = u₀
        · subst hzu; simp [h0, dslope_same]
        · have hDz : D z = (z - u₀) * dslope D u₀ z := by
            have := sub_smul_dslope D u₀ z; rw [h0, sub_zero, smul_eq_mul] at this
            exact this.symm
          have hyz : y z = (z - u₀) * dslope y u₀ z := by
            have := sub_smul_dslope y u₀ z; rw [hy0, sub_zero, smul_eq_mul] at this
            exact this.symm
          have hsub : z - u₀ ≠ 0 := sub_ne_zero.2 hzu
          have hDz0 : D z ≠ 0 := by rw [hDz]; exact mul_ne_zero hsub hz'
          simp only [hDz0, ↓reduceIte]
          rw [hDz, hyz]
          field_simp
      exact (((hdy.differentiableAt hU0).div (hdD.differentiableAt hU0)
        (by rwa [dslope_same])).congr_of_eventuallyEq heq).differentiableWithinAt
    · have hne : ∀ᶠ z in 𝓝 u₀, D z ≠ 0 :=
        ((hD.differentiableAt hU0).continuousAt).eventually_ne h0
      have heq : (fun u ↦ if D u = 0 then deriv y u / deriv D u else y u / D u) =ᶠ[𝓝 u₀]
          fun z ↦ y z / D z := by
        filter_upwards [hne] with z hz' using by simp [hz']
      exact (((hy.differentiableAt hU0).div (hD.differentiableAt hU0) h0).congr_of_eventuallyEq
        heq).differentiableWithinAt
  · by_cases h0 : D u = 0
    · simp [h0, (hz u hu h0).1]
    · simp only [h0, ↓reduceIte]; field_simp

end QSeries.Analytic
