module

public import QSeries.Analytic.IdentityPreconnected
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

/-!
# Continuation from the upper half plane through the cut plane

Let `V ⊆ ℂ \ (−∞, 0]` be open with countable complement in the cut plane, and `f`, `g`
holomorphic on `V`. If `f = g` at the points of `V` in the upper half plane outside a countable
set, then `f = g` on all of `V` (`eqOn_of_upper_slit`): `V` is preconnected
(`isPreconnected_slitPlane_diff_countable`), `f = g` on the open set `V ∩ ℍ` by density and
continuity, and the identity theorem along `V` (`eventuallyEq_of_isPreconnected`) does the rest.
`eqOn_of_lower_slit` is the same from the lower half plane.
-/

@[expose] public section

open Complex Set Filter Topology

namespace QSeries.Analytic

/-- **Continuation from the upper half plane** along an open `V ⊆ ℂ \ (−∞, 0]` with countable
complement in the cut plane. -/
theorem eqOn_of_upper_slit {V : Set ℂ} (hVo : IsOpen V) (hVs : V ⊆ slitPlane)
    (hVc : (slitPlane \ V).Countable) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ x ∈ V, 0 < x.im → x ∉ C → f x = g x) : ∀ x ∈ V, f x = g x := by
  set H : Set ℂ := {z | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_im
  have hHs : H ⊆ slitPlane := fun z hz ↦ Or.inr (ne_of_gt hz)
  set U := V ∩ H
  have hUo : IsOpen U := hVo.inter hHo
  -- `f = g` on `U`
  have hU : EqOn f g U := by
    have hd := Set.Countable.dense_compl ℂ hC
    have hsub : U ⊆ closure (U ∩ Cᶜ) := hd.open_subset_closure_inter hUo
    refine EqOn.of_subset_closure (s := U ∩ Cᶜ) (fun z hz ↦ h z hz.1.1 hz.1.2 hz.2)
      (hf.continuousOn.mono inter_subset_left) (hg.continuousOn.mono inter_subset_left)
      inter_subset_left hsub
  -- a point of `U`
  obtain ⟨x₁, hx₁H, hx₁c⟩ : ∃ x₁ ∈ H, x₁ ∉ slitPlane \ V := by
    obtain ⟨z, hz1, hz2⟩ :=
      (Set.Countable.dense_compl ℂ hVc).inter_open_nonempty H hHo ⟨I, by simp [H]⟩
    exact ⟨z, hz1, hz2⟩
  have hx₁V : x₁ ∈ V := by
    by_contra hn; exact hx₁c ⟨hHs hx₁H, hn⟩
  have hev : f =ᶠ[𝓝 x₁] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds ⟨hx₁V, hx₁H⟩) hU
  have hVp : IsPreconnected V := by
    have e : V = slitPlane \ (slitPlane \ V) := by
      ext z; simp only [Set.mem_sdiff, not_and, not_not]
      exact ⟨fun hz ↦ ⟨hVs hz, fun _ ↦ hz⟩, fun hz ↦ hz.2 hz.1⟩
    rw [e]; exact isPreconnected_slitPlane_diff_countable hVc
  intro x hx
  exact (eventuallyEq_of_isPreconnected hVo subset_rfl hVp hf hg hx₁V hx hev).eq_of_nhds

/-- **Continuation from the lower half plane** along an open `V ⊆ ℂ \ (−∞, 0]` with countable
complement in the cut plane. -/
theorem eqOn_of_lower_slit {V : Set ℂ} (hVo : IsOpen V) (hVs : V ⊆ slitPlane)
    (hVc : (slitPlane \ V).Countable) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ x ∈ V, x.im < 0 → x ∉ C → f x = g x) : ∀ x ∈ V, f x = g x := by
  set H : Set ℂ := {z | z.im < 0}
  have hHo : IsOpen H := isOpen_lt continuous_im continuous_const
  have hHs : H ⊆ slitPlane := fun z hz ↦ Or.inr (ne_of_lt hz)
  set U := V ∩ H
  have hUo : IsOpen U := hVo.inter hHo
  -- `f = g` on `U`
  have hU : EqOn f g U := by
    have hd := Set.Countable.dense_compl ℂ hC
    have hsub : U ⊆ closure (U ∩ Cᶜ) := hd.open_subset_closure_inter hUo
    refine EqOn.of_subset_closure (s := U ∩ Cᶜ) (fun z hz ↦ h z hz.1.1 hz.1.2 hz.2)
      (hf.continuousOn.mono inter_subset_left) (hg.continuousOn.mono inter_subset_left)
      inter_subset_left hsub
  -- a point of `U`
  obtain ⟨x₁, hx₁H, hx₁c⟩ : ∃ x₁ ∈ H, x₁ ∉ slitPlane \ V := by
    obtain ⟨z, hz1, hz2⟩ :=
      (Set.Countable.dense_compl ℂ hVc).inter_open_nonempty H hHo ⟨-I, by simp [H]⟩
    exact ⟨z, hz1, hz2⟩
  have hx₁V : x₁ ∈ V := by
    by_contra hn; exact hx₁c ⟨hHs hx₁H, hn⟩
  have hev : f =ᶠ[𝓝 x₁] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds ⟨hx₁V, hx₁H⟩) hU
  have hVp : IsPreconnected V := by
    have e : V = slitPlane \ (slitPlane \ V) := by
      ext z; simp only [Set.mem_sdiff, not_and, not_not]
      exact ⟨fun hz ↦ ⟨hVs hz, fun _ ↦ hz⟩, fun hz ↦ hz.2 hz.1⟩
    rw [e]; exact isPreconnected_slitPlane_diff_countable hVc
  intro x hx
  exact (eventuallyEq_of_isPreconnected hVo subset_rfl hVp hf hg hx₁V hx hev).eq_of_nhds

end QSeries.Analytic
