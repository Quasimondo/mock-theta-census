module

public import QSeries.Analytic.SlitContinuation
import Mathlib.Tactic

/-!
# Continuation from the lower half plane along a preconnected open set

`eqOn_of_preconnected_lower`: two functions holomorphic on an open preconnected `V ⊆ ℂ` that
meets the lower half plane, and that agree at the points of `V` in the lower half plane outside a
countable set, agree on `V`. `eq_of_countable_compl_continuousAt`: a function continuous at `c`
that equals `b` off a countable set equals `b` at `c`.
-/

@[expose] public section

open Complex Set Filter Topology

namespace QSeries.Analytic

/-- **Continuation from the lower half plane** along an open preconnected `V` meeting it. -/
theorem eqOn_of_preconnected_lower {V : Set ℂ} (hVo : IsOpen V) (hVp : IsPreconnected V)
    (hV1 : ∃ x ∈ V, x.im < 0) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (hg : DifferentiableOn ℂ g V) {C : Set ℂ} (hC : C.Countable)
    (h : ∀ x ∈ V, x.im < 0 → x ∉ C → f x = g x) : ∀ x ∈ V, f x = g x := by
  set H : Set ℂ := {z | z.im < 0}
  have hHo : IsOpen H := isOpen_lt continuous_im continuous_const
  set U := V ∩ H
  have hUo : IsOpen U := hVo.inter hHo
  have hU : EqOn f g U := by
    have hd := Set.Countable.dense_compl ℂ hC
    have hsub : U ⊆ closure (U ∩ Cᶜ) := hd.open_subset_closure_inter hUo
    refine EqOn.of_subset_closure (s := U ∩ Cᶜ) (fun z hz ↦ h z hz.1.1 hz.1.2 hz.2)
      (hf.continuousOn.mono inter_subset_left) (hg.continuousOn.mono inter_subset_left)
      inter_subset_left hsub
  obtain ⟨x₁, hx₁V, hx₁H⟩ := hV1
  have hev : f =ᶠ[𝓝 x₁] g :=
    Filter.eventuallyEq_of_mem (hUo.mem_nhds ⟨hx₁V, hx₁H⟩) hU
  intro x hx
  exact (eventuallyEq_of_isPreconnected hVo subset_rfl hVp hf hg hx₁V hx hev).eq_of_nhds

/-- A function continuous at `c` that equals `b` off a countable set equals `b` at `c`. -/
theorem eq_of_countable_compl_continuousAt {f : ℂ → ℂ} {c b : ℂ} (hf : ContinuousAt f c)
    {C : Set ℂ} (hC : C.Countable) (h : ∀ z, z ∉ C → f z = b) : f c = b := by
  have hd := Set.Countable.dense_compl ℂ hC
  have hmem : c ∈ closure Cᶜ := hd.closure_eq ▸ mem_univ c
  have h1 := mem_closure_image hf hmem
  have h2 : f '' Cᶜ ⊆ {b} := by rintro _ ⟨z, hz, rfl⟩; exact h z hz
  have h3 := closure_mono h2 h1
  rwa [closure_singleton, mem_singleton_iff] at h3

end QSeries.Analytic
