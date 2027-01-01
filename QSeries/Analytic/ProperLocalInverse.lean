module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic

/-!
# A proper local biholomorphism onto a disc has a holomorphic section

Let `σ` be holomorphic on an open set `E ⊆ ℂ` with `σ' ≠ 0` on `E`, mapping `E` into the disc
`B = ball 0 R`, and proper in the sense that `E ∩ σ⁻¹(closedBall 0 r)` is compact for every
`r < R`. Then for every `x₀ ∈ E` with `σ x₀ = 0` there is a holomorphic `u` on `B` with values
in `E`, `σ ∘ u = id` on `B` and `u 0 = x₀` (`pli_exists_inverse`). If moreover `E` is
preconnected, then also `u ∘ σ = id` on `E`, so `σ : E → B` is a biholomorphism
(`pli_exists_inverse_conn`).

Proof: the restriction `p : E → B` of `σ` is a local homeomorphism (inverse function theorem)
and a proper map, hence a closed map with finite fibres, hence a covering map
(`IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn`). The disc is simply connected, so the
identity of `B` lifts through `p` with `0 ↦ x₀`. A continuous right inverse of a function with
nonzero derivative is differentiable (`HasDerivAt.of_local_left_inverse`). In the preconnected
case, `u ∘ p` and `id` are two lifts of `p` through `p` agreeing at `x₀`.
-/

@[expose] public section

open Filter Topology Set Metric

noncomputable section

namespace QSeries.Analytic

/-- The common setting: covering map `E → ball 0 R` and a continuous section through `x₀`. -/
theorem pli_exists_section {σ : ℂ → ℂ} {E : Set ℂ} {R : ℝ} {x0 : ℂ}
    (hE : IsOpen E) (hx0 : x0 ∈ E) (hσx0 : σ x0 = 0)
    (hd : DifferentiableOn ℂ σ E) (hd0 : ∀ w ∈ E, deriv σ w ≠ 0)
    (hmaps : Set.MapsTo σ E (Metric.ball 0 R))
    (hproper : ∀ r < R, IsCompact (E ∩ σ ⁻¹' Metric.closedBall 0 r)) :
    ∃ (hR : (0 : ℂ) ∈ ball (0 : ℂ) R) (F : C(ball (0 : ℂ) R, E)),
      F ⟨0, hR⟩ = ⟨x0, hx0⟩ ∧ (∀ s, σ (F s) = s) ∧
      IsCoveringMap (fun w : E ↦ (⟨σ w, hmaps w.2⟩ : ball (0 : ℂ) R)) := by
  set B := ball (0 : ℂ) R
  have hR : (0 : ℂ) ∈ B := hσx0 ▸ hmaps hx0
  set p : E → B := fun w ↦ ⟨σ w, hmaps w.2⟩ with hp_def
  have hcont : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    exact (hd.continuousOn).comp_continuous continuous_subtype_val (fun w ↦ w.2)
  -- local homeomorphism
  have hloc : IsLocalHomeomorph p := by
    have h1 : IsLocalHomeomorphOn σ E := by
      intro w hw
      have hs : HasStrictDerivAt σ (deriv σ w) w :=
        (hd.analyticAt (hE.mem_nhds hw)).hasStrictDerivAt
      have hs' := hs.hasStrictFDerivAt_equiv (hd0 w hw)
      exact ⟨_, hs'.mem_toOpenPartialHomeomorph_source, by simp⟩
    have h2 : IsLocalHomeomorph (Subtype.val : E → ℂ) :=
      hE.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have h3 : IsLocalHomeomorph ((Subtype.val : B → ℂ) ∘ p) := by
      have := h1.comp (s := univ) h2.isLocalHomeomorphOn (fun w _ ↦ w.2)
      exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr this
    exact h3.of_comp isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph hcont
  -- proper
  have : LocallyCompactSpace B := isOpen_ball.locallyCompactSpace
  have hprop : IsProperMap p := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun K hK ↦ ?_⟩
    have hK' : IsCompact ((Subtype.val : B → ℂ) '' K) := hK.image continuous_subtype_val
    obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK'.isClosed
      (by rintro _ ⟨s, -, rfl⟩; exact s.2)
    rw [Subtype.isCompact_iff]
    have hcomp := hproper r hr
    refine hcomp.of_isClosed_subset ?_ ?_
    · have : (Subtype.val : E → ℂ) '' (p ⁻¹' K) =
          (E ∩ σ ⁻¹' closedBall 0 r) ∩ σ ⁻¹' ((Subtype.val : B → ℂ) '' K) := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          refine ⟨⟨w.2, ?_⟩, ⟨p w, hw, rfl⟩⟩
          exact ball_subset_closedBall (hKr ⟨p w, hw, rfl⟩)
        · rintro ⟨⟨hzE, -⟩, ⟨s, hs, hsz⟩⟩
          refine ⟨⟨z, hzE⟩, ?_, rfl⟩
          have : p ⟨z, hzE⟩ = s := Subtype.ext hsz.symm
          simpa [Set.mem_preimage, this] using hs
      rw [this]
      exact (hd.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed
        hcomp.isClosed hK'.isClosed
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨w.2, ball_subset_closedBall (hKr ⟨p w, hw, rfl⟩)⟩
  -- covering map
  have hfin : ∀ y ∈ (univ : Set B), (p ⁻¹' {y}).Finite := by
    intro y _
    refine (hprop.isCompact_preimage isCompact_singleton).finite ?_
    exact IsDiscrete.of_openPartialHomeomorph p subset_rfl fun e _ ↦
      let ⟨φ, h1, h2⟩ := hloc e; ⟨φ, h1, h2.symm⟩
  have hcov : IsCoveringMap p := isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (hprop.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn hfin
      (hloc.isLocalHomeomorphOn (s := _)))
  -- lifting
  have : ContractibleSpace B := (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, hR⟩
  have : LocallyPathConnectedSpace B := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B)
    ⟨0, hR⟩ ⟨x0, hx0⟩ (Subtype.ext hσx0)
  refine ⟨hR, F, hF0, fun s ↦ ?_, hcov⟩
  have := congrArg Subtype.val (congrFun hF s)
  simpa [p] using this

open Classical in
/-- The section of `pli_exists_section`, extended by `x₀` outside the disc. -/
def pli_ext {R : ℝ} {E : Set ℂ} (x0 : ℂ) (F : ball (0 : ℂ) R → E) (s : ℂ) : ℂ :=
  if h : s ∈ ball (0 : ℂ) R then (F ⟨s, h⟩ : ℂ) else x0

theorem pli_ext_of_mem {R : ℝ} {E : Set ℂ} (x0 : ℂ) (F : ball (0 : ℂ) R → E) {s : ℂ}
    (h : s ∈ ball (0 : ℂ) R) : pli_ext x0 F s = F ⟨s, h⟩ := by
  simp [pli_ext, h]

/-- A continuous section `F` of `σ` over the disc, extended by `x₀`, is holomorphic. -/
theorem pli_ext_spec {σ : ℂ → ℂ} {E : Set ℂ} {R : ℝ} {x0 : ℂ}
    (hE : IsOpen E) (hd : DifferentiableOn ℂ σ E) (hd0 : ∀ w ∈ E, deriv σ w ≠ 0)
    (hR : (0 : ℂ) ∈ ball (0 : ℂ) R) (F : C(ball (0 : ℂ) R, E)) (hF0 : (F ⟨0, hR⟩ : ℂ) = x0)
    (hF : ∀ s, σ (F s) = s) :
    DifferentiableOn ℂ (pli_ext x0 F) (Metric.ball 0 R) ∧
      Set.MapsTo (pli_ext x0 F) (Metric.ball 0 R) E ∧
      (∀ s ∈ Metric.ball (0 : ℂ) R, σ (pli_ext x0 F s) = s) ∧ pli_ext x0 F 0 = x0 := by
  set u := pli_ext x0 F
  have hu : ∀ s (h : s ∈ ball (0 : ℂ) R), u s = F ⟨s, h⟩ := fun s h ↦ pli_ext_of_mem x0 F h
  have huc : ContinuousOn u (ball 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp F.continuous using 1
    funext s
    exact hu s s.2
  have hσu : ∀ s ∈ ball (0 : ℂ) R, σ (u s) = s := fun s h ↦ by rw [hu s h]; exact hF _
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ by rw [hu s hs]; exact (F _).2, hσu,
    by rw [hu 0 hR, hF0]⟩
  have huE : u s ∈ E := by rw [hu s hs]; exact (F _).2
  have hder : HasDerivAt σ (deriv σ (u s)) (u s) :=
    (hd.differentiableAt (hE.mem_nhds huE)).hasDerivAt
  exact (hder.of_local_left_inverse (huc.continuousAt (isOpen_ball.mem_nhds hs)) (hd0 _ huE)
    (eventually_of_mem (isOpen_ball.mem_nhds hs) hσu)).differentiableAt.differentiableWithinAt

/-- **Holomorphic section** of a proper local biholomorphism `σ : E → ball 0 R` through a point
`x₀` of the fibre over `0`. -/
theorem pli_exists_inverse {σ : ℂ → ℂ} {E : Set ℂ} {R : ℝ} {x0 : ℂ}
    (hE : IsOpen E) (hx0 : x0 ∈ E) (hσx0 : σ x0 = 0)
    (hd : DifferentiableOn ℂ σ E) (hd0 : ∀ w ∈ E, deriv σ w ≠ 0)
    (hmaps : Set.MapsTo σ E (Metric.ball 0 R))
    (hproper : ∀ r < R, IsCompact (E ∩ σ ⁻¹' Metric.closedBall 0 r)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (Metric.ball 0 R) ∧ Set.MapsTo u (Metric.ball 0 R) E ∧
      (∀ s ∈ Metric.ball (0 : ℂ) R, σ (u s) = s) ∧ u 0 = x0 := by
  obtain ⟨hR, F, hF0, hF, -⟩ := pli_exists_section hE hx0 hσx0 hd hd0 hmaps hproper
  exact ⟨_, pli_ext_spec hE hd hd0 hR F (by rw [hF0]) hF⟩

/-- **Biholomorphism** version of `pli_exists_inverse`: if `E` is preconnected, the section `u`
is also a left inverse of `σ` on `E`. -/
theorem pli_exists_inverse_conn {σ : ℂ → ℂ} {E : Set ℂ} {R : ℝ} {x0 : ℂ}
    (hE : IsOpen E) (hEc : IsPreconnected E) (hx0 : x0 ∈ E) (hσx0 : σ x0 = 0)
    (hd : DifferentiableOn ℂ σ E) (hd0 : ∀ w ∈ E, deriv σ w ≠ 0)
    (hmaps : Set.MapsTo σ E (Metric.ball 0 R))
    (hproper : ∀ r < R, IsCompact (E ∩ σ ⁻¹' Metric.closedBall 0 r)) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (Metric.ball 0 R) ∧ Set.MapsTo u (Metric.ball 0 R) E ∧
      (∀ s ∈ Metric.ball (0 : ℂ) R, σ (u s) = s) ∧ u 0 = x0 ∧ ∀ w ∈ E, u (σ w) = w := by
  obtain ⟨hR, F, hF0, hF, hcov⟩ := pli_exists_section hE hx0 hσx0 hd hd0 hmaps hproper
  obtain ⟨hud, huE, hσu, hu0⟩ := pli_ext_spec hE hd hd0 hR F (by rw [hF0]) hF
  refine ⟨_, hud, huE, hσu, hu0, fun w hw ↦ ?_⟩
  have : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.mp hEc
  set p : E → ball (0 : ℂ) R := fun w ↦ ⟨σ w, hmaps w.2⟩
  have hFp := hcov.eq_of_comp_eq (g₁ := F ∘ p) (g₂ := id) (F.continuous.comp hcov.continuous)
    continuous_id (funext fun v ↦ Subtype.ext (hF (p v))) ⟨x0, hx0⟩
    (by rw [Function.comp_apply, id]; convert hF0)
  rw [pli_ext_of_mem x0 F (hmaps hw)]
  exact congrArg Subtype.val (congrFun hFp ⟨w, hw⟩)

end QSeries.Analytic
