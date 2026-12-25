module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# The identity theorem along preconnected sets, in several variables

For `E` a normed space over `ℂ` (for example `ℂ × ℂ × ℂ`):

* `eventuallyEq_of_isPreconnected`: if `f`, `g` are holomorphic on an open set `U`, `S ⊆ U` is
  preconnected (not necessarily open), and `f = g` near one point of `S`, then `f = g` near every
  point of `S`. The proof restricts to complex lines through a ball.
* `isPreconnected_slitPlane_diff_countable`: `ℂ \ (−∞, 0]` minus a countable set is preconnected.
-/

@[expose] public section

open Complex Set Filter Topology Metric

noncomputable section

namespace QSeries.Analytic

/-- Identity theorem on a ball: if `f`, `g` are holomorphic on `B(x, r)` and agree near a point
`a` of the ball, then they agree on the whole ball (restriction to the complex lines through
`a`). -/
theorem eqOn_ball_of_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x a : E} {r : ℝ} (hf : DifferentiableOn ℂ f (ball x r))
    (hg : DifferentiableOn ℂ g (ball x r)) (ha : a ∈ ball x r) (h : f =ᶠ[𝓝 a] g) :
    EqOn f g (ball x r) := by
  intro z hz
  set φ : ℂ → E := fun t ↦ a + t • (z - a) with hφ
  have hφc : Continuous φ := by fun_prop
  have hφd : Differentiable ℂ φ := by fun_prop
  set V : Set ℂ := φ ⁻¹' ball x r
  have hVo : IsOpen V := isOpen_ball.preimage hφc
  have hVc : Convex ℝ V := by
    have e : V = (fun t : ℂ ↦ t • (z - a)) ⁻¹' ((fun y ↦ a + y) ⁻¹' ball x r) := rfl
    rw [e]
    refine ((convex_ball x r).translate_preimage_right a).is_linear_preimage ?_
    exact ⟨fun s t ↦ add_smul s t _, fun c t ↦ smul_assoc c t _⟩
  have h0 : (0 : ℂ) ∈ V := by simpa [V, φ] using ha
  have h1 : (1 : ℂ) ∈ V := by simpa [V, φ] using hz
  have hmaps : MapsTo φ V (ball x r) := fun t ht ↦ ht
  have hfa := (hf.comp hφd.differentiableOn hmaps).analyticOnNhd hVo
  have hga := (hg.comp hφd.differentiableOn hmaps).analyticOnNhd hVo
  have ht : Tendsto φ (𝓝 0) (𝓝 a) := by simpa [φ] using hφc.tendsto 0
  have := hfa.eqOn_of_preconnected_of_eventuallyEq hga hVc.isPreconnected h0
    (h.comp_tendsto ht) h1
  simpa [φ] using this

/-- **Identity theorem along a preconnected set**: if `f`, `g` are holomorphic on an open set
`U`, `S ⊆ U` is preconnected, and `f = g` near one point of `S`, then `f = g` near every point of
`S`. -/
theorem eventuallyEq_of_isPreconnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set E} (hU : IsOpen U) (hSU : S ⊆ U) (hS : IsPreconnected S) {f g : E → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {p q : E} (hp : p ∈ S)
    (hq : q ∈ S) (h : f =ᶠ[𝓝 p] g) : f =ᶠ[𝓝 q] g := by
  set A : Set E := {s | f =ᶠ[𝓝 s] g}
  have hAo : IsOpen A := isOpen_setOfPred_eventually_nhds
  have hcl : ∀ s ∈ U, s ∈ closure A → s ∈ A := by
    intro s hs hsA
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU s hs
    obtain ⟨a, haA, haB⟩ := Metric.mem_closure_iff.mp hsA r hr
    have haB' : a ∈ ball s r := by rw [mem_ball, dist_comm]; exact haB
    have hEq := eqOn_ball_of_eventuallyEq (hf.mono hrU) (hg.mono hrU) haB' haA
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) hEq
  have hsub : S ⊆ A := by
    have hVo : IsOpen (U \ closure A) := hU.sdiff isClosed_closure
    refine hS.subset_left_of_subset_union hAo hVo ?_ ?_ ⟨p, hp, h⟩
    · exact Set.disjoint_left.mpr fun s hs hs' ↦ hs'.2 (subset_closure hs)
    · intro s hs
      by_cases hc : s ∈ closure A
      · exact Or.inl (hcl s (hSU hs) hc)
      · exact Or.inr ⟨hSU hs, hc⟩
  exact hsub hq

/-- `ℂ \ (−∞, 0]` minus a countable set is preconnected. -/
theorem isPreconnected_slitPlane_diff_countable {C : Set ℂ} (hC : C.Countable) :
    IsPreconnected (slitPlane \ C) := by
  set ψ : ℂ → ℂ := fun z ↦ exp (↑z.re + ((2 * Real.arctan z.im : ℝ) : ℂ) * I) with hψ
  set χ : ℂ → ℂ := fun w ↦ ↑(log w).re + ((Real.tan ((log w).im / 2) : ℝ) : ℂ) * I with hχ
  have hψc : Continuous ψ := by fun_prop
  have hθ : ∀ z : ℂ, -Real.pi < 2 * Real.arctan z.im ∧ 2 * Real.arctan z.im < Real.pi := fun z ↦ by
    have := Real.arctan_mem_Ioo z.im
    constructor <;> linarith [this.1, this.2]
  have hlog : ∀ z, log (ψ z) = ↑z.re + ((2 * Real.arctan z.im : ℝ) : ℂ) * I := fun z ↦ by
    refine log_exp ?_ ?_ <;> simp [(hθ z).1, (hθ z).2.le]
  have hleft : ∀ z, χ (ψ z) = z := fun z ↦ by
    apply Complex.ext <;> simp [χ, hlog, Real.tan_arctan, -ofReal_tan]
  have hmem : ∀ z, ψ z ∈ slitPlane := fun z ↦ by
    refine mem_slitPlane_iff_arg.mpr ⟨?_, exp_ne_zero _⟩
    rw [← log_im, hlog]
    simpa using (hθ z).2.ne
  have hright : ∀ w ∈ slitPlane, ψ (χ w) = w := fun w hw ↦ by
    have h1 := neg_pi_lt_arg w
    have h2 : w.arg < Real.pi := lt_of_le_of_ne (arg_le_pi w) (mem_slitPlane_iff_arg.mp hw).1
    have h3 : Real.arctan (Real.tan (w.arg / 2)) = w.arg / 2 :=
      Real.arctan_tan (by linarith) (by linarith)
    have h4 : (χ w).im = Real.tan (w.arg / 2) := by simp [χ, log_im, -ofReal_tan]
    have h5 : (χ w).re = (log w).re := by simp [χ, -ofReal_tan]
    simp only [ψ, h4, h5, h3]
    rw [show 2 * (w.arg / 2) = (log w).im by rw [log_im]; ring, re_add_im,
      exp_log (slitPlane_ne_zero hw)]
  have hsub : ψ ⁻¹' C ⊆ χ '' C := fun z hz ↦ ⟨ψ z, hz, hleft z⟩
  have hcount : _root_.Set.Countable (ψ ⁻¹' C) := (hC.image χ).mono hsub
  have hconn : IsConnected (ψ ⁻¹' C)ᶜ :=
    Set.Countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) hcount
  have himg : ψ '' (ψ ⁻¹' C)ᶜ = slitPlane \ C := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hmem z, hz⟩
    · rintro ⟨hw, hwC⟩
      refine ⟨χ w, ?_, hright w hw⟩
      simpa [Set.mem_compl_iff, Set.mem_preimage, hright w hw] using hwC
  rw [← himg]
  exact hconn.isPreconnected.image ψ hψc.continuousOn

end QSeries.Analytic
