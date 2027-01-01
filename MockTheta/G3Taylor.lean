module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Uniform second-order Taylor bounds

For `f` of class `C²` near `x₀` (between real normed spaces): on a small ball,
`‖f x − f y − Df(y)(x − y)‖ ≤ K‖x − y‖²` and `‖Df(x) − Df(y)‖ ≤ K‖x − y‖`.
-/

@[expose] public section

open Filter Topology

namespace MockTheta.G3

@[fun_prop] lemma g3_contDiff_ofReal {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem g3_taylor2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ 2 f x₀) :
    ∃ K δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ Metric.ball x₀ δ,
      ‖f x - f y - fderiv ℝ f y (x - y)‖ ≤ K * ‖x - y‖ ^ 2 ∧
        ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x₀ := hf.fderiv_right (by norm_num)
  obtain ⟨K, U, hU, hL⟩ := h1.exists_lipschitzOnWith
  have hd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hU hd)
  refine ⟨K, δ, hδ, fun x hx y hy ↦ ?_⟩
  have hseg : segment ℝ y x ⊆ Metric.ball x₀ δ := (convex_ball x₀ δ).segment_subset hy hx
  have hLip : ∀ z ∈ Metric.ball x₀ δ, ∀ w ∈ Metric.ball x₀ δ,
      ‖fderiv ℝ f z - fderiv ℝ f w‖ ≤ K * ‖z - w‖ := fun z hz w hw ↦ by
    have := hL.dist_le_mul z (hball hz).1 w (hball hw).1
    rwa [dist_eq_norm, dist_eq_norm] at this
  refine ⟨?_, hLip x hx y hy⟩
  set g : E → F := fun z ↦ f z - fderiv ℝ f y (z - y)
  have hg : ∀ z ∈ segment ℝ y x,
      HasFDerivWithinAt g (fderiv ℝ f z - fderiv ℝ f y) (segment ℝ y x) z := fun z hz ↦ by
    have hdz := (hball (hseg hz)).2
    have := hdz.hasFDerivAt.sub ((fderiv ℝ f y).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const y))
    have h2 : HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f y) z := by
      convert this using 1
      · funext v; simp [g, map_sub]
      · ext v; simp
    exact h2.hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ K * ‖x - y‖ := fun z hz ↦ by
    refine (hLip z (hseg hz) y hy).trans ?_
    gcongr
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rw [show a • y + b • x - y = b • (x - y) by
      rw [show a = 1 - b by linarith]; simp [sub_smul, smul_sub]; abel, norm_smul,
      Real.norm_of_nonneg hb]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have := (convex_segment y x).norm_image_sub_le_of_norm_hasFDerivWithin_le hg hbd
    (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
  simp only [g, sub_self, map_zero, sub_zero] at this
  calc _ = ‖f x - (fderiv ℝ f y) (x - y) - f y‖ := by congr 1; abel
    _ ≤ _ := this
    _ = _ := by ring

end MockTheta.G3
