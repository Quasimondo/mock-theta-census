module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Reflected holomorphic functions of two variables, and inverses of holomorphic matrices

* `differentiableAt_conj_conj_prod`: if `g : ℂ × ℂ → ℂ` is holomorphic at `(conj a, conj x)`,
  then `(a, x) ↦ conj g(conj a, conj x)` is holomorphic at `(a, x)` (the two-variable form of
  Mathlib's `DifferentiableAt.conj_conj`);
* `differentiableOn_conj_conj_prod`: the same on open sets;
* `differentiableOn_inv_fin_three`: the entries of `M(p)⁻¹` are holomorphic where those of the
  `3 × 3` matrix `M(p)` are and `det M(p) ≠ 0`.
-/

@[expose] public section

open Complex ComplexConjugate Asymptotics Filter Topology

noncomputable section

namespace QSeries.Analytic

/-- The reflection `(a, x) ↦ (conj a, conj x)`. -/
def conjPair (q : ℂ × ℂ) : ℂ × ℂ := (conj q.1, conj q.2)

lemma conjPair_add (p q : ℂ × ℂ) : conjPair (p + q) = conjPair p + conjPair q := by
  simp [conjPair]

lemma norm_conjPair (q : ℂ × ℂ) : ‖conjPair q‖ = ‖q‖ := by
  simp [conjPair, Prod.norm_def]

lemma continuous_conjPair : Continuous conjPair := by
  unfold conjPair; fun_prop

/-- The derivative of the reflected function. -/
def conjCLM (L : ℂ × ℂ →L[ℂ] ℂ) : ℂ × ℂ →L[ℂ] ℂ where
  toFun v := conj (L (conjPair v))
  map_add' u v := by simp [conjPair_add]
  map_smul' c v := by
    have : conjPair (c • v) = conj c • conjPair v := by simp [conjPair]
    simp [this]
  cont := Complex.continuous_conj.comp (L.continuous.comp continuous_conjPair)

/-- **`conj ∘ g ∘ conj` in two variables.** -/
lemma differentiableAt_conj_conj_prod {g : ℂ × ℂ → ℂ} {p : ℂ × ℂ}
    (hg : DifferentiableAt ℂ g (conjPair p)) :
    DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ conj (g (conjPair q))) p := by
  obtain ⟨L, hL⟩ := hg
  refine ⟨conjCLM L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hL ⊢
  have ht : Tendsto conjPair (𝓝 0) (𝓝 0) := by
    have h := continuous_conjPair.tendsto (0 : ℂ × ℂ)
    rwa [show conjPair 0 = 0 by simp [conjPair]] at h
  have H := (hL.comp_tendsto ht).norm_norm
  refine isLittleO_norm_norm.1 ?_
  convert H using 2 with h h
  · simp only [Function.comp_apply, conjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, conjPair_add]
    rw [← norm_conj]; simp
  · simp [norm_conjPair]

/-- `conj ∘ g ∘ conj` in two variables, on open sets. -/
lemma differentiableOn_conj_conj_prod {g : ℂ × ℂ → ℂ} {s : Set (ℂ × ℂ)} (hs : IsOpen s)
    (hg : DifferentiableOn ℂ g s) :
    DifferentiableOn ℂ (fun q : ℂ × ℂ ↦ conj (g (conjPair q))) (conjPair ⁻¹' s) := fun _ hp ↦
  (differentiableAt_conj_conj_prod (hg.differentiableAt (hs.mem_nhds hp))).differentiableWithinAt

/-- **The inverse of a holomorphic `3 × 3` matrix** is holomorphic where its determinant does not
vanish. -/
lemma differentiableOn_inv_fin_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix (Fin 3) (Fin 3) ℂ} {s : Set E}
    (hM : ∀ i j, DifferentiableOn ℂ (fun p ↦ M p i j) s) (hdet : ∀ p ∈ s, (M p).det ≠ 0)
    (i j : Fin 3) : DifferentiableOn ℂ (fun p ↦ (M p)⁻¹ i j) s := by
  have hd : DifferentiableOn ℂ (fun p ↦ (M p).det) s := by
    simp only [Matrix.det_fin_three]
    have := hM; fun_prop (disch := assumption)
  have hi : DifferentiableOn ℂ (fun p ↦ ((M p).det)⁻¹) s := hd.inv hdet
  have e : ∀ p, (M p)⁻¹ i j = ((M p).det)⁻¹ * (M p).adjugate i j := fun p ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [e]
  refine hi.mul ?_
  have h00 := hM 0 0; have h01 := hM 0 1; have h02 := hM 0 2
  have h10 := hM 1 0; have h11 := hM 1 1; have h12 := hM 1 2
  have h20 := hM 2 0; have h21 := hM 2 1; have h22 := hM 2 2
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three] <;>
    fun_prop (disch := assumption)

end QSeries.Analytic
