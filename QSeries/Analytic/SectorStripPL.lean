module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic

/-!
# Phragmén–Lindelöf in a closed sector of any opening `< 2π`

* `sector_phragmen`: let `f` be holomorphic on the closed sector
  `{z₀ + re^{iθ} : r ≥ 0, α ≤ θ ≤ β}`, `α < β`, with `‖f‖ ≤ A·e^{B·r^c}` there for some
  `0 ≤ c < π/(β − α)`, and `‖f‖ ≤ C` on the two boundary rays. Then `‖f‖ ≤ C` on the whole
  sector. Proof: Mathlib's `PhragmenLindelof.horizontal_strip` for `w ↦ f(z₀ + e^w)` on the strip
  `α ≤ Im w ≤ β`.
-/

@[expose] public section

open Complex Set Filter Topology Asymptotics
open scoped Real

noncomputable section

namespace QSeries.Analytic

lemma cexp_eq_re_im (w : ℂ) : cexp w = ((Real.exp w.re : ℝ) : ℂ) * cexp (w.im * I) := by
  conv_lhs => rw [← Complex.re_add_im w]
  rw [Complex.exp_add, Complex.ofReal_exp]

/-- **Phragmén–Lindelöf in a sector** `{z₀ + re^{iθ} : r ≥ 0, α ≤ θ ≤ β}` with growth
`A·e^{B·r^c}`, `0 ≤ c < π/(β − α)`, and the bound `C` on the two boundary rays. -/
theorem sector_phragmen {f : ℂ → ℂ} {z₀ : ℂ} {α β c A B C : ℝ} (hαβ : α < β) (hc0 : 0 ≤ c)
    (hc : c < π / (β - α))
    (hd : ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α β, DifferentiableAt ℂ f (z₀ + r * cexp (θ * I)))
    (hgrow : ∀ r : ℝ, 0 < r → ∀ θ ∈ Icc α β,
      ‖f (z₀ + r * cexp (θ * I))‖ ≤ A * Real.exp (B * r ^ c))
    (hα : ∀ r : ℝ, 0 ≤ r → ‖f (z₀ + r * cexp (α * I))‖ ≤ C)
    (hβ : ∀ r : ℝ, 0 ≤ r → ‖f (z₀ + r * cexp (β * I))‖ ≤ C) :
    ∀ r : ℝ, 0 ≤ r → ∀ θ ∈ Icc α β, ‖f (z₀ + r * cexp (θ * I))‖ ≤ C := by
  set g : ℂ → ℂ := fun w ↦ f (z₀ + cexp w)
  have hg : ∀ w : ℂ, g w = f (z₀ + (Real.exp w.re : ℝ) * cexp (w.im * I)) := fun w ↦ by
    simp only [g, cexp_eq_re_im w]
  have hD : DifferentiableOn ℂ g (im ⁻¹' Icc α β) := fun w hw ↦ by
    have h1 := hd (Real.exp w.re) (Real.exp_pos _).le w.im hw
    rw [← cexp_eq_re_im] at h1
    exact (h1.comp w ((differentiableAt_const _).add differentiableAt_exp)).differentiableWithinAt
  have hcl : closure (im ⁻¹' Ioo α β) ⊆ im ⁻¹' Icc α β :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_im)
  have hdc : DiffContOnCl ℂ g (im ⁻¹' Ioo α β) :=
    ⟨hD.mono (preimage_mono Ioo_subset_Icc_self), hD.continuousOn.mono hcl⟩
  have hpos : 0 < π / (β - α) := div_pos Real.pi_pos (by linarith)
  have hB : ∃ c' < π / (β - α), ∃ B', g =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 (im ⁻¹' Ioo α β)]
      fun z ↦ Real.exp (B' * Real.exp (c' * |z.re|)) := by
    refine ⟨c, hc, |B|, IsBigO.of_bound |A| ?_⟩
    refine eventually_inf_principal.2 (Eventually.of_forall fun w hw ↦ ?_)
    rw [hg, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := hgrow (Real.exp w.re) (Real.exp_pos _) w.im (Ioo_subset_Icc_self hw)
    have hr : Real.exp w.re ^ c = Real.exp (c * w.re) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    rw [hr] at h1
    refine h1.trans ?_
    have h2 : B * Real.exp (c * w.re) ≤ |B| * Real.exp (c * |w.re|) :=
      mul_le_mul (le_abs_self B) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_abs_self _)
        hc0)) (Real.exp_pos _).le (abs_nonneg B)
    calc A * Real.exp (B * Real.exp (c * w.re)) ≤ |A| * Real.exp (B * Real.exp (c * w.re)) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le
      _ ≤ |A| * Real.exp (|B| * Real.exp (c * |w.re|)) := by gcongr
  have hS : ∀ w : ℂ, α ≤ w.im → w.im ≤ β → ‖g w‖ ≤ C := fun w h1 h2 ↦
    PhragmenLindelof.horizontal_strip hdc hB
      (fun z hz ↦ by rw [hg, hz]; exact hα _ (Real.exp_pos _).le)
      (fun z hz ↦ by rw [hg, hz]; exact hβ _ (Real.exp_pos _).le) h1 h2
  intro r hr θ hθ
  rcases hr.lt_or_eq with hr | hr
  · have := hS (Real.log r + θ * I) (by simpa using hθ.1) (by simpa using hθ.2)
    rw [hg] at this
    simpa [Real.exp_log hr] using this
  · rw [← hr]
    have := hα 0 le_rfl
    simpa using this

end QSeries.Analytic
