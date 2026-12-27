module

public import QSeries.Borel.Defs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Schwarz reflection of Borel sums

For `B : ℂ → ℂ` let `B^*(ξ) = conj(B(conj ξ))`. Then the Borel sum of `B^*` in the direction `−θ`
at `z` is the conjugate of the Borel sum of `B` in the direction `θ` at `conj z`
(`borelSum_conj`); the disc `C_R` and the strips around the rotated half-lines are mapped to each
other by conjugation (`conj_mem_rot_borelDisc`, `conj_mem_rot_borelStrip`), and `B^*` is
holomorphic on the reflected strip (`differentiableOn_conj_rot_strip`). With real coefficients the
Borel transform `Σ cₖξᵏ/k!` is its own reflection near `0` (`hasSum_conj_borel`).
-/

@[expose] public section

open Complex Set MeasureTheory Metric
open scoped ComplexConjugate

noncomputable section

namespace QSeries.Borel

/-- The reflection `ξ ↦ conj(B(conj ξ))`. -/
def borelConj (B : ℂ → ℂ) (ξ : ℂ) : ℂ := conj (B (conj ξ))

lemma conj_exp_mul_I (θ : ℝ) : conj (cexp (θ * I)) = cexp (((-θ : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring_nf

/-- **Schwarz reflection of the Borel sum**: `𝒮_{−θ}[B^*](z) = conj(𝒮_θ[B](conj z))`. -/
theorem borelSum_conj (θ : ℝ) (B : ℂ → ℂ) (z : ℂ) :
    borelSum (-θ) (borelConj B) z = conj (borelSum θ B (conj z)) := by
  unfold borelSum laplaceRay borelConj
  rw [map_mul, map_inv₀, Complex.conj_conj, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_conj, ← Complex.exp_conj,
    Complex.conj_I, mul_neg]
  push_cast
  ring_nf

lemma conj_mem_borelStrip_iff {ρ : ℝ} {ζ : ℂ} : conj ζ ∈ borelStrip ρ ↔ ζ ∈ borelStrip ρ := by
  have h : ∀ ζ : ℂ, ζ ∈ borelStrip ρ → conj ζ ∈ borelStrip ρ := by
    rintro ζ ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [show conj ζ - (t : ℂ) = conj (ζ - t) by simp, Complex.norm_conj]; exact h
  exact ⟨fun hc ↦ by simpa using h _ hc, h ζ⟩

lemma conj_mem_borelDisc_iff {R : ℝ} {z : ℂ} : conj z ∈ borelDisc R ↔ z ∈ borelDisc R := by
  simp only [mem_borelDisc_iff, ← map_inv₀, Complex.conj_re]

lemma conj_rot (θ : ℝ) (ζ : ℂ) :
    cexp (-(((-θ : ℝ) : ℂ) * I)) * conj ζ = conj (cexp (-(θ * I)) * ζ) := by
  rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf

/-- `e^{iθ}conj ζ` lies in the strip iff `e^{−iθ}ζ` does. -/
lemma conj_mem_rot_borelStrip {θ ρ : ℝ} {ζ : ℂ} :
    cexp (-(((-θ : ℝ) : ℂ) * I)) * conj ζ ∈ borelStrip ρ ↔ cexp (-(θ * I)) * ζ ∈ borelStrip ρ := by
  rw [conj_rot, conj_mem_borelStrip_iff]

/-- `e^{iθ}conj z ∈ C_R` iff `e^{−iθ}z ∈ C_R`. -/
lemma conj_mem_rot_borelDisc {θ R : ℝ} {z : ℂ} :
    cexp (-(((-θ : ℝ) : ℂ) * I)) * conj z ∈ borelDisc R ↔ cexp (-(θ * I)) * z ∈ borelDisc R := by
  rw [conj_rot, conj_mem_borelDisc_iff]

/-- The reflection of a function holomorphic on `U` is holomorphic on `conj U`. -/
lemma differentiableOn_borelConj {B : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hB : DifferentiableOn ℂ B U) : DifferentiableOn ℂ (borelConj B) {ξ | conj ξ ∈ U} := by
  intro ξ hξ
  have h := ((hB _ hξ).differentiableAt (hU.mem_nhds hξ)).conj_conj
  rw [Complex.conj_conj] at h
  exact h.differentiableWithinAt

/-- With real coefficients, `Σ cₖξᵏ/k! = B(ξ)` on a disc gives the same for `B^*`. -/
lemma hasSum_conj_borel {c : ℕ → ℂ} (hc : ∀ k, conj (c k) = c k) {B : ℂ → ℂ} {ρ : ℝ}
    (hB : ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ c k * ξ ^ k / (k.factorial : ℂ)) (B ξ)) :
    ∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ c k * ξ ^ k / (k.factorial : ℂ)) (borelConj B ξ) := by
  intro ξ hξ
  have h := (hB (conj ξ) (by simpa [mem_ball_zero_iff] using hξ)).mapL
    Complex.conjCLE.toContinuousLinearMap
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_div₀, map_mul, map_pow,
    Complex.conj_conj, map_natCast, hc] at h
  exact h

end QSeries.Borel
