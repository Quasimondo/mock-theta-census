module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Borel summation: definitions

The basic objects of Borel summation of a power series `Σ aₖzᵏ`:

* `borelTransform a ζ = Σ aₖζᵏ/k!`, the Borel transform of a coefficient sequence `a`;
* `laplace g s = ∫₀^∞ e^{−st} g(t) dt`, the Laplace transform of `g : ℝ → ℂ`;
* `laplaceRay θ B z = ∫₀^{∞e^{iθ}} e^{−ζ/z} B(ζ) dζ = ∫₀^∞ e^{−e^{iθ}t/z} B(e^{iθ}t) e^{iθ} dt`,
  the Laplace transform of `B : ℂ → ℂ` along the ray `e^{iθ}[0, ∞)`;
* `borelSum θ B z = (1/z)·laplaceRay θ B z`, the Borel sum in direction `θ`;
* `borelDisc R = C_R = {z : Re(1/z) > 1/R}`, the open disc of diameter `R` tangent to the
  imaginary axis at `0` (`0 ∉ C_R`, since `0⁻¹ = 0` in Lean);
* `borelStrip ρ = {ζ : dist(ζ, [0, ∞)) < ρ}`, the `ρ`-neighbourhood of the half-line `[0, ∞)`.
-/

@[expose] public section

open Complex Set MeasureTheory

noncomputable section

namespace QSeries.Borel

/-- The **Borel transform** `Σ aₖζᵏ/k!` of a coefficient sequence `a`. -/
def borelTransform (a : ℕ → ℂ) (ζ : ℂ) : ℂ :=
  ∑' k : ℕ, a k * ζ ^ k / (k.factorial : ℂ)

/-- The **Laplace transform** `∫₀^∞ e^{−st} g(t) dt`. -/
def laplace (g : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(s * t)) * g t

/-- The Laplace transform of `B` along the ray `e^{iθ}[0, ∞)`:
`∫₀^∞ e^{−e^{iθ}t/z} B(e^{iθ}t) e^{iθ} dt`. -/
def laplaceRay (θ : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(cexp (θ * I) * t / z)) * B (cexp (θ * I) * t) * cexp (θ * I)

/-- The **Borel sum** in direction `θ`: `(1/z)·∫₀^{∞e^{iθ}} e^{−ξ/z} B(ξ) dξ`. -/
def borelSum (θ : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  z⁻¹ * laplaceRay θ B z

/-- The disc `C_R = {z : Re(1/z) > 1/R}`. -/
def borelDisc (R : ℝ) : Set ℂ :=
  {z : ℂ | 1 / R < (z⁻¹).re}

/-- The strip `{ζ : dist(ζ, [0, ∞)) < ρ}` around the half-line `[0, ∞)`. -/
def borelStrip (ρ : ℝ) : Set ℂ :=
  {ζ : ℂ | ∃ t : ℝ, 0 ≤ t ∧ ‖ζ - t‖ < ρ}

lemma laplaceRay_zero (B : ℂ → ℂ) (z : ℂ) :
    laplaceRay 0 B z = ∫ t in Ioi (0 : ℝ), cexp (-(t / z)) * B t := by
  simp [laplaceRay]

lemma laplaceRay_eq_laplace (θ : ℝ) (B : ℂ → ℂ) (z : ℂ) :
    laplaceRay θ B z =
      cexp (θ * I) * laplace (fun t => B (cexp (θ * I) * t)) (cexp (θ * I) / z) := by
  rw [laplaceRay, laplace, ← integral_const_mul]
  congr 1; ext t
  rw [mul_div_right_comm]; ring

lemma isOpen_borelStrip (ρ : ℝ) : IsOpen (borelStrip ρ) := by
  have : borelStrip ρ = ⋃ t ∈ Ici (0 : ℝ), Metric.ball (t : ℂ) ρ := by
    ext ζ; simp [borelStrip, dist_eq_norm]
  rw [this]; exact isOpen_biUnion fun _ _ => Metric.isOpen_ball

lemma mem_borelDisc_iff {R : ℝ} {z : ℂ} : z ∈ borelDisc R ↔ 1 / R < (z⁻¹).re := Iff.rfl

end QSeries.Borel
