module

public import MockTheta.N74AC34
import Mathlib.Tactic

/-!
# Observations M42 (v164), M43 (v165), M44 (v166): the proved parts

Wrappers of Theorems 159, 160 and Corollary 34 (`n74_a_T159`, `n74_a_T160`, `n74_a_C34`).
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55 MockTheta.N57 MockTheta.N69

/-- **v165 Observation M43.** At `q = −e^{−t}`, `t → 0+`: `f₁/f₀ → −φ`, and
`(X − 2f₀ + 2f₁)/f₀ → 0` like `(6φ + 4)·t`, i.e. `(X − 2f₀ + 2f₁)/(t·f₀) → 6φ + 4`; so
`X = 2(f₀ − f₁)(1 + O(t))` and `X/f₀ → 3 + √5 = 2(1 + φ)`.

Scope: `X = d259 = n74_a_FB (-1) t 1 0`, `f₀, f₁ = n74_a_Phi (-1) t 0, 1`. The measured value
`14.0·t` at `t = 0.0025` is numerical and not formalised; `X = 2(f₀ − f₁)(1 + O(t))` is stated
through the two limits.
[formalises: v165 Observation M43] -/
theorem n74_a_M43 :
    Tendsto (fun t ↦ n74_a_Phi (-1) t 1 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
      (𝓝 (-(Real.goldenRatio : ℂ))) ∧
    Tendsto (fun t ↦ (n74_a_FB (-1) t 1 0 - 2 * n74_a_Phi (-1) t 0 + 2 * n74_a_Phi (-1) t 1) /
      (t * n74_a_Phi (-1) t 0)) (𝓝[>] 0) (𝓝 (6 * (Real.goldenRatio : ℂ) + 4)) ∧
    Tendsto (fun t ↦ n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
      (𝓝 ((3 + √5 : ℝ) : ℂ)) :=
  ⟨n74_a_T159.1, n74_a_C34.1.2, n74_a_C34.1.1⟩

/-- **v164 Observation M42, the proved part.** At `q = −e^{−t}`, `t → 0+`: `X = d259` has the
exponent `π²/60`, i.e. `t·log|X| → π²/60` (part of (c)), and `X/f₀ → 3 + √5` (d).

Scope: `X = n74_a_FB (-1) t 1 0`, `f₀ = n74_a_Phi (-1) t 0`. Not formalised: (a), (b), the power
`t^{−1/2}` and the sign in (c), and the numerical fits (all numerical in the text).
[formalises: v164 Observation M42 (c exponent and d)] -/
theorem n74_a_M42 :
    Tendsto (fun t ↦ t * Real.log ‖n74_a_FB (-1) t 1 0‖) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 60)) ∧
    Tendsto (fun t ↦ n74_a_FB (-1) t 1 0 / n74_a_Phi (-1) t 0) (𝓝[>] 0)
      (𝓝 ((3 + √5 : ℝ) : ℂ)) :=
  ⟨n74_a_C34.2.2.1 1 le_rfl 0 (by norm_num), n74_a_C34.1.1⟩

/-- **v166 Observation M44 (b).** At every root of unity `ζ` of even order `2M` (in particular at
`q = i`, `M = 2`), the expansion of Theorem 158 for `d259 = 𝔉_B(1, 0)` holds: with `q = ζe^{−t}`,
`|d259 + 2Σ_{j=1}^{J}(−q; q)_{j−1}Φ(−2j)| ≤ C t^{⌊(J+M)/(2M)⌋ − 2} e^{π²/(15(2M)²t)}`.

Scope: this is the class-B part of `n74_a_T160` at `r = 1`, `e = 0` (index `j` of the text is
`j + 1`); the exponent is the integer part `(J + M)/(2M)` (natural division), as in Theorem 160
of v168. Part (a) (radial limits of `σ_r`) is numerical in the text and not formalised.
[formalises: v166 Observation M44 (b)] -/
theorem n74_a_M44 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (J : ℕ) :
    ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖n74_a_FB ζ t 1 0 + 2 * ∑ j ∈ range J,
          qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) j *
          (ζ * cexp (-t)) ^ (((j + 1 : ℕ) : ℤ) * (1 - (1 : ℕ))) *
            n74_a_Phi ζ t ((0 : ℕ) - (j + 1 : ℕ))‖ ≤
        C * t ^ ((J + M) / (2 * M)) / t ^ 2 * Real.exp (n74_a_H M / t) :=
  (n74_a_T160 hζ hM 0 J).1 1 le_rfl

end MockTheta.N74
