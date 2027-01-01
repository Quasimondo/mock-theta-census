module

public import MockTheta.N65DP199a
public import MockTheta.N65DP199c
import Mathlib.Tactic

/-!
# v192 Lemma P199, whole

Combines (a) for general contours (`n65d_p199_a_gen`), (b) and (c) for `j = 0` (`n60_lemmaP199`),
and (c) for every `j`: the relation with `I_{j+1/2}`, `K_{j+1/2}` (`n65d_p199_cK`) and the bound
`O(e^{−√(Vn)})` at `A₁` (`n65d_p199_cO`).
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory QSeries.Analytic MockTheta.N60
open MockTheta.V210
open scoped Interval

noncomputable section

namespace MockTheta.N65

/-- **Lemma P199.** (a) For `A ∈ ℂ`, `n > 0`: `(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)`
for `H` = ray `Im τ = −a` from `−∞` to `x₁ − ia`, a path `z` in the slit plane to `x₂ + ib`
and the ray `Im τ = b` back to `−∞`. (b) `t_n/(2π)·∫_0^λ e^{A₁/τ+nτ}τ^{j−1/2}dσ` at
`τ = t_n(1 + iσ)` is `𝔅^{½}_j(A₁, n) + O(e^{0.7422√(Vn)})`. (c) `𝔅^{½}_0(A, n) =
cosh(2√(An))/√(πn)`; for `A ≠ 0`, `𝔅^{½}_j − (A/n)^{(2j+1)/4}I_{j+1/2}(2√(An)) =
(2/π)(−1)^j(A/n)^{(2j+1)/4}K_{j+1/2}(2√(An))`, and this is `O(e^{−√(Vn)})` at `A = A₁`.

Scope: in (a) the middle path is continuous on its parameter interval, differentiable off a
countable set, in the slit plane `ℂ ∖ (−∞, 0]`, with convergent integral, and the contour ends
in horizontal rays (any admissible contour can be deformed to this shape; the general
deformation is not formalised); `n > 0` real (the text has `n ≥ 1`). `I_ν` is defined by its
series (DLMF 10.25.2) and `K_ν = (π/2)(I_{−ν} − I_ν)/sin(νπ)` (DLMF 10.27.4), Mathlib having
no Bessel functions; the relation in (c) needs `A ≠ 0` (implicit in the text). The bound in (c)
is uniform in real `n ≥ 1`. In (b) `n ∈ ℕ`, the segment parametrised by `σ ∈ [0, λ]`.
[formalises: v192 Lemma P199 (a for contours with horizontal end rays, b and c)] -/
theorem n65d_lemmaP199 :
    (∀ (A : ℂ) {n a b x₁ x₂ s₀ s₁ : ℝ}, 0 < n → 0 < a → 0 < b → ∀ (j : ℕ) {z z' : ℝ → ℂ},
      ContinuousOn z [[s₀, s₁]] → ∀ {C : Set ℝ}, C.Countable →
      (∀ s ∈ Ioo (min s₀ s₁) (max s₀ s₁) \ C, HasDerivAt z (z' s) s) →
      (∀ s ∈ [[s₀, s₁]], z s ∈ slitPlane) → z s₀ = x₁ - a * I → z s₁ = x₂ + b * I →
      IntervalIntegrable (fun s ↦ n60d_g A n j (z s) * z' s) volume s₀ s₁ →
      (2 * π * I)⁻¹ * ((∫ x in Iic x₁, n60d_g A n j (x - a * I)) +
        (∫ s in s₀..s₁, n60d_g A n j (z s) * z' s) - ∫ x in Iic x₂, n60d_g A n j (x + b * I)) =
        n60d_B A n j) ∧
    (∀ j : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖((tn Vcl n / (2 * π) : ℝ) : ℂ) *
          (∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((tn Vcl n : ℂ) * (1 + σ * I))) -
        n60d_B AV n j‖ ≤ C * Real.exp (0.7422 * √(Vcl * n))) ∧
    (∀ (A : ℂ) {n : ℝ}, 0 < n →
      n60d_B A n 0 = Complex.cosh (2 * (A * n) ^ (1 / 2 : ℂ)) / ((√(π * n) : ℝ) : ℂ)) ∧
    (∀ {A : ℂ}, A ≠ 0 → ∀ {n : ℝ}, 0 < n → ∀ j : ℕ,
      n60d_B A n j - (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselI ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ)) =
        2 / π * (-1) ^ j * (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselK ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ))) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
      ‖2 / π * (-1) ^ j * (AV / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselK ((j : ℂ) + 1 / 2) (2 * (AV * n) ^ (1 / 2 : ℂ))‖ ≤
        C * Real.exp (-√(Vcl * n))) :=
  ⟨fun A _ _ _ _ _ _ _ hn ha hb j _ _ hzc _ hC hz hzs h0 h1 hi ↦
      n65d_p199_a_gen A hn ha hb j hzc hC hz hzs h0 h1 hi,
    n60_lemmaP199.2.1, n60_lemmaP199.2.2, fun hA _ hn j ↦ n65d_p199_cK hA hn j, n65d_p199_cO⟩

end MockTheta.N65
