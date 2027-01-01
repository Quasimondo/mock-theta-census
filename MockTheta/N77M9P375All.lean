module

public import MockTheta.N77M9P375U
public import MockTheta.N77M9G
import Mathlib.Tactic

/-!
# v276 Lemma P375 (whole)

`n77_m9_lemP375` combines part (1) (`n77_m9_ulemP375_oneW`, every `x` in the cut plane) and
part (2) (`n77_m9_lemmaG`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N43 MockTheta.N62 MockTheta.N69

/-- **v276 Lemma P375**: (1) the shift identity
`e^{t/8}∫_Γ H_a = Σ_{n<N}(−z^{−n−1})τₙ(t) + z^{−N}·e^{t/8}∫_Γ H_a·D_N` (and the same for `H̃_a`)
for every `x` in the cut plane, real `a`, admissible contour and `N` with
`(N − ½)|t|cos γ < π cos α`; (2) `|g(e^{−ω})| ≤ ½·e^{L(d)|ω|}` when the segment `[0, ω]` keeps
distance `≥ d ∈ (0, 1]` from the poles `iπ(2m + 1)`.

Scope: as in `n77_m9_ulemP375_oneW` and `n77_m9_lemmaG`.
[formalises: v276 Lemma P375] -/
theorem n77_m9_lemP375 :
    (∀ {x : ℂ} {δ : ℝ}, x ∈ slitPlane → 0 < δ → δ < π / 2 - |arg x / 2| → ∀ {N : ℕ},
      n69_a_cond x δ N → ∀ a : ℝ,
      (cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) * n62_s_eg x δ =
        ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
          (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
            ∫ r : ℝ, n77_m9_H x a (r * n62_s_eg x δ) *
              n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ) ∧
      (cexp (n62_s_t x / 8) * ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) * n62_s_eg x δ =
        ∑ n ∈ Finset.range N, -(cexp (2 * π * I * a))⁻¹ ^ (n + 1) * n43_tau n (n62_s_t x) +
          (cexp (2 * π * I * a))⁻¹ ^ N * cexp (n62_s_t x / 8) *
            ∫ r : ℝ, n77_m9_Ht x a (r * n62_s_eg x δ) *
              n43_D (n62_s_t x) (I * n62_s_t x * (r * n62_s_eg x δ)) N * n62_s_eg x δ)) ∧
    (∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ {ω : ℂ},
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ m : ℤ, d ≤ ‖s * ω - I * π * (2 * m + 1)‖) →
      ‖n43_g (cexp (-ω))‖ ≤ 1 / 2 * Real.exp (n77_m9_L d * ‖ω‖)) :=
  ⟨fun hx hδ hδ' _ hN a ↦ n77_m9_ulemP375_oneW hx hδ hδ' hN a,
    fun hd0 hd1 _ h ↦ n77_m9_lemmaG hd0 hd1 h⟩

end MockTheta.N77
