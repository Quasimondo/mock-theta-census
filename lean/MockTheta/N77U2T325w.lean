module

public import MockTheta.N77U2T325
public import MockTheta.N77U2T325b
import Mathlib.Tactic

/-!
# v282 Theorem 325 (whole)

`n77_u2_theorem325`: parts (1) (`n77_u2_theorem325_1`) and (2) (`n77_u2_theorem325_2`).
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 MockTheta.N46 MockTheta.N53 MockTheta.V189 QSeries.Modular

/-- **v282 Theorem 325.** (1) For `a ∈ (0, 1)`, `10° ≤ ε < 90°`: the ray asymptotics and growth
law of `𝓑(e^{2πia}; e^{2πix})` on `arg x = ε` and (with `1 − a`) on `arg x = 180° − ε`;
(2) `r_g(a, ε) ≥ min(v₃ cos ε − (π²/3) sin ε, (π²/60) sin ε) > 0` on `[½, 1) × [10°, 17°]`.

Scope: as in `n77_u2_theorem325_1` and `n77_u2_theorem325_2`.
[formalises: v282 Theorem 325] -/
theorem n77_u2_theorem325 :
    (∀ a ε : ℝ, 0 < a → a < 1 → π / 18 ≤ ε → ε < π / 2 →
        (0 < n77_p9_rg a ε →
          (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
            n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
              n77_kk_Tgrow a (n46_W a) (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
          Tendsto (fun r : ℝ ↦ 2 * π * r *
              Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
            (𝓝 (n77_p9_rg a ε))) ∧
        (0 < n77_p9_rk a ε →
          (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
            n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r)) =
              n77_mm_Tker a (n77_p9_ray ε r) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
          Tendsto (fun r : ℝ ↦ 2 * π * r *
              Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖) (𝓝[>] 0)
            (𝓝 (n77_p9_rk a ε))) ∧
        (max (n77_p9_rg a ε) (n77_p9_rk a ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
          2 * π * r * Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray ε r))‖ ≤ η) ∧
        (0 < n77_p9_rg (1 - a) ε →
          (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
            n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
              conj (n77_kk_Tgrow (1 - a) (n46_W (1 - a)) (n77_p9_ray ε r)) * (1 + η) ∧
              ‖η‖ ≤ C * r) ∧
          Tendsto (fun r : ℝ ↦ 2 * π * r *
              Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖) (𝓝[>] 0)
            (𝓝 (n77_p9_rg (1 - a) ε))) ∧
        (0 < n77_p9_rk (1 - a) ε →
          (∃ C x₀ : ℝ, 0 < x₀ ∧ ∀ r, 0 < r → r ≤ x₀ → ∃ η : ℂ,
            n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r)) =
              conj (n77_mm_Tker (1 - a) (n77_p9_ray ε r)) * (1 + η) ∧ ‖η‖ ≤ C * r) ∧
          Tendsto (fun r : ℝ ↦ 2 * π * r *
              Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖) (𝓝[>] 0)
            (𝓝 (n77_p9_rk (1 - a) ε))) ∧
        (max (n77_p9_rg (1 - a) ε) (n77_p9_rk (1 - a) ε) ≤ 0 → ∀ η > 0, ∀ᶠ r in 𝓝[>] 0,
          2 * π * r *
            Real.log ‖n77_u1_BB (cexp (2 * π * I * a)) (qOf (n77_p9_ray (π - ε) r))‖ ≤ η)) ∧
    (∀ a ε : ℝ, 1 / 2 ≤ a → a < 1 → π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε) ≤
        n77_p9_rg a ε ∧
      0 < min (Cl2 (π / 3) * Real.cos ε - π ^ 2 / 3 * Real.sin ε) (π ^ 2 / 60 * Real.sin ε)) ∧
    (∀ a ε : ℝ, 0 < a → a ≤ 1 / 2 → π / 18 ≤ ε → ε ≤ 17 * π / 180 →
      0 < n77_p9_rg (1 - a) ε) :=
  ⟨fun _ _ h0 h1 h2 h3 ↦ n77_u2_theorem325_1 h0 h1 h2 h3, n77_u2_theorem325_2⟩

end MockTheta.N77
