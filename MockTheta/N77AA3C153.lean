module

public import MockTheta.N77AA3C153a
public import MockTheta.N77AA3C153b
import Mathlib.Tactic

/-!
# v284 Corollary 153, (a) and (b)
-/

@[expose] public section

open Complex Finset Set
open scoped Real ContDiff

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.Z8 MockTheta.Z10 MockTheta.N9 MockTheta.N44 MockTheta.Z2

/-- **Corollary 153** of v284: (a) `n77_aa3_C153a` and (b) `n77_aa3_C153b`.

Scope: as in `n77_aa3_C153a` and `n77_aa3_C153b`.
[formalises: v284 Corollary 153] -/
theorem n77_aa3_C153 :
    (∀ {m : ℕ}, Odd m → ∀ {ζ : ℂ}, IsPrimitiveRoot ζ m → ∀ {α : ℝ}, -(1 / 2) < α → α ≤ 1 / 2 →
      z10_a0 < |α| → ∀ {z : ℂ}, ‖z‖ = 1 → z ^ m = cexp (2 * π * I * α) →
      (∃ t₀ : ℝ, 0 < t₀ ∧
        ContDiffOn ℝ ∞ (fun t : ℝ ↦ n9_f1z z (ζ * cexp (-(t : ℂ)))) (Icc 0 t₀) ∧
        ∀ k : ℕ, ∀ t ∈ Icc 0 t₀, Summable (fun n ↦ ‖iteratedDeriv k (n77_aa3_U z ζ n) (t : ℂ)‖) ∧
          iteratedDerivWithin k (fun t : ℝ ↦ n9_f1z z (ζ * cexp (-(t : ℂ)))) (Icc 0 t₀) t =
            ∑' n, iteratedDeriv k (n77_aa3_U z ζ n) (t : ℂ)) ∧
      n44_Phi |α| < 0 ∧
      (∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz z (ζ * cexp (-(t : ℂ))) + 1 / (2 * z) * n9_f1z z (ζ * cexp (-(t : ℂ)))‖ ≤
          C / √t * Real.exp (n44_Phi |α| / ((m : ℝ) ^ 2 * t))) ∧
      ∀ K : ℕ, ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ‖Fz z (ζ * cexp (-(t : ℂ))) - -(1 / (2 * z)) *
          ∑ k ∈ range K, ((k.factorial : ℝ)⁻¹ * t ^ k) • n77_aa3_f1D z ζ k‖ ≤ C * t ^ K) ∧
    (zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
        (cexp (-(2 * π * I / 9))) 0 = 0 ∧
      zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
        (cexp (2 * π * I / 9)) 0 = -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ∧
      -n77_aa1_om ^ 5 + n77_aa1_om ^ 3 - n77_aa1_om ^ 2 + 1 ≠ 0 ∧
      zf_g 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (2 * π * I / 9)) *
        zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
          (cexp (2 * π * I / 9)) 0 ≠ 0 ∧
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
        ‖Fz (cexp (π * I / 3)) (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ))) +
          1 / (2 * cexp (π * I / 3)) * n9_f1z (cexp (π * I / 3))
            (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ)))‖ =
          √(2 * π / (9 * t * √3)) *
            ‖zf_g 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (2 * π * I / 9)) *
              zf_Wc 3 (cexp (2 * π * I * ((1 : ℕ) / (3 : ℕ) : ℂ))) (cexp (π * I / 3))
                (cexp (2 * π * I / 9)) 0‖ * Real.exp (-(π ^ 2 / (27 * t))) * (1 + δ)) ∧
    (zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
        (cexp (2 * π * I / 9)) 0 = 0 ∧
      zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
        (cexp (-(2 * π * I / 9))) 0 = -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 ∧
      -n77_aa1_om ^ 13 + n77_aa1_om ^ 15 - n77_aa1_om ^ 16 + 1 ≠ 0 ∧
      zf_g 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(2 * π * I / 9))) *
        zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
          (cexp (-(2 * π * I / 9))) 0 ≠ 0 ∧
      ∃ C t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ → ∃ δ : ℝ, |δ| ≤ C * t ∧
        ‖Fz (cexp (-(π * I / 3)))
            (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ))) +
          1 / (2 * cexp (-(π * I / 3))) * n9_f1z (cexp (-(π * I / 3)))
            (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ)) * cexp (-(t : ℂ)))‖ =
          √(2 * π / (9 * t * √3)) *
            ‖zf_g 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(2 * π * I / 9))) *
              zf_Wc 3 (cexp (2 * π * I * ((2 : ℕ) / (3 : ℕ) : ℂ))) (cexp (-(π * I / 3)))
                (cexp (-(2 * π * I / 9))) 0‖ * Real.exp (-(π ^ 2 / (27 * t))) * (1 + δ)) :=
  ⟨fun hodd _ hζ _ hα1 hα2 ha0 _ hz hzm ↦ n77_aa3_C153a hodd hζ hα1 hα2 ha0 hz hzm, n77_aa3_C153b⟩

end MockTheta.N77
