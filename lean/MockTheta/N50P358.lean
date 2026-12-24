module

public import MockTheta.N45P358
public import MockTheta.N21Z
import Mathlib.Tactic

/-!
# v264 Lemma P358: the strip form of Theorem Z at an angle

For `Im x > 0`, `ε = arg x`, `|x| ≤ sin ε`, `0 < a < 1`, `p = e^{−πi/x}`,
`T = e^{πi(2a−1)/x} = p·e^{2πia/x}`: the strip form of Theorem Z (`N21.n21_thmZ`) with
`𝒲(T; p) = 1 + δ₁`, `𝒲(p²T; p) = 1 + δ₂` reads
`F(z; q) = iPe^{−πia}[J(a/b) − I((a−1)/b)(1 + δ₁) + pT·I(a/b)(1 + δ₂)]`, where
`|δ_j| ≤ 2e^{−π sin ε/|x|}` (`N45.n45_lemmaP358`) and `|pT| = e^{−2π(1−a) sin ε/|x|}`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.Z9 MockTheta.N21 QSeries.Modular

lemma n50_P358_T {x : ℂ} (a : ℝ) (hx0 : x ≠ 0) :
    n21_p x * cexp (2 * π * I * a / x) = cexp (π * I * (2 * a - 1) / x) := by
  rw [n21_p_eq, ← Complex.exp_add]; congr 1; field_simp; ring

/-- [formalises: v264 Lemma P358]

`|p| = e^{−π sin ε/|x|} ≤ e^{−π}`, `|T||p|² = e^{−π(3−2a) sin ε/|x|}`,
`|𝒲(T; p) − 1| ≤ 2|T||p|² ≤ 2e^{−π sin ε/|x|}`, `|𝒲(p²T; p) − 1| ≤ 2|T||p|⁴`, and hence
`F(z; q) = iPe^{−πia}[J(a/b) − I((a−1)/b)(1 + δ₁) + pT·I(a/b)(1 + δ₂)]` with
`|δ_j| ≤ 2e^{−π sin ε/|x|}` and `|pT| = e^{−2π(1−a) sin ε/|x|}`.

Scope: `F = n21_F (qOf x)`, `z = e^{2πia}`, `P = n21_P x`, `I = n21_I x δ`, `J = n21_J x δ` for any
`0 < δ < π/2 − arg b` (as in `N21.n21_thmZ`), `p = n21_p x`, `𝒲 = n21_W`; `δ₁ = 𝒲(T; p) − 1`,
`δ₂ = 𝒲(p²T; p) − 1`. The first five clauses are `N45.n45_lemmaP358`. -/
theorem n50_lemmaP358 {x : ℂ} {a δ : ℝ} (hx : 0 < x.im) (ha0 : 0 < a) (ha1 : a < 1)
    (hsmall : ‖x‖ ≤ Real.sin (arg x)) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) :
    (‖n21_p x‖ = Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
    Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ Real.exp (-π) ∧
    ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      Real.exp (-(π * (3 - 2 * a) * Real.sin (arg x) / ‖x‖)) ∧
    ‖n21_W (n21_p x) (cexp (π * I * (2 * a - 1) / x)) - 1‖ ≤
      2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) ∧
    2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) ≤
      2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
    ‖n21_W (n21_p x) (n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)) - 1‖ ≤
      2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 4)) ∧
    ∃ δ₁ δ₂ : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) = I * n21_P x * cexp (-(π * I * a)) *
        (n21_J x δ (a / z9_b x) - n21_I x δ ((a - 1) / z9_b x) * (1 + δ₁) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) * n21_I x δ (a / z9_b x) * (1 + δ₂)) ∧
      ‖δ₁‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
      ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
        Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) := by
  have h358 := N45.n45_lemmaP358 hx ha0 ha1 hsmall
  obtain ⟨hp, hpe, hTp, hW1, hW1e, hW2⟩ := id h358
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  refine ⟨h358, n21_W (n21_p x) (cexp (π * I * (2 * a - 1) / x)) - 1,
    n21_W (n21_p x) (n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)) - 1, ?_, hW1.trans hW1e,
    ?_, ?_⟩
  · have hZ := (n21_thmZ hx hδ hδ' (a : ℂ)).2.2.1
    rw [hZ, n50_P358_T a hx0]; ring
  · refine hW2.trans ((mul_le_mul_of_nonneg_left ?_ (by norm_num)).trans hW1e)
    have hp1 : ‖n21_p x‖ ≤ 1 := by rw [hp]; exact Real.exp_le_one_iff.2 (by
      have : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi (arg_nonneg_iff.2 hx.le)
        (arg_le_pi x)
      have : 0 ≤ π * Real.sin (arg x) / ‖x‖ := by positivity
      linarith)
    have : ‖n21_p x‖ ^ 4 ≤ ‖n21_p x‖ ^ 2 :=
      pow_le_pow_of_le_one (norm_nonneg _) hp1 (by norm_num)
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  · have hp0 : 0 < ‖n21_p x‖ := by rw [hp]; exact Real.exp_pos _
    rw [norm_mul]
    have e : ‖n21_p x‖ * ‖cexp (π * I * (2 * a - 1) / x)‖ =
        (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) / ‖n21_p x‖ := by
      field_simp
    rw [e, hTp, hp, ← Real.exp_sub]; congr 1; ring

end MockTheta.N50
