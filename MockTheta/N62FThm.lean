module

public import MockTheta.N62GMain
public import MockTheta.N62FLaw
import Mathlib.Tactic

/-!
# v19 Theorem 6 at complex `x` and v19 Theorem 8 (the forward laws)

Notation of v19: `x ≠ 0`, `b = √x` (`z9_b`), `t = −2πix`, `I(u) = n29_FI δ x u`,
`M_d(x) = (t/2π)^{1/2}·3^{−1/4}·e^{iπ/12}·b^{−1}·exp((−5π²/12 + i·Cl₂(π/3))/t)` (`n62_dM6`),
`M_g(x) = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl₂(π/3))/t)` (`n62_gM6`).

* `n62_thm6` (**v19 Theorem 6**): uniformly for `|x| → 0`, `I(1/(2b)) = M_d(1 + O(x))`,
  `I(b + 1/(2b)) = e^{−2πi/3}M_d(1 + O(x))` for `0 ≤ arg x ≤ 60°`, and `I(−1/(2b)) = M_g(1 + O(x))`,
  `I(b − 1/(2b)) = e^{2πi/3}M_g(1 + O(x))` for `0 ≤ arg x ≤ 11°` (`n62_d_thm6`, `n62_g_thm6`);
* `n62_thm8` (**v19 Theorem 8**, with `P·J` in place of the Borel sum): for `0 < arg x ≤ 10°`
  the four laws of `n62_f_law_at` hold with `|eⱼ| ≤ C|x|`.
-/

@[expose] public section

open Complex MockTheta.Z9 QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.N21 MockTheta.N29

/-- **v19 Theorem 6 at complex `x`.** Scope: `I(u) = n29_FI δ x u` (the state integral along
`e^{−iδ}ℝ` for `Im x > 0`, its continuation at real `x`) for any fixed `0 < δ < π/3`, with
`O(t)` written as `C·|x|` and the uniformity as `|x| ≤ x₁`. The hypotheses are those of the text.
The normalised functions `𝓑ⱼ` of the remark after the theorem are not restated.
[formalises: v19 Theorem 6] -/
theorem n62_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2 - π / 6) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ →
      (0 ≤ arg x → arg x ≤ π / 3 →
        ‖n29_FI δ x (1 / (2 * z9_b x)) - n62_dM6 x‖ ≤ C * ‖x‖ * ‖n62_dM6 x‖ ∧
        ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) * n62_dM6 x‖ ≤
          C * ‖x‖ * ‖cexp (-(2 * π * I / 3)) * n62_dM6 x‖) ∧
      (0 ≤ arg x → arg x ≤ 11 * π / 180 →
        ‖n29_FI δ x (-1 / (2 * z9_b x)) - n62_gM6 x‖ ≤ C * ‖x‖ * ‖n62_gM6 x‖ ∧
        ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) * n62_gM6 x‖ ≤
          C * ‖x‖ * ‖cexp (2 * π * I / 3) * n62_gM6 x‖) := by
  obtain ⟨Cd, xd, hxd, hd⟩ := n62_d_thm6 hδ hδ2
  obtain ⟨Cg, xg, hxg, hg⟩ := n62_g_thm6 hδ hδ2
  refine ⟨max Cd Cg, min xd xg, lt_min hxd hxg, fun x hx0 hxx ↦ ⟨fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩⟩
  · obtain ⟨a1, a2⟩ := hd x hx0 (hxx.trans (min_le_left _ _)) h0 h1
    have hc : Cd * ‖x‖ ≤ max Cd Cg * ‖x‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
      a2.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩
  · obtain ⟨a1, a2⟩ := hg x hx0 (hxx.trans (min_le_right _ _)) h0 h1
    have hc : Cg * ‖x‖ ≤ max Cd Cg * ‖x‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    exact ⟨a1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)),
      a2.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))⟩

/-- A relative error bound gives a factor `1 + e`. -/
lemma n62_f_fac {J M : ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ‖J - M‖ ≤ K * ‖M‖) :
    ∃ e : ℂ, J = M * (1 + e) ∧ ‖e‖ ≤ K := by
  by_cases hM : M = 0
  · subst hM
    refine ⟨0, ?_, by simpa using hK⟩
    simp only [norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at h
    simp [h]
  · refine ⟨(J - M) / M, by field_simp; ring, ?_⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hM)]; exact h

lemma n62_f_im_pos {x : ℂ} (h0 : 0 < arg x) (h1 : arg x < π) : 0 < x.im := by
  have hx : x ≠ 0 := by rintro rfl; simp at h0
  rw [← norm_mul_sin_arg]
  exact mul_pos (norm_pos_iff.2 hx) (Real.sin_pos_of_pos_of_lt_pi h0 h1)

lemma n62_f_arg_b {x : ℂ} (hx : x ≠ 0) : arg (z9_b x) = arg x / 2 := by
  rw [n62_g_b_polar hx, Complex.arg_real_mul _ (Real.sqrt_pos.2 (norm_pos_iff.2 hx)),
    exp_mul_I]
  exact arg_cos_add_sin_mul_I (θ := arg x / 2) ⟨by linarith [neg_pi_lt_arg x, Real.pi_pos],
    by linarith [arg_le_pi x, Real.pi_pos]⟩

/-- **v19 Theorem 8: the forward laws.** For `0 < arg x ≤ 10°` and `|x| ≤ x₁`, with
`A = (π/√3)^{1/2}`, `S = π²/3 − i·Cl₂(π/3)`, `p` the dual nome, `q^{1/2} = e(x/2)`:
`ψ₁* = P·J(1/(2b)) + A·t^{−1/2}·[e^{5πi/12}e^{−S̄/t}W(p)(1 + e₁)e^{t/6} +
e^{−5πi/12}e^{−S/t}pW₃(p)(1 + e₃)e^{t/6}]`, the same for `ψ₀*`, `f₁*`, `f₀*` (signs and phases
as in the text), with `|eⱼ| ≤ C|x|`.

Scope: `Im x > 0`, `0 < arg x ≤ 10°`, `δ = π/18`, `P·J = n21_P x·n21_J x δ (·)`. Hypotheses
as in the text; `O(t)` is written `C·|x|`, and the factor `e^{t/6} = 1 + O(t)` (and `q^{1/2}` for
`ψ₀*`, `f₀*`) is kept exact. Not formalised: `P·J = 𝒮[Φ]` (v17 Theorem 5), so the kernel term is
`P·J` and not the Borel sum.
[formalises: v19 Theorem 8 (with P·J in place of the Borel sum)] -/
theorem n62_thm8 : ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, ‖x‖ ≤ x₁ → 0 < arg x → arg x ≤ π / 18 →
    ∃ e₁ e₂ e₃ e₄ : ℂ, ‖e₁‖ ≤ C * ‖x‖ ∧ ‖e₂‖ ≤ C * ‖x‖ ∧ ‖e₃‖ ≤ C * ‖x‖ ∧ ‖e₄‖ ≤ C * ‖x‖ ∧
    let δ : ℝ := π / 18
    let t : ℂ := -2 * π * I * x
    let p := n21_p x
    let E := cexp (t / 6)
    n21_F (qOf x) (-1) = n21_P x * n21_J x δ (1 / (2 * z9_b x)) +
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₃) * E)) ∧
    qOf x * n21_F (qOf x) (-qOf x) =
      qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x)) -
      n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_W p 1 *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * (p * n21_W p (p ^ 2)) *
            ((1 + e₄) * E * qOf (x / 2))) ∧
    n21_Fc (qOf x) (-1) = 2 * (n21_P x * n21_J x δ (1 / (2 * z9_b x))) -
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (5 * π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₁) * E) +
          cexp (-(5 * π * I / 12)) * cexp (-n62_S / t) * n21_Fb p * ((1 + e₃) * E)) ∧
    n21_Fc (qOf x) (-(qOf x)⁻¹) =
      2 * (qOf (x / 2) * n21_P x * n21_J x δ (z9_b x + 1 / (2 * z9_b x))) +
      2 * n62_A * t ^ (-(1 / 2) : ℂ) *
        (cexp (π * I / 12) * cexp (-(starRingEnd ℂ n62_S) / t) * n21_Fa p *
            ((1 + e₂) * E * qOf (x / 2)) +
          cexp (-(π * I / 12)) * cexp (-n62_S / t) * n21_Fb p *
            ((1 + e₄) * E * qOf (x / 2))) := by
  have hδ : (0 : ℝ) < π / 18 := by positivity
  have hδ2 : π / 18 < π / 2 - π / 6 := by linarith [Real.pi_pos]
  obtain ⟨C, x₁, hx₁, h⟩ := n62_thm6 hδ hδ2
  refine ⟨max C 0, x₁, hx₁, fun x hxx h0 h1 ↦ ?_⟩
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := by rintro rfl; simp at h0
  have hxi : 0 < x.im := n62_f_im_pos h0 (by linarith)
  have hK : 0 ≤ max C 0 * ‖x‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hC : C * ‖x‖ ≤ max C 0 * ‖x‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hw : ∀ {J M : ℂ}, ‖J - M‖ ≤ C * ‖x‖ * ‖M‖ → ‖J - M‖ ≤ max C 0 * ‖x‖ * ‖M‖ :=
    fun hJ ↦ hJ.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  obtain ⟨⟨d1, d2⟩, ⟨g1, g2⟩⟩ := (fun hd hg ↦ (⟨hd, hg⟩ : _ ∧ _))
    ((h x hx0 hxx).1 h0.le (by linarith)) ((h x hx0 hxx).2 h0.le (by linarith))
  obtain ⟨e₁, he₁, b₁⟩ := n62_f_fac hK (hw g1)
  obtain ⟨e₂, he₂, b₂⟩ := n62_f_fac hK (hw g2)
  obtain ⟨e₃, he₃, b₃⟩ := n62_f_fac hK (hw d1)
  obtain ⟨e₄, he₄, b₄⟩ := n62_f_fac hK (hw d2)
  have hFI : ∀ u, n29_FI (π / 18) x u = n21_I x (π / 18) u := fun u ↦ by
    simp only [n29_FI, if_pos hxi]
  rw [hFI] at he₁ he₂ he₃ he₄
  have hδ' : π / 18 < π / 2 - arg (z9_b x) := by
    rw [n62_f_arg_b hx0]; linarith
  refine ⟨e₁, e₂, e₃, e₄, b₁, b₂, b₃, b₄, ?_⟩
  exact n62_f_law_at hxi hδ hδ' he₁ he₂ he₃ he₄

end MockTheta.N62
