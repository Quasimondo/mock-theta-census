module

public import MockTheta.N77CCert1
public import MockTheta.N77CCert2
public import MockTheta.N77CCert3
public import MockTheta.N77CCert4
public import MockTheta.N76HCorMain
import Mathlib.Tactic

/-!
# v267 Lemma P362, Theorem 299 and Corollary 134 without hypotheses

`n77_c_lemP362`: Lemma P362 in the form `n76_h_P362` of `MockTheta.N76HCert`, from the 85
kernel-checked boxes of `MockTheta.N77CCert1`–`MockTheta.N77CCert4` (`n77_c_cert_of_box`). Then
Theorem 299 and Corollary 134 of v267 without the hypothesis `n76_h_P362`: `n77_c_thm299`
(supersedes `n76_h_thm299`) and `n77_c_cor134` (supersedes `n76_h_cor134`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67 MockTheta.N76
  QSeries.Ball

/-- **Lemma P362** of v267: for every `a ∈ [0.30, 0.95]` a contour through `w₀ = log W(a)` with
`Im D ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D ≤ 0` on it, outside the wedge of `60°`.

Scope: the proposition `n76_h_P362` of `MockTheta.N76HCert` (with the shape conditions listed
there). The contour is our own: `C_a = w₀(a) + Γ` on 85 boxes of `a` (widths `1/100`–`1/400`),
`Γ` a fixed polyline per box built from the text's direction `d`, height `η_L` and case
(`contours.json`; in case B the corners are moved off the ray of zeros by `0.05`), with the core
`|s| ≤ s_c`, `0.42 ≤ s_c ≤ 0.9` (text: `|s| ≥ 0.45`), and the right ray at the height `≈ −1/2`;
the certificate is kernel-checked ball arithmetic (`MockTheta.N77CCert1`–`4`).
[formalises: v267 Lemma P362 (for a contour of our own)] -/
theorem n77_c_lemP362 : n76_h_P362 := by
  intro a ha
  have hS := S_pos
  have key := n77_c_join (n77_c_join (n77_c_join n77_c_r362_1 n77_c_r362_2) n77_c_r362_3)
    n77_c_r362_4
  have eS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  have h0 := mul_le_mul_of_nonneg_right ha.1 hS.le
  have h1 := mul_le_mul_of_nonneg_right ha.2 hS.le
  refine key a ?_ ?_
  · show ((5534023222112865484 : ℤ) : ℝ) ≤ a * S
    rw [eS] at h0 ⊢; push_cast; linarith
  · show a * S ≤ ((17524406870024074036 : ℤ) : ℝ)
    rw [eS] at h1 ⊢; push_cast; linarith

/-- **Theorem 299** of v267. Uniformly for `0.30 ≤ a ≤ 0.95`, `0 ≤ arg x ≤ 60°`,
`0 < |x| ≤ x₁`: `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm299` (second form of the theorem), now with Lemma P362 proved
(`n77_c_lemP362`); supersedes `n76_h_thm299`.
[formalises: v267 Theorem 299 (second form)] -/
theorem n77_c_thm299 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_thm299 n77_c_lemP362

/-- **Corollary 134** of v267, from Theorem 299 and v265 Corollary 132. For `0.30 ≤ a ≤ 0.95`,
`ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_g·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`,
`δ₂` exponentially small; and on every compact set of `(a, arg x)` with also
`arg x > arctan(a/γ) − 45°`: `F = T_g·(1 + O(|x|)) + K·(1 + δ₃) + 1/(1 − 2z) + O(|x|)`.

Scope: as for `n76_h_cor134` (`T_g`, `K` unexpanded), now with Lemma P362 proved
(`n77_c_lemP362`); supersedes `n76_h_cor134`.
[formalises: v267 Corollary 134 (T_g and K unexpanded)] -/
theorem n77_c_cor134 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.30 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
    ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ p ∈ S, p.1 ∈ Icc (0.30 : ℝ) 0.95 ∧ ε₀ ≤ p.2 ∧
      p.2 ≤ π / 3 ∧ Real.arctan (p.1 / n45_gamma) < p.2 + π / 4) →
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a : ℝ, ∀ x : ℂ, (a, arg x) ∈ S → x ≠ 0 → ‖x‖ ≤ x₁ →
      ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ :=
  n76_h_cor134 n77_c_lemP362 hε₀

end MockTheta.N77
