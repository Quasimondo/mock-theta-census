module

public import MockTheta.N77CP363C1
public import MockTheta.N77CP363C2
public import MockTheta.N77CP363C3
public import MockTheta.N77CP363C4
public import MockTheta.N77CP363C5
public import MockTheta.N77CP363C6
public import MockTheta.N77CP363C7
public import MockTheta.N77CP363C8
public import MockTheta.N77CP363C9
public import MockTheta.N77CP362
import Mathlib.Tactic

/-!
# v268 Lemma P363, Theorem 300 and Corollary 135 without hypotheses

`n77_c_lemP363`: Lemma P363 in the form `n76_h_P363` of `MockTheta.N76HCert`, from the 129
kernel-checked boxes of `MockTheta.N77CP363C1`–`9`. Then Theorem 300 and Corollary 135 of v268
without hypotheses: `n77_c_thm300` (supersedes `n76_h_thm300`) and `n77_c_cor135` (supersedes
`n76_h_cor135`, with Lemma P362 from `n77_c_lemP362`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67 MockTheta.N76
  QSeries.Ball

/-- `0.05 ≤ a ≤ 0.30` in the integer form of the boxes. -/
lemma n77_c_range0530 {a : ℝ} (ha : a ∈ Icc (0.05 : ℝ) 0.30) :
    ((922337203685477580 : ℤ) : ℝ) ≤ a * S ∧ a * S ≤ ((5534023222112865485 : ℤ) : ℝ) := by
  have hS := S_pos
  have eS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  have h0 := mul_le_mul_of_nonneg_right ha.1 hS.le
  have h1 := mul_le_mul_of_nonneg_right ha.2 hS.le
  rw [eS] at h0 h1 ⊢
  push_cast
  constructor <;> linarith

/-- **Lemma P363** of v268: for every `a ∈ [0.05, 0.30]` a contour through `w₀ = log W(a)` with
`Im D ≥ 0.02·min(|w − w₀|², |w − w₀|)` and `Re D ≤ 0` on it, outside the wedge of `ε₁(a)` (the
staircase `15°, 20°, 30°, 40°, 50°`).

Scope: the proposition `n76_h_P363` of `MockTheta.N76HCert`. The contour is our own:
`C_a = w₀(a) + Γ` on 129 boxes of `a` (widths `1/400`–`1/3200`), `Γ` a fixed polyline per box
with the text's point `X` and height `η_L` (`contours2.json`): core along the direction to `X`,
then `X`, a point on the ray of zeros of `ε` moved left by `0.03`, a horizontal step to
`Re ≤ −1.08` where needed, and on the right a segment at `−30°` to `Re ≥ 0.05`, `Im ≤ −0.05`.
A box reaching below a step of `ε₁` is certified at the larger angle (`n77_c_cert_mono`). The
certificate is kernel-checked ball arithmetic (`MockTheta.N77CP363C1`–`9`).
[formalises: v268 Lemma P363 (for a contour of our own)] -/
theorem n77_c_lemP363 : n76_h_P363 := by
  intro a ha
  have j1 := n77_c_r363_1
  have j2 := n77_c_join j1 n77_c_r363_2
  have j3 := n77_c_join j2 n77_c_r363_3
  have j4 := n77_c_join j3 n77_c_r363_4
  have j5 := n77_c_join j4 n77_c_r363_5
  have j6 := n77_c_join j5 n77_c_r363_6
  have j7 := n77_c_join j6 n77_c_r363_7
  have j8 := n77_c_join j7 n77_c_r363_8
  have j9 := n77_c_join j8 n77_c_r363_9
  exact j9 a (n77_c_range0530 ha).1 (n77_c_range0530 ha).2

/-- **Theorem 300** of v268. Uniformly for `0.05 ≤ a ≤ 0.30`, `0 ≤ arg x ≤ ε₁(a)` (the staircase
`15°, 20°, 30°, 40°, 50°`, `n76_h_eps1`): `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm300` (second form of the theorem), now with Lemma P363 proved
(`n77_c_lemP363`); supersedes `n76_h_thm300`.
[formalises: v268 Theorem 300 (second form)] -/
theorem n77_c_thm300 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ n76_h_eps1 a → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_thm300 n77_c_lemP363

/-- **Corollary 135** of v268, from Theorems 299 and 300 and v265 Corollary 132. For
`0.05 ≤ a ≤ 0.95` and `ε₀ ≤ arg x ≤ ε₁(a)` (`ε₁(a) = 60°` for `a ≥ 0.30`), uniformly:
`F = T_g·(1 + O(|x|)) + p·T·K·(1 + δ₂) + 1/(1 − 2z) + O(|x|)`.

Scope: as for `n76_h_cor135` (`T_g`, `K` unexpanded), now with Lemmas P362 and P363 proved;
supersedes `n76_h_cor135`.
[formalises: v268 Corollary 135 (T_g and K unexpanded)] -/
theorem n77_c_cor135 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.95, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ (if a < 0.30 then n76_h_eps1 a else π / 3) → ‖x‖ ≤ x₁ →
      ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖ :=
  n76_h_cor135 n77_c_lemP362 n77_c_lemP363 hε₀

end MockTheta.N77
