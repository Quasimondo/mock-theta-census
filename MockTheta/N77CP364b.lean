module

public import MockTheta.N77CW1C1
public import MockTheta.N77CW1C2
public import MockTheta.N77CW1C3
public import MockTheta.N77CW1C4
public import MockTheta.N77CW1C5
public import MockTheta.N77CW1C6
public import MockTheta.N77CW1C7
public import MockTheta.N77CW2C1
public import MockTheta.N77CW2C2
public import MockTheta.N77CW2C3
public import MockTheta.N77CW2C4
public import MockTheta.N77CW2C5
public import MockTheta.N77CW2C6
public import MockTheta.N77CW2C7
public import MockTheta.N77CP363
public import MockTheta.N77CP364c
public import MockTheta.N76DP364
public import MockTheta.N76HCor136
public import MockTheta.N76RP365
import Mathlib.Tactic

/-!
# v269 Lemma P364 (b), Theorem 301, Corollaries 136, 137 (ii) without hypotheses

`n77_c_lemP364b`: Lemma P364 (b) in the form `n76_h_P364b` of `MockTheta.N76HCert`, from the
kernel-checked boxes of `MockTheta.N77CW1C1`–`7` (window `[15°, 30°]`, 100 boxes) and
`MockTheta.N77CW2C1`–`7` (window `[30°, 60°]`, 102 boxes). With Lemma P364 (a)
(`n76_lemmaP364a`) and (c) (`n77_c_P364c`) the whole Lemma P364 (`n77_c_lemP364`). Then without
hypotheses: Theorem 301 (a) (`n77_c_thm301a`, supersedes `n76_h_thm301a`), Theorem 301
(`n77_c_thm301`, supersedes `n76_h_thm301`), Corollary 136 (`n77_c_cor136`, supersedes
`n76_h_cor136`) and Corollary 137 (ii) (`n77_c_cor137_ii`, supersedes `n76_h_cor137_ii`, with
Lemma P365 from `n76_r_P365`).
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N45
  MockTheta.N46 MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N67 MockTheta.N76
  QSeries.Ball

/-- **Lemma P364 (b)** of v269: for every `a ∈ [0.05, 0.30]` and the windows `[15°, 30°]`,
`[30°, 60°]` a contour through `w₀ = log W(a)` with `Im(e^{−iε′}D) ≥ 0.05·min(d², d)` and
`Im(e^{−iε″}D) ≥ 0.05·min(d², d)` on it, outside the wedge of `ε″`.

Scope: the proposition `n76_h_P364b` of `MockTheta.N76HCert`. The contour is our own, built as
for Lemma P363 (`n77_c_lemP363`) from the text's point `X` and height `η_L` (`windows.json`),
with the ray of zeros of `ε″`; boxes of width `1/400`, a few of `1/800`; for `[30°, 60°]` the
check `n77_c_box2` (Euclidean bound `|c| ≤ 10` for the offsets). The certificate is
kernel-checked ball arithmetic.
[formalises: v269 Lemma P364 (b for a contour of our own)] -/
theorem n77_c_lemP364b : n76_h_P364b := by
  intro a ha
  have j1 := n77_c_rw1_1
  have j2 := n77_c_join j1 n77_c_rw1_2
  have j3 := n77_c_join j2 n77_c_rw1_3
  have j4 := n77_c_join j3 n77_c_rw1_4
  have j5 := n77_c_join j4 n77_c_rw1_5
  have j6 := n77_c_join j5 n77_c_rw1_6
  have j7 := n77_c_join j6 n77_c_rw1_7
  have i1 := n77_c_rw2_1
  have i2 := n77_c_join i1 n77_c_rw2_2
  have i3 := n77_c_join i2 n77_c_rw2_3
  have i4 := n77_c_join i3 n77_c_rw2_4
  have i5 := n77_c_join i4 n77_c_rw2_5
  have i6 := n77_c_join i5 n77_c_rw2_6
  have i7 := n77_c_join i6 n77_c_rw2_7
  exact ⟨j7 a (n77_c_range0530 ha).1 (n77_c_range0530 ha).2,
    i7 a (n77_c_range0530 ha).1 (n77_c_range0530 ha).2⟩

/-- **Lemma P364** of v269: (a) two inequalities `Im(e^{−iε′}D) ≥ c·m`, `Im(e^{−iε″}D) ≥ c·m`
give `E_ε ≤ −c·m` for `ε′ ≤ ε ≤ ε″`; (b) the window contours for `0.05 ≤ a ≤ 0.30`; (c) the
statements of Lemma P362 for `0.95 ≤ a ≤ 0.99`.

Scope: (a) is `n76_lemmaP364a`, (b) `n77_c_lemP364b`, (c) `n77_c_P364c`, with contours of our
own in (b) and (c).
[formalises: v269 Lemma P364 (for a contour of our own)] -/
theorem n77_c_lemP364 :
    (∀ {D : ℂ} {c m ε₁ ε₂ : ℝ}, 0 ≤ c → 0 ≤ m → 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ ≤ π / 2 →
      c * m ≤ (cexp (-((ε₁ : ℂ) * I)) * D).im → c * m ≤ (cexp (-((ε₂ : ℂ) * I)) * D).im →
      ∀ {ε : ℝ}, ε₁ ≤ ε → ε ≤ ε₂ → (I * cexp (-((ε : ℂ) * I)) * D).re ≤ -(c * m)) ∧
    n76_h_P364b ∧ n76_h_P364c :=
  ⟨fun hc hm h0 h12 h2 hD1 hD2 _ hε1 hε2 ↦ n76_lemmaP364a hc hm h0 h12 h2 hD1 hD2 hε1 hε2,
    n77_c_lemP364b, n77_c_P364c⟩

/-- **Theorem 301 (a)** of v269. Uniformly for `0.05 ≤ a ≤ 0.30`, `15° ≤ arg x ≤ 60°`:
`I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm301a`, now with Lemma P364 (b) proved; supersedes `n76_h_thm301a`.
[formalises: v269 Theorem 301 (a in the second form)] -/
theorem n77_c_thm301a :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.30, ∀ x : ℂ, x ≠ 0 → π / 12 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_thm301a n77_c_lemP364b

/-- **Theorem 301** of v269 (with Theorems 299, 300): uniformly for `0.05 ≤ a ≤ 0.99` and
`0 ≤ arg x ≤ 60°`, `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm301`, now with Lemmas P362, P363, P364 (b), (c) proved; supersedes
`n76_h_thm301`.
[formalises: v269 Theorem 301 (second form)] -/
theorem n77_c_thm301 :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_thm301 n77_c_lemP362 n77_c_lemP363 n77_c_lemP364b n77_c_P364c

/-- **Corollary 136** of v269, from Theorem 301 and v265 Corollary 132. For `0.05 ≤ a ≤ 0.99`
and `ε₀ ≤ arg x ≤ 60°`, uniformly: `F = T_g·(1 + O(|x|)) + S + 1/(1 − 2z) + O(|x|)` with
`S = K·(1 + δ₃)` where `arg x ≥ arctan(a/γ) − 40°` and `S = p·T·K·(1 + δ₂)` where
`arg x ≤ arctan(a/γ) − 40°`.

Scope: as for `n76_h_cor136` (`T_g`, `K` unexpanded), now without hypotheses; supersedes
`n76_h_cor136`.
[formalises: v269 Corollary 136 (T_g and K unexpanded)] -/
theorem n77_c_cor136 {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) :=
  n76_h_cor136 n77_c_lemP362 n77_c_lemP363 n77_c_lemP364b n77_c_P364c hε₀

/-- **Corollary 137 (ii)** of v270, from Theorem 302 and v265 Corollary 132: the statement of
Corollary 136 on `0.05 ≤ a ≤ a₂` for every `a₂ < 1`.

Scope: as for `n76_h_cor137_ii`, now without hypotheses (Lemma P365 is `n76_r_P365`);
supersedes `n76_h_cor137_ii`.
[formalises: v270 Corollary 137 (ii with T_g and K unexpanded)] -/
theorem n77_c_cor137_ii {ε₀ a₂ : ℝ} (hε₀ : 0 < ε₀) (ha₂ : a₂ < 1) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.05 : ℝ) a₂, ∀ x : ℂ, x ≠ 0 → ε₀ ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ →
      (Real.arctan (a / n45_gamma) - 2 * π / 9 ≤ arg x →
        ∃ η δ₃ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x) * (1 + δ₃) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₃‖ ≤ 2 * Real.exp (-(2 * π * (1 - a) * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) ∧
      (arg x ≤ Real.arctan (a / n45_gamma) - 2 * π / 9 →
        ∃ η δ₂ R : ℂ, n21_F (qOf x) (cexp (2 * π * I * a)) =
          n76_h_Tg a (n46_W a) x * (1 + η) +
          n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x (a / z9_b x)) * (1 + δ₂) +
          1 / (1 - 2 * cexp (2 * π * I * a)) + R ∧
        ‖η‖ ≤ C * ‖x‖ ∧ ‖δ₂‖ ≤ 2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
        ‖R‖ ≤ C * ‖x‖) :=
  n76_h_cor137_ii n77_c_lemP362 n77_c_lemP363 n77_c_lemP364b n76_r_P365 hε₀ ha₂

end MockTheta.N77
