module

public import MockTheta.N76DP361
public import MockTheta.N77P9B
import Mathlib.Tactic

/-!
# v279 Lemma P382 (3) (iii): v266 Lemma P361 (i) on every sector `|arg x| ≤ ε_max < 90°`

Notation of `N76DP361`: `1/Φ_b(w) = n29_Psi x (1/2) (w/(2πb))` (the continuation by the functional
equation), `p = n21_p x`, `t = −2πix`. One step of the `i/b`-shift equation and Lemma B (i) on
the sector (`N77P9B`), as in `N76.n76_P361_i`.

* `n77_p9_P361i_sector`: on the sector `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`;
* `n77_p9_lemmaP382_3iii` (tagged): on `|arg x| ≤ ε_max`.
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N46 MockTheta.N49
  MockTheta.N53 MockTheta.N76

/-- **v266 Lemma P361 (i) on the sector `‖x‖ ≤ κ·Re x`, `2κ‖x‖ ≤ 1`** (`κ ≥ 2`), with
`C = e^{(30κ+3)π}`. -/
theorem n77_p9_P361i_sector {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ)
    (hx : 2 * κ * ‖x‖ ≤ 1) (hcone : ‖x‖ ≤ κ * x.re) {w : ℂ} (hw1 : π ≤ w.im) (hw3 : w.im ≤ 3 * π) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      Real.exp ((30 * κ + 3) * π) * (1 + ‖n21_p x * cexp (w / x)‖) *
        ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
    ‖n21_p x * cexp (w / x)‖ =
      Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) ∧
    (‖n21_p x * cexp (w / x)‖ ≤ 1 ↔ (cexp (-((arg x : ℂ) * I)) * (w - π * I)).re ≤ 0) ∧
    1 + ‖n21_p x * cexp (w / x)‖ ≤
      2 * Real.exp (max 0 ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re) / ‖x‖) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
  have hpw := n76_norm_pw hx0 w
  set y := (cexp (-((arg x : ℂ) * I)) * (w - π * I)).re
  refine ⟨?_, hpw, ?_, ?_⟩
  · rw [n76_Psi_T1 hxr hcx hw1 hw3, n29_T, n29_P, if_pos (by norm_num)]
    simp only [Int.toNat_one, Finset.range_one, Finset.prod_singleton, Int.cast_one, mul_one,
      Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero]
    have hf : n29_f x w 0 = 1 + n21_p x * cexp (w / x) := by
      rw [n29_f, n21_p_eq, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hB := n77_p9_lemmaB_i_sector hx0 hκ hx hcone (w := w - 2 * π * I) (by
      rw [show (w - 2 * π * I).im = w.im - 2 * π by simp]
      rw [abs_le]; constructor <;> linarith)
    have hexp : cexp (w - 2 * π * I) = cexp w := by
      rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hexp] at hB
    rw [norm_mul, hf]
    calc ‖cexp (-fadInt x (w - 2 * π * I) (1 / 2))‖ * ‖1 + n21_p x * cexp (w / x)‖ ≤
        (Real.exp ((30 * κ + 3) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) *
          (1 + ‖n21_p x * cexp (w / x)‖) := by
          refine mul_le_mul hB ?_ (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (by rw [norm_one])
      _ = _ := by ring
  · rw [hpw, Real.exp_le_one_iff, div_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact h
    · intro h; exact Or.inr ⟨h, hn.le⟩
  · rw [hpw]
    have h1 : Real.exp (y / ‖x‖) ≤ Real.exp (max 0 y / ‖x‖) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)
    have h2 : 1 ≤ Real.exp (max 0 y / ‖x‖) :=
      Real.one_le_exp (div_nonneg (le_max_left _ _) hn.le)
    linarith

/-- **v279 Lemma P382 (3) (iii)** (v266 Lemma P361 (i) on `|arg x| ≤ ε_max`): for
`0 ≤ ε_max < 90°`, `x ≠ 0`, `|arg x| ≤ ε_max`, `|x| ≤ min(¼, ½cos ε_max)` and
`π ≤ Im w ≤ 3π`: `|1/Φ_b(w/(2πb))| ≤ C(1 + |p·e^{w/x}|)·|e^{Li₂(−e^w)/t}|` with
`C = e^{(30κ+3)π}`, `κ = max(2, 1/cos ε_max)`, `Li₂(−e^w)` `2πi`-periodic in `w`, and
`|p·e^{w/x}| = e^{Re(e^{−iε}(w − iπ))/|x|}`, `ε = arg x`.

Scope: `1/Φ_b = n29_Psi x (1/2)`, `Li₂ = Li2c` (periodic: `Li2c (−e^w)`); `|arg x| ≤ ε_max` (the
text: `0 ≤ arg x ≤ ε_max`); the range of `|x|` is `min(¼, ½cos ε_max)` (the text: `½cos ε_max`).
[formalises: v279 Lemma P382 (3, iii)] -/
theorem n77_p9_lemmaP382_3iii {εm : ℝ} (hεm : εm < π / 2) {x : ℂ} (hx0 : x ≠ 0)
    (harg : |arg x| ≤ εm) (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {w : ℂ} (hw1 : π ≤ w.im)
    (hw3 : w.im ≤ 3 * π) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      Real.exp ((30 * n77_p9_kap εm + 3) * π) * (1 + ‖n21_p x * cexp (w / x)‖) *
        ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
    ‖n21_p x * cexp (w / x)‖ =
      Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) := by
  obtain ⟨h1, h2⟩ := n77_p9_sector hεm harg hx
  have h := n77_p9_P361i_sector hx0 (n77_p9_kap_ge εm) h1 h2 hw1 hw3
  exact ⟨h.1, h.2.1⟩

end MockTheta.N77
