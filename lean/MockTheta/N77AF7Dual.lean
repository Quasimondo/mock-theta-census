module

public import MockTheta.N76ICor92
import Mathlib.Tactic

/-!
# v290: the dual factors for `|p| ≤ 1/4`

`n77_af7_dual`: for `Re τ > 0` and `|p| ≤ 1/4` (`p = e^{−π²/τ}`),
`|e₂² + o₂² − 1| ≤ |p|` and `|e₂o₁ + o₂e₁| ≤ 3|p|` (the factors of Lemma P412 (4) used in the
proof of Theorem 339 (2)), from `n76_iv_bounds` and `e₁e₂ − o₁o₂ = 1` (v41 Theorem 31).
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N77

open MockTheta.N76

lemma n77_af7_o1_le {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 4) :
    ‖n76_o1 τ‖ ≤ 2 * ‖n76_p τ‖ := by
  have hp2 : ‖n76_p τ‖ ≤ 1 / 2 := by linarith
  obtain ⟨-, -, -, -, -, h6⟩ := n76_iv_bounds hτ hp2
  have hd := n76_iv_dt_le hp2 0 1
  rw [show ((1 : ℕ) : ℝ) * ((1 : ℕ) + 2 * ((0 : ℕ) : ℝ) + 1) / 2 = 1 by norm_num, mul_one,
    ← n76_iv_norm_p_eq] at hd
  have h3 := norm_le_norm_sub_add (n76_o1 τ) (n76_dt 0 τ 1)
  set P := ‖n76_p τ‖
  have hP : 0 ≤ P := norm_nonneg _
  have : P ^ 6 ≤ P / 4 ^ 5 := by
    have : P ^ 5 ≤ (1 / 4) ^ 5 := pow_le_pow_left₀ hP hp 5
    nlinarith
  linarith

/-- The dual factors of Lemma P412 (4) for `|p| ≤ 1/4`. -/
theorem n77_af7_dual {τ : ℂ} (hτ : 0 < τ.re) (hp : ‖n76_p τ‖ ≤ 1 / 4) :
    ‖n76_e2 τ ^ 2 + n76_o2 τ ^ 2 - 1‖ ≤ ‖n76_p τ‖ ∧
    ‖n76_e2 τ * n76_o1 τ + n76_o2 τ * n76_e1 τ‖ ≤ 3 * ‖n76_p τ‖ := by
  have hp2 : ‖n76_p τ‖ ≤ 1 / 2 := by linarith
  obtain ⟨-, -, -, h1, h2, -⟩ := n76_iv_bounds hτ hp2
  have ho1 := n77_af7_o1_le hτ hp
  have hT := n76_iv_T31 hτ
  set P := ‖n76_p τ‖ with hPdef
  have hP : 0 ≤ P := norm_nonneg _
  set e1 := n76_e1 τ
  set e2 := n76_e2 τ
  set o1 := n76_o1 τ
  set o2 := n76_o2 τ
  have hP3 : P ^ 3 ≤ P / 16 := by
    have : P ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hP hp 2
    nlinarith
  have hP2 : P ^ 2 ≤ P / 4 := by nlinarith
  -- `|e₁| ≥ 0.97`, `|e₁| ≤ 1.03`
  have he1l : 97 / 100 ≤ ‖e1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - e1)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    nlinarith
  have he1u : ‖e1‖ ≤ 103 / 100 := by
    have := norm_le_norm_sub_add e1 1
    rw [norm_one] at this
    nlinarith
  -- `|e₂ − 1| ≤ (36/7)P³/0.97`
  have he2 : ‖e1‖ * ‖e2 - 1‖ ≤ 36 / 7 * P ^ 3 := by
    have e : e1 * (e2 - 1) = o1 * o2 - (e1 - 1) := by linear_combination hT
    rw [← norm_mul, e]
    calc ‖o1 * o2 - (e1 - 1)‖ ≤ ‖o1‖ * ‖o2‖ + ‖e1 - 1‖ := by
          rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ 2 * P * (12 / 7 * P ^ 2) + 12 / 7 * P ^ 3 := by gcongr
      _ = 36 / 7 * P ^ 3 := by ring
  have he2' : ‖e2 - 1‖ ≤ 34 / 100 * P := by
    have h0 : 0 ≤ ‖e2 - 1‖ := norm_nonneg _
    nlinarith
  have he2n : ‖e2‖ ≤ 11 / 10 := by
    have := norm_le_norm_sub_add e2 1
    rw [norm_one] at this
    nlinarith
  have ho2 : ‖o2‖ ≤ 12 / 7 * P ^ 2 := h2
  constructor
  · have e : e2 ^ 2 + o2 ^ 2 - 1 = (e2 - 1) * ((e2 - 1) + 2) + o2 ^ 2 := by ring
    rw [e]
    have hn : ‖(e2 - 1) + 2‖ ≤ ‖e2 - 1‖ + 2 := by
      refine (norm_add_le _ _).trans ?_; norm_num
    calc ‖(e2 - 1) * ((e2 - 1) + 2) + o2 ^ 2‖
        ≤ ‖e2 - 1‖ * (‖e2 - 1‖ + 2) + ‖o2‖ ^ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_pow]
          gcongr
      _ ≤ 34 / 100 * P * (34 / 100 * P + 2) + (12 / 7 * P ^ 2) ^ 2 := by gcongr
      _ ≤ P := by nlinarith
  · calc ‖e2 * o1 + o2 * e1‖ ≤ ‖e2‖ * ‖o1‖ + ‖o2‖ * ‖e1‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ 11 / 10 * (2 * P) + 12 / 7 * P ^ 2 * (103 / 100) := by gcongr
      _ ≤ 3 * P := by nlinarith

end MockTheta.N77
