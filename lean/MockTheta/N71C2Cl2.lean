module

public import MockTheta.Clausen
import Mathlib.Tactic

/-!
# A lower bound for `Cl₂` near `0` (for the elementary facts after Lemma P269 of v218)

`Cl₂(y) ≥ y − y·log y + y³/72` for `0 < y ≤ 1/2`. The difference vanishes at `0` and its
derivative is `log y − log(2 sin(y/2)) − y²/24 ≥ 0`, i.e. `sin t ≤ t·e^{−t²/6}` for
`0 < t ≤ 1/4`, from `sin t ≤ t − t³/6 + t⁵/100` and `e^{−s} ≥ 1 − s + s²/2 − s³/6 − 5s⁴/96`
(the Taylor bounds of Mathlib).
-/

@[expose] public section

open Set
open scoped Real

noncomputable section

namespace MockTheta.N71

open MockTheta.V189

/-- `sin t ≤ t·e^{−t²/6}` for `0 ≤ t ≤ 1/4`. -/
lemma n71_c2_sin_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) :
    Real.sin t ≤ t * Real.exp (-(t ^ 2 / 6)) := by
  have hs := le_of_abs_le (Real.sin_bound (x := t) (by rw [abs_of_nonneg h0]; linarith))
  set s := t ^ 2 / 6 with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 / 96 := by rw [hsdef]; nlinarith
  have he := Real.exp_bound (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; linarith)
    (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
    abs_of_nonneg hs0] at he
  norm_num at he
  have he2 := (abs_le.1 he).1
  rw [abs_of_nonneg h0] at hs
  have key : t - t ^ 3 / 6 + t ^ 5 / 100 ≤
      t * (1 - s + s ^ 2 / 2 - s ^ 3 / 6 - s ^ 4 * (5 / 96)) := by
    rw [hsdef]
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    have h5 : 0 ≤ t ^ 5 := by positivity
    have : t * (1 - t ^ 2 / 6 + (t ^ 2 / 6) ^ 2 / 2 - (t ^ 2 / 6) ^ 3 / 6 -
        (t ^ 2 / 6) ^ 4 * (5 / 96)) - (t - t ^ 3 / 6 + t ^ 5 / 100) =
        t ^ 5 * ((1 / 72 - 1 / 100) - t ^ 2 / 1296 - 5 * t ^ 4 / (96 * 1296)) := by ring
    have h6 : 0 ≤ (1 / 72 - 1 / 100) - t ^ 2 / 1296 - 5 * t ^ 4 / (96 * 1296) := by
      nlinarith
    nlinarith [mul_nonneg h5 h6]
  have : t * (1 - s + s ^ 2 / 2 - s ^ 3 / 6 - s ^ 4 * (5 / 96)) ≤ t * Real.exp (-s) := by
    apply mul_le_mul_of_nonneg_left _ h0
    nlinarith
  linarith

lemma n71_c2_hasDerivAt_q {y : ℝ} (h0 : 0 < y) (h1 : y < π) :
    HasDerivAt (fun x ↦ Cl2 x - (x - x * Real.log x + x ^ 3 / 72))
      (-Real.log (2 * Real.sin (y / 2)) - (1 - (Real.log y + 1) + 3 * y ^ 2 / 72)) y := by
  have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 72) (3 * y ^ 2 / 72) y := by
    simpa using (hasDerivAt_pow 3 y).div_const 72
  exact (hasDerivAt_Cl2 h0 (by linarith)).sub
    (((hasDerivAt_id y).sub (Real.hasDerivAt_mul_log h0.ne')).add h3)

/-- `Cl₂(y) ≥ y − y·log y + y³/72` for `0 < y ≤ 1/2`. -/
theorem n71_c2_Cl2_ge {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) :
    y - y * Real.log y + y ^ 3 / 72 ≤ Cl2 y := by
  have hp := Real.pi_gt_three
  set q : ℝ → ℝ := fun x ↦ Cl2 x - (x - x * Real.log x + x ^ 3 / 72)
  have hq : MonotoneOn q (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 _) ?_ ?_ ?_
    · exact (continuous_Cl2.sub ((continuous_id.sub Real.continuous_mul_log).add
        (by fun_prop))).continuousOn
    · rw [interior_Icc]
      intro x hx
      exact (n71_c2_hasDerivAt_q hx.1 (by linarith [hx.2])).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(n71_c2_hasDerivAt_q hx.1 (by linarith [hx.2])).deriv]
      have hs : 0 < Real.sin (x / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
      have hle := n71_c2_sin_le_exp (t := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
      have h2 : 2 * Real.sin (x / 2) ≤ x * Real.exp (-(x ^ 2 / 24)) := by
        have : (x / 2) ^ 2 / 6 = x ^ 2 / 24 := by ring
        rw [this] at hle; linarith
      have := Real.log_le_log (by positivity) h2
      rw [Real.log_mul hx.1.ne' (Real.exp_pos _).ne', Real.log_exp] at this
      nlinarith
  have h := hq ⟨le_refl 0, by norm_num⟩ ⟨h0.le, h1⟩ h0.le
  simp only [q, Cl2_zero, zero_mul, sub_zero] at h
  norm_num at h
  linarith

end MockTheta.N71
