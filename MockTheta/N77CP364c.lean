module

public import MockTheta.N76RP365
public import MockTheta.N76HThm
import Mathlib.Tactic

/-!
# v269 Lemma P364 (c) and Theorem 301 (b) without hypotheses

For `0.95 ≤ a < 1` the analytic branch `n76_h_W1 a = (−1 + (1 + 4e^{−2πia})^{1/2})/2` of v270 is
the root `n46_W a` of `W² + W = e^{−2πia}` with `Im W > 0` (`n77_c_W1_eq`). So the contour of
v270 Lemma P365 (`n76_r_P365`, kernel-checked, a contour of our own) is a contour for Lemma
P364 (c) in the form `n76_h_P364c` of `MockTheta.N76HCert`, and Theorem 301 (b) holds without
the hypothesis.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N29 MockTheta.N46 MockTheta.N67 MockTheta.N76 MockTheta.Z9

/-- For `0.95 ≤ a < 1` the analytic branch of v270 is the root with positive imaginary part. -/
theorem n77_c_W1_eq {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a < 1) : n76_h_W1 a = n46_W a := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set z : ℂ := 1 + 4 * cexp (-(2 * π * I * a)) with hz
  set S : ℂ := z ^ (1 / 2 : ℂ) with hS
  have hW : n76_h_W1 a = (-1 + S) / 2 := rfl
  have hS2 : S ^ 2 = z := by
    have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
    simp only [S]; rw [one_div]; exact_mod_cast this
  -- `Im z = −4 sin 2πa > 0`
  have hsin : Real.sin (2 * π * a) < 0 := by
    have : Real.sin (2 * π * a - 2 * π) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    rwa [Real.sin_sub_two_pi] at this
  have hzim : 0 < z.im := by
    have e : cexp (-(2 * π * I * a)) = cexp (((-(2 * π * a)) : ℝ) * I) := by
      congr 1; push_cast; ring
    simp only [z, e]
    rw [add_im, one_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg]
    norm_num; linarith
  have hSim : 0 < S.im := by
    simp only [S]; rw [one_div, Complex.cpow_inv_two_im_eq_sqrt hzim.le]
    apply Real.sqrt_pos.2
    have := Complex.abs_re_lt_norm.2 hzim.ne'
    have := le_abs_self z.re
    linarith
  refine n46_W_unique (by linarith) h1 ?_ ?_
  · rw [hW]
    have e : cexp (-(2 * π * a * I)) = cexp (-(2 * π * I * a)) := by congr 1; ring
    rw [e]
    linear_combination hS2 / 4
  · rw [hW]; simp; linarith

/-- **Lemma P364 (c)** of v269: for `0.95 ≤ a ≤ 0.99` a contour through `w₀ = log W₀(a)` with
`Im D ≥ 0.05·min(|w − w₀|², |w − w₀|)` and `Re D ≤ 0` on it, of the form `n76_h_P364c`.

Scope: the proposition `n76_h_P364c` of `MockTheta.N76HCert` (with the shape conditions listed
there); the contour is not the text's (v267's, by `certify_high.py`) but that of v270 Lemma P365
(`n76_r_P365`: one direction `153.0°`, the left ray at the height `1.2`, the right ray at `−1`).
[formalises: v269 Lemma P364 (c for a contour of our own)] -/
theorem n77_c_P364c : n76_h_P364c := fun a ha ↦ by
  rw [← n77_c_W1_eq ha.1 (by linarith [ha.2])]
  exact n76_r_P365 a ⟨ha.1, by linarith [ha.2]⟩

/-- **Theorem 301 (b)** of v269. Uniformly for `0.95 ≤ a ≤ 0.99`, `0 ≤ arg x ≤ 60°`:
`I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))`.

Scope: the form of `n76_h_thm301b` (second form of the theorem), now with Lemma P364 (c) proved
(`n77_c_P364c`); supersedes `n76_h_thm301b`.
[formalises: v269 Theorem 301 (b in the second form)] -/
theorem n77_c_thm301b :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 0.99, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ π / 3 → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ :=
  n76_h_thm301b n77_c_P364c

end MockTheta.N77
