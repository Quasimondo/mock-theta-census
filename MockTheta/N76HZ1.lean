module

public import MockTheta.N76HThm
import Mathlib.Tactic

/-!
# v270 Theorem 302: the growing saddle up to `z = 1`

For `0.95 ≤ a ≤ 1` the root of v270 is the analytic branch
`W₀ = (−1 + (1 + 4e^{−2πia})^{1/2})/2` (`n76_h_W1`); at `a = 1` it is `(√5 − 1)/2`.
`n76_h_W1_facts`: `W₀ ≠ 0`, `Im W₀ ≥ 0`, `1 + W₀ ≠ 0`, `1 + 2W₀ ≠ 0` and `V′(log W₀) = 0`
(`Re(1 + 4e^{−2πia}) > 1` makes `Re W₀ > 0`, and `log W₀ + log(1 + W₀) = 2πi(1 − a)`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 QSeries.Analytic

/-- The facts on the analytic branch `W₀` used by the engine, for `0.95 ≤ a ≤ 1`. -/
lemma n76_h_W1_facts {a : ℝ} (h0 : 0.95 ≤ a) (h1 : a ≤ 1) :
    n76_h_W1 a ≠ 0 ∧ 0 ≤ (n76_h_W1 a).im ∧ 1 + n76_h_W1 a ≠ 0 ∧ 1 + 2 * n76_h_W1 a ≠ 0 ∧
      n53_vc_Vp a (Complex.log (n76_h_W1 a)) = 0 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set z : ℂ := 1 + 4 * cexp (-(2 * π * I * a)) with hz
  set S : ℂ := z ^ (1 / 2 : ℂ) with hS
  have hW : n76_h_W1 a = (-1 + S) / 2 := rfl
  -- `e^{−2πia} = cos θ − i sin θ` with `θ = 2π(1 − a) ∈ [0, π/10]`
  set θ : ℝ := 2 * π * (1 - a) with hθ
  have hθ0 : 0 ≤ θ := by simp only [θ]; nlinarith
  have hθ1 : θ ≤ π / 10 := by simp only [θ]; nlinarith
  have he : cexp (-(2 * π * I * a)) = cexp (θ * I) := by
    rw [show (θ : ℂ) * I = -(2 * π * I * a) + 2 * π * I by simp only [θ]; push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hzre : 1 < z.re := by
    simp only [z, he]
    rw [add_re, one_re, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  have hzim : 0 ≤ z.im := by
    simp only [z, he]
    rw [add_im, one_im, mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    norm_num; linarith
  have hS2 : S ^ 2 = z := by
    have := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
    simp only [S]; rw [one_div]; exact_mod_cast this
  have hSre : 1 < S.re := by
    simp only [S]; rw [one_div, Complex.cpow_inv_two_re]
    rw [Real.lt_sqrt zero_le_one]
    have := re_le_norm z
    linarith
  have hSim : 0 ≤ S.im := by
    simp only [S]; rw [one_div, Complex.cpow_inv_two_im_eq_sqrt hzim]
    exact Real.sqrt_nonneg _
  have hWre : 0 < (n76_h_W1 a).re := by
    rw [hW]; simp; linarith
  have hW0 : n76_h_W1 a ≠ 0 := fun h ↦ by rw [h] at hWre; simp at hWre
  have h1W : 0 < (1 + n76_h_W1 a).re := by rw [add_re, one_re]; linarith
  have h1W0 : 1 + n76_h_W1 a ≠ 0 := fun h ↦ by rw [h] at h1W; simp at h1W
  have h2W : 1 + 2 * n76_h_W1 a = S := by rw [hW]; ring
  refine ⟨hW0, by rw [hW]; simp; linarith, h1W0,
    by rw [h2W]; intro h; rw [h, zero_re] at hSre; linarith, ?_⟩
  -- `W(1 + W) = e^{iθ}`
  have hprod : n76_h_W1 a * (1 + n76_h_W1 a) = cexp (θ * I) := by
    rw [hW, ← he]
    have : (-1 + S) / 2 * (1 + (-1 + S) / 2) = (S ^ 2 - 1) / 4 := by ring
    rw [this, hS2]; simp only [z]; ring
  have harg1 : |arg (n76_h_W1 a)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hWre)
  have harg2 : |arg (1 + n76_h_W1 a)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl h1W)
  have hlog : Complex.log (n76_h_W1 a) + Complex.log (1 + n76_h_W1 a) = θ * I := by
    rw [← Complex.log_mul hW0 h1W0 ⟨by linarith [(abs_lt.1 harg1).1, (abs_lt.1 harg2).1],
      by linarith [(abs_lt.1 harg1).2, (abs_lt.1 harg2).2]⟩, hprod]
    apply Complex.log_exp <;> simp <;> linarith
  unfold n53_vc_Vp
  rw [Complex.exp_log hW0]
  have : (θ : ℂ) * I = -(2 * π * I * ((a : ℂ) - 1)) := by simp only [θ]; push_cast; ring
  linear_combination -hlog - this

/-- **Theorem 302** of v270, given Lemma P365. Uniformly for `0.95 ≤ a ≤ 1` and
`0 < arg x ≤ 60°`: `I((a − 1)/b) = n67_u_M a W₀ x·(1 + O(|x|))` with the analytic branch `W₀`.

Scope: the form of `n76_h_thm299`; Lemma P365 is the hypothesis `n76_h_P365`. Real `x`
(`arg x = 0`, the rate `2/|t|` from the height `−1` at `a = 1`) is not covered.
[formalises: v270 Theorem 302 (second form for 0 < arg x, given Lemma P365)] -/
theorem n76_h_thm302 (hP : n76_h_P365) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc (0.95 : ℝ) 1, ∀ x : ℂ, 0 < x.im → arg x ≤ π / 3 →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 3 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n76_h_W1 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n76_h_W1 a) x‖ := by
  obtain ⟨x₁, K, hx₁, hK⟩ := n76_h_main (by norm_num) le_rfl (by norm_num : (0 : ℝ) < 1 / 20)
    (fun _ ↦ π / 3) (fun _ ↦ le_rfl) n76_h_W1 (fun a ha ↦ n76_h_W1_facts ha.1 ha.2) hP
  exact ⟨K, x₁, hx₁, hK⟩

end MockTheta.N76
