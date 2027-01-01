module

public import MockTheta.N77A9KTree
import Mathlib.Tactic

/-!
# The inequalities (I) and (I′) of v121 on the ray `α = 7/5`

The analogue of v122 Lemma P103 (`MockTheta.N74KP103`) for the ray `arg x = ε = π/2 − 7/5`
(`α = 7/5` in v116; `s = sin ε = cos(7/5) = 0.16997`, `z = t̂ = e^{−7i/5}`), with
`g₁(b) = −∫₀^b log|1 − e^{−uz}| du`, `g₂(a) = −∫₀^a log|1 + e^{−uz}| du`:

* (I) `Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b) ≤ 0.82` for `a ≥ 0.4`, `b ≥ 0`;
* (I′) `J₁(a) = −(s/2)a² − g₁(a) + g₁(2a) ≤ 0.4` and `J₂(a) = −(s/2)a² − g₂(a) + g₁(2a) ≤ 2`
  for `a ≥ 0`.

Proof as in v122: the cells of `MockTheta.N77A9KTree` cover `[0.4, 36.4] × [0, 36]` resp.
`[0, 16]` (the bounds (b), (c), (e) of v122 in `MockTheta.N77A9KCell`, the enclosures of the
tables in ball arithmetic, all checked by `decide +kernel`); outside, (d): `g₁, g₂ ≤ π²/(6s)`
and `a² − ab + b²/2 ≥ 0.19(a² + b²)`; and for `a ≥ 16` the tails of (e).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

lemma n77_a9_k_s_num : 0.16996 ≤ n77_a9_k_s ∧ n77_a9_k_s ≤ 0.16997 := by
  obtain ⟨h1, h2⟩ := n77_a9_k_s_bounds
  simp only [n77_a9_k_sLo, n77_a9_k_sHi, S] at h1 h2
  constructor
  · refine le_trans ?_ h1; norm_num
  · refine h2.trans ?_; norm_num

lemma n77_a9_k_pi_sq_div : π ^ 2 / (6 * n77_a9_k_s) ≤ 9.7 := by
  have hs := n77_a9_k_s_num
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma n77_a9_k_g1_lep {b : ℝ} (hb : 0 ≤ b) : n74_k_g1 n77_a9_k_z b ≤ π ^ 2 / (6 * n77_a9_k_s) := by
  have := n74_k_g_le (η := 1) (by simp) n77_a9_k_zre_pos hb
  rwa [← n77_a9_k_g1_eqp, n77_a9_k_z_re] at this

lemma n77_a9_k_g2_lep {a : ℝ} (ha : 0 ≤ a) : n74_k_g2 n77_a9_k_z a ≤ π ^ 2 / (6 * n77_a9_k_s) := by
  have := n74_k_g_le (η := -1) (by simp) n77_a9_k_zre_pos ha
  rwa [← n77_a9_k_g2_eqp, n77_a9_k_z_re] at this

/-- **(d)**: outside the square. -/
lemma n77_a9_k_Lam_out {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1296 ≤ a ^ 2 + b ^ 2) :
    n77_a9_k_Lam a b ≤ 0.82 := by
  have hs := n77_a9_k_s_num
  have h1 := n77_a9_k_g1_lep hb
  have h2 := n77_a9_k_g2_lep ha
  have hq : 0.19 * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
    nlinarith [sq_nonneg (0.9 * a - 5 / 9 * b), sq_nonneg b]
  have hP := n77_a9_k_pi_sq_div
  have : n77_a9_k_s / 2 * (0.19 * 1296) ≤ n77_a9_k_s / 2 * (a ^ 2 - a * b + b ^ 2 / 2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
  unfold n77_a9_k_Lam
  nlinarith

/-- **v122 Lemma P103 (I)**. -/
theorem n77_a9_k_P103_I {a b : ℝ} (ha : 0.4 ≤ a) (hb : 0 ≤ b) : n77_a9_k_Lam a b ≤ 0.82 := by
  by_cases hin : a ≤ 36.4 ∧ b ≤ 36
  · have h := n77_a9_k_chkL_spec n77_a9_k_T1_valid n77_a9_k_T2_valid n77_a9_k_TD_valid
      n77_a9_k_TI_valid
      n77_a9_k_tL n77_a9_k_tL_ok (a := a) (b := b)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; norm_num at ha ⊢; linarith)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; norm_num at hin ⊢; linarith)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; linarith)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; norm_num at hin ⊢; linarith)
    have : ((41 / 50 : ℚ) : ℝ) = 0.82 := by norm_num
    rwa [this] at h
  · refine n77_a9_k_Lam_out (by linarith) hb ?_
    rw [not_and_or] at hin
    rcases hin with h | h <;> push Not at h <;> nlinarith

lemma n77_a9_k_D_le_tail {u : ℝ} (hu : 16 ≤ u) : n74_k_D n77_a9_k_s u ≤ 0.2 := by
  have hs := n77_a9_k_s_num
  set y := Real.exp (-(n77_a9_k_s * u))
  have hx : 2.318 ≤ n77_a9_k_s * u := by nlinarith
  have hy0 : 0 < y := Real.exp_pos _
  have hey : Real.exp (n77_a9_k_s * u) * y = 1 := by
    simp only [y]; rw [← Real.exp_add]; simp
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ n77_a9_k_s * u)
  have hy : y ≤ 0.1666 := by nlinarith
  -- `−log(1 − y) ≤ y/(1 − y)`
  have hl := Real.log_le_sub_one_of_pos (one_div_pos.2 (by linarith) : 0 < 1 / (1 - y))
  rw [one_div, Real.log_inv] at hl
  unfold n74_k_D
  have : (1 - y)⁻¹ - 1 ≤ 0.2 := by
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
  linarith

/-- **v122 Lemma P103 (I′), `J₁`**. -/
theorem n77_a9_k_P103_J1 {a : ℝ} (ha : 0 ≤ a) : n77_a9_k_J1 a ≤ 0.4 := by
  by_cases hin : a ≤ 16
  · have h := n77_a9_k_chkJ_spec (j2 := false) n77_a9_k_T1_valid n77_a9_k_T2_valid n77_a9_k_TD_valid
      n77_a9_k_TI_valid n77_a9_k_tJ1 n77_a9_k_tJ1_ok (a := a)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; linarith)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; norm_num at hin ⊢; linarith)
    have : ((2 / 5 : ℚ) : ℝ) = 0.4 := by norm_num
    simpa [n77_a9_k_Jsel, this] using h
  · push Not at hin
    have hs := n77_a9_k_s_num
    have hz := n77_a9_k_zre_pos
    have L := n74_k_g_lip (η := 1) (by simp) hz (by linarith : 0 < a) (by linarith : a ≤ 2 * a)
    rw [← n77_a9_k_g1_eqp, n77_a9_k_z_re] at L
    have hD := n77_a9_k_D_le_tail hin.le
    have h1 := (abs_le.1 L).2
    have h2 : (2 * a - a) * n74_k_D n77_a9_k_s a ≤ a * 0.2 := by
      rw [show 2 * a - a = a by ring]; exact mul_le_mul_of_nonneg_left hD (by linarith)
    unfold n77_a9_k_J1
    nlinarith

/-- **v122 Lemma P103 (I′), `J₂`**. -/
theorem n77_a9_k_P103_J2 {a : ℝ} (ha : 0 ≤ a) : n77_a9_k_J2 a ≤ 2 := by
  by_cases hin : a ≤ 16
  · have h := n77_a9_k_chkJ_spec (j2 := true) n77_a9_k_T1_valid n77_a9_k_T2_valid n77_a9_k_TD_valid
      n77_a9_k_TI_valid n77_a9_k_tJ2 n77_a9_k_tJ2_ok (a := a)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; linarith)
      (by simp [n77_a9_k_pt, n77_a9_k_U]; norm_num at hin ⊢; linarith)
    have : ((2 / 1 : ℚ) : ℝ) = 2 := by norm_num
    simpa [n77_a9_k_Jsel, this] using h
  · push Not at hin
    have hs := n77_a9_k_s_num
    have h1 := n74_k_neg_g_le (η := -1) (by simp) n77_a9_k_zre_pos ha
    rw [← n77_a9_k_g2_eqp] at h1
    have h2 := n77_a9_k_g1_lep (by linarith : (0 : ℝ) ≤ 2 * a)
    have hP := n77_a9_k_pi_sq_div
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    unfold n77_a9_k_J2
    nlinarith

/-- **Lemma P103 on the ray `α = 7/5`.** (I) `Λ(a, b) ≤ 0.82` for all `a ≥ 0.4`, `b ≥ 0`;
(I′) `J₁(a) ≤ 0.4` and `J₂(a) ≤ 2` for all `a ≥ 0`, with `Λ`, `J₁`, `J₂` built from `g₁`, `g₂` at
`z = e^{−7i/5}` (`n77_a9_k_Lam`, `n77_a9_k_J1`, `n77_a9_k_J2`). -/
theorem n77_a9_k_P103 :
    (∀ a b : ℝ, 0.4 ≤ a → 0 ≤ b → n77_a9_k_Lam a b ≤ 0.82) ∧
      ∀ a : ℝ, 0 ≤ a → n77_a9_k_J1 a ≤ 0.4 ∧ n77_a9_k_J2 a ≤ 2 :=
  ⟨fun _ _ ha hb ↦ n77_a9_k_P103_I ha hb, fun _ ha ↦ ⟨n77_a9_k_P103_J1 ha, n77_a9_k_P103_J2 ha⟩⟩

end MockTheta.N77
