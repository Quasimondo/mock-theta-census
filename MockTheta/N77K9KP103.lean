module

public import MockTheta.N77K9KTree
import Mathlib.Tactic

/-!
# The inequalities (I) and (I′) of v121 on the ray `α = 3/2`, off the band `3.3 < a < 5`

The analogue of v122 Lemma P103 (`MockTheta.N74KP103`) for the ray `arg x = ε = π/2 − 3/2`
(`α = 3/2` in v116; `s = sin ε = cos(3/2) = 0.070737`, `z = t̂ = e^{−3i/2}`), with
`g₁(b) = −∫₀^b log|1 − e^{−uz}| du`, `g₂(a) = −∫₀^a log|1 + e^{−uz}| du`:

* (I) off the band: `Λ(a, b) = −(s/2)(a² − ab + b²/2) + g₂(a) + g₁(b) ≤ 0.95` for `b ≥ 0` and
  `0.4 ≤ a ≤ 3.3` or `a ≥ 5`;
* (I′) `J₁(a) = −(s/2)a² − g₁(a) + g₁(2a) ≤ 0.5` and `J₂(a) = −(s/2)a² − g₂(a) + g₁(2a) ≤ 1.465`
  for `a ≥ 0`.

On this ray (I) fails in the band: `sup Λ = 1.2348` at `a = 4`, `b ≈ 1.2`, above
`Cl₂·cos ε = 1.0124`. Proof as in v122: the cells of `MockTheta.N77K9KTree` cover
`[0.4, 3.3] × [0, 87)`, `[5, 107.4] × [0, 102.4]` resp. `[0, 40]` (all checked by
`decide +kernel`); outside, (d): `g₁, g₂ ≤ π²/(6s)` and `a² − ab + b²/2 ≥ 0.19(a² + b²)`; and for
`a ≥ 40` the tails of (e).
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

lemma n77_k9_k_s_num : 0.070737 ≤ n77_k9_k_s ∧ n77_k9_k_s ≤ 0.0707373 := by
  obtain ⟨h1, h2⟩ := n77_k9_k_s_bounds
  simp only [n77_k9_k_sLo, n77_k9_k_sHi, S] at h1 h2
  constructor
  · refine le_trans ?_ h1; norm_num
  · refine h2.trans ?_; norm_num

lemma n77_k9_k_pi_sq_div : π ^ 2 / (6 * n77_k9_k_s) ≤ 23.26 := by
  have hs := n77_k9_k_s_num
  have hp := Real.pi_lt_d4
  have hp0 := Real.pi_pos
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma n77_k9_k_g1_lep {b : ℝ} (hb : 0 ≤ b) : n74_k_g1 n77_k9_k_z b ≤ π ^ 2 / (6 * n77_k9_k_s) := by
  have := n74_k_g_le (η := 1) (by simp) n77_k9_k_zre_pos hb
  rwa [← n77_k9_k_g1_eqp, n77_k9_k_z_re] at this

lemma n77_k9_k_g2_lep {a : ℝ} (ha : 0 ≤ a) : n74_k_g2 n77_k9_k_z a ≤ π ^ 2 / (6 * n77_k9_k_s) := by
  have := n74_k_g_le (η := -1) (by simp) n77_k9_k_zre_pos ha
  rwa [← n77_k9_k_g2_eqp, n77_k9_k_z_re] at this

/-- **(d)**: far out, with a quadratic decay. -/
lemma n77_k9_k_Lam_out {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 7500 ≤ a ^ 2 + b ^ 2) :
    n77_k9_k_Lam a b ≤ 0.98 - 0.000001 * (a ^ 2 + b ^ 2) := by
  have hs := n77_k9_k_s_num
  have h1 := n77_k9_k_g1_lep hb
  have h2 := n77_k9_k_g2_lep ha
  have hq : 0.19 * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
    nlinarith [sq_nonneg (0.9 * a - 5 / 9 * b), sq_nonneg b]
  have hP := n77_k9_k_pi_sq_div
  have : n77_k9_k_s / 2 * (0.19 * (a ^ 2 + b ^ 2)) ≤
      n77_k9_k_s / 2 * (a ^ 2 - a * b + b ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hq (by linarith)
  unfold n77_k9_k_Lam
  nlinarith

lemma n77_k9_k_col (b : ℝ) (hb0 : 0 ≤ b) (hb : b < 87) : ∃ k : ℕ, k < 30 ∧
    n77_k9_k_pt (59392 * k) ≤ b ∧ b ≤ n77_k9_k_pt (59392 * k + 59392) := by
  refine ⟨⌊b / 2.9⌋₊, ?_, ?_, ?_⟩
  · have : b / 2.9 < 30 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    exact (Nat.floor_lt (by positivity)).2 (by exact_mod_cast this)
  · have h := Nat.floor_le (show 0 ≤ b / 2.9 by positivity)
    simp only [n77_k9_k_pt, n77_k9_k_U]; push_cast
    rw [le_div_iff₀ (by norm_num)] at h
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  · have h := Nat.lt_floor_add_one (b / 2.9)
    simp only [n77_k9_k_pt, n77_k9_k_U]; push_cast
    rw [div_lt_iff₀ (by norm_num)] at h
    rw [le_div_iff₀ (by norm_num)]; nlinarith

/-- **v122 Lemma P103 (I) off the band**, on the covered region. -/
theorem n77_k9_k_P103_I_in {a b : ℝ} (ha : 0.4 ≤ a) (hb : 0 ≤ b)
    (hab : (a ≤ 3.3 ∧ b < 87) ∨ (5 ≤ a ∧ a ≤ 107.4 ∧ b ≤ 102.4)) : n77_k9_k_Lam a b ≤ 0.95 := by
  have e : ((19 / 20 : ℚ) : ℝ) = 0.95 := by norm_num
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨k, hk, hk1, hk2⟩ := n77_k9_k_col b hb h2
    have h := n77_k9_k_chkL_spec n77_k9_k_T1_valid n77_k9_k_T2_valid n77_k9_k_TD_valid
      n77_k9_k_TI_valid _ (n77_k9_k_tC_ok hk) (a := a) (b := b)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at ha ⊢; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at h1 ⊢; linarith) hk1 hk2
    rwa [e] at h
  · have h := n77_k9_k_chkL_spec n77_k9_k_T1_valid n77_k9_k_T2_valid n77_k9_k_TD_valid
      n77_k9_k_TI_valid n77_k9_k_tR n77_k9_k_tR_ok (a := a) (b := b)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at h1 ⊢; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at h2 ⊢; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at h3 ⊢; linarith)
    rwa [e] at h

/-- **v122 Lemma P103 (I) off the band**, with a quadratic decay:
`Λ(a, b) ≤ 0.98 − 10⁻⁶(a² + b²)` for `b ≥ 0` and `0.4 ≤ a ≤ 3.3` or `a ≥ 5`. -/
theorem n77_k9_k_P103_I {a b : ℝ} (ha : 0.4 ≤ a) (hb : 0 ≤ b) (hband : a ≤ 3.3 ∨ 5 ≤ a) :
    n77_k9_k_Lam a b ≤ 0.98 - 0.000001 * (a ^ 2 + b ^ 2) := by
  by_cases hin : (a ≤ 3.3 ∧ b < 87) ∨ (5 ≤ a ∧ a ≤ 107.4 ∧ b ≤ 102.4)
  · have h := n77_k9_k_P103_I_in ha hb hin
    have hq : a ^ 2 + b ^ 2 ≤ 22100 := by
      rcases hin with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> nlinarith
    linarith
  · refine n77_k9_k_Lam_out (by linarith) hb ?_
    rcases hband with h | h
    · have : 87 ≤ b := by
        by_contra hc; push Not at hc; exact hin (Or.inl ⟨h, hc⟩)
      nlinarith
    · have : 107.4 < a ∨ 102.4 < b := by
        by_contra hc; push Not at hc; exact hin (Or.inr ⟨h, hc.1, hc.2⟩)
      rcases this with h' | h' <;> nlinarith

lemma n77_k9_k_D_le_tail {u : ℝ} (hu : 40 ≤ u) : n74_k_D n77_k9_k_s u ≤ 0.2 := by
  have hs := n77_k9_k_s_num
  set y := Real.exp (-(n77_k9_k_s * u))
  have hx : 2.829 ≤ n77_k9_k_s * u := by nlinarith
  have hy0 : 0 < y := Real.exp_pos _
  have hey : Real.exp (n77_k9_k_s * u) * y = 1 := by
    simp only [y]; rw [← Real.exp_add]; simp
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ n77_k9_k_s * u)
  have hy : y ≤ 0.1666 := by nlinarith
  -- `−log(1 − y) ≤ y/(1 − y)`
  have hl := Real.log_le_sub_one_of_pos (one_div_pos.2 (by linarith) : 0 < 1 / (1 - y))
  rw [one_div, Real.log_inv] at hl
  unfold n74_k_D
  have : (1 - y)⁻¹ - 1 ≤ 0.2 := by
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]; linarith
  linarith

/-- **v122 Lemma P103 (I′), `J₁`**. -/
theorem n77_k9_k_P103_J1 {a : ℝ} (ha : 0 ≤ a) : n77_k9_k_J1 a ≤ 0.5 := by
  by_cases hin : a ≤ 40
  · have h := n77_k9_k_chkJ_spec (j2 := false) n77_k9_k_T1_valid n77_k9_k_T2_valid
      n77_k9_k_TD_valid n77_k9_k_TI_valid n77_k9_k_tJ1 n77_k9_k_tJ1_ok (a := a)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at hin ⊢; linarith)
    simp only [n77_k9_k_Jsel, Bool.false_eq_true, ↓reduceIte] at h
    have e : ((1 / 2 : ℚ) : ℝ) = 0.5 := by norm_num
    rw [e] at h; exact h
  · push Not at hin
    have hs := n77_k9_k_s_num
    have hz := n77_k9_k_zre_pos
    have L := n74_k_g_lip (η := 1) (by simp) hz (by linarith : 0 < a) (by linarith : a ≤ 2 * a)
    rw [← n77_k9_k_g1_eqp, n77_k9_k_z_re] at L
    have hD := n77_k9_k_D_le_tail hin.le
    have h1 := (abs_le.1 L).2
    have h2 : (2 * a - a) * n74_k_D n77_k9_k_s a ≤ a * 0.2 := by
      rw [show 2 * a - a = a by ring]; exact mul_le_mul_of_nonneg_left hD (by linarith)
    unfold n77_k9_k_J1
    nlinarith

/-- **v122 Lemma P103 (I′), `J₂`**. -/
theorem n77_k9_k_P103_J2 {a : ℝ} (ha : 0 ≤ a) : n77_k9_k_J2 a ≤ 1.465 := by
  by_cases hin : a ≤ 40
  · have h := n77_k9_k_chkJ_spec (j2 := true) n77_k9_k_T1_valid n77_k9_k_T2_valid
      n77_k9_k_TD_valid n77_k9_k_TI_valid n77_k9_k_tJ2 n77_k9_k_tJ2_ok (a := a)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; linarith)
      (by simp [n77_k9_k_pt, n77_k9_k_U]; norm_num at hin ⊢; linarith)
    simp only [n77_k9_k_Jsel, ↓reduceIte] at h
    have e : ((293 / 200 : ℚ) : ℝ) = 1.465 := by norm_num
    rw [e] at h; exact h
  · push Not at hin
    have hs := n77_k9_k_s_num
    have h1 := n74_k_neg_g_le (η := -1) (by simp) n77_k9_k_zre_pos ha
    rw [← n77_k9_k_g2_eqp] at h1
    have h2 := n77_k9_k_g1_lep (by linarith : (0 : ℝ) ≤ 2 * a)
    have hP := n77_k9_k_pi_sq_div
    have hl : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hq : 40 * (n77_k9_k_s / 2 * 40 - 0.6932) ≤ a * (n77_k9_k_s / 2 * a - 0.6932) := by
      have h3 : 0 ≤ (a - 40) * (n77_k9_k_s / 2 * (a + 40) - 0.6932) :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    unfold n77_k9_k_J2
    nlinarith

end MockTheta.N77
