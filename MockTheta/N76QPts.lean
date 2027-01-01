module

public import MockTheta.N76QRoot
import Mathlib.Tactic

/-!
# v229 Lemma P296 (b): enclosures of `P_±`

The solutions of `f(w) = v₀` in the discs `|w − c_±| ≤ 2³¹/2⁶⁴` around explicit centres `c_±`
(`n76_q_rootOK`, checked by the kernel) lie in `G′`, with `Im > 0` resp. `Im < 0`, so they are
`P₊` resp. `P₋` (`n76_q_ident_p`, `n76_q_ident_m`). Hence `|P̂_± − (given value)| ≤ 3·10⁻¹⁰`
(`n76_q_Pp_val`, `n76_q_Pm_val`), and the distances of `P̂_±` from the two lines.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-- The radius `2³¹` (in units of `2⁻⁶⁴`) of the discs around `c_±`. -/
def n76_q_rS : ℤ := 2147483648

/-- The ball of `P₊`. -/
def n76_q_PpB : CBall := ⟨6625887947771658239, 6911823218948966146, n76_q_rS⟩

/-- The ball of `P₋`. -/
def n76_q_PmB : CBall := ⟨-26188647025809278710, -3099842217975933878, n76_q_rS⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_q_okP : n76_q_rootOK 6625887947771658239 6911823218948966146 n76_q_rS
    12683439813760362496 91 12683439813760362496 91 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_q_okM : n76_q_rootOK (-26188647025809278710) (-3099842217975933878) n76_q_rS
    15594918044007155712 204 15594918044007155712 204 = true := by
  decide +kernel

lemma n76_q_cb_bounds {re im : ℤ} {z : ℂ}
    (hz : z ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((n76_q_rS : ℝ) / S)) :
    |z.re - (re : ℝ) / S| ≤ (n76_q_rS : ℝ) / S ∧ |z.im - (im : ℝ) / S| ≤ (n76_q_rS : ℝ) / S := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 := (Complex.abs_re_le_norm _).trans hz
  have h2 := (Complex.abs_im_le_norm _).trans hz
  simp only [sub_re, sub_im, c] at h1 h2
  exact ⟨h1, h2⟩

lemma n76_q_S_val : (S : ℝ) = 18446744073709551616 := by norm_num [S]

lemma n76_q_rS_val : (n76_q_rS : ℝ) = 2147483648 := by norm_num [n76_q_rS]

lemma n76_q_Pp_close : ‖n76_o_Pp - CBall.c ⟨6625887947771658239, 6911823218948966146, 0⟩‖ ≤
    (n76_q_rS : ℝ) / S := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hb := fun z hz ↦ n76_q_cb_bounds (re := 6625887947771658239) (im := 6911823218948966146)
    (z := z) hz
  obtain ⟨w, hw, hfw⟩ := n76_q_rootOK_sound (by norm_num [n76_q_rS]) n76_q_okP fun z hz ↦ by
    obtain ⟨h1, -⟩ := hb z hz
    rw [abs_le, n76_q_S_val, n76_q_rS_val] at h1
    simp only [n71_b_strip, mem_ofPred_eq]
    constructor <;> push_cast at h1 ⊢ <;> norm_num at h1 <;> linarith [h1.1, h1.2]
  obtain ⟨h1, h2⟩ := hb w hw
  rw [abs_le, n76_q_S_val, n76_q_rS_val] at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  have hG : w ∈ n75_c2_G := by
    simp only [n75_c2_G, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have := n76_q_ident_p hG hfw (by linarith)
  rw [← this, ← dist_eq_norm]
  exact hw

lemma n76_q_Pm_close : ‖n76_o_Pm - CBall.c ⟨-26188647025809278710, -3099842217975933878, 0⟩‖ ≤
    (n76_q_rS : ℝ) / S := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d6
  have hb := fun z hz ↦ n76_q_cb_bounds (re := -26188647025809278710)
    (im := -3099842217975933878) (z := z) hz
  obtain ⟨w, hw, hfw⟩ := n76_q_rootOK_sound (by norm_num [n76_q_rS]) n76_q_okM fun z hz ↦ by
    obtain ⟨h1, -⟩ := hb z hz
    rw [abs_le, n76_q_S_val, n76_q_rS_val] at h1
    simp only [n71_b_strip, mem_ofPred_eq]
    constructor <;> push_cast at h1 ⊢ <;> norm_num at h1 <;> linarith [h1.1, h1.2]
  obtain ⟨h1, h2⟩ := hb w hw
  rw [abs_le, n76_q_S_val, n76_q_rS_val] at h1 h2
  push_cast at h1 h2
  norm_num at h1 h2
  have hG : w ∈ n75_c2_G := by
    simp only [n75_c2_G, mem_ofPred_eq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have := n76_q_ident_m hG hfw (by linarith)
  rw [← this, ← dist_eq_norm]
  exact hw

lemma n76_q_mem_Pp : Mem n76_o_Pp n76_q_PpB := by
  have := n76_q_Pp_close; unfold Mem; simpa [n76_q_PpB, c] using this

lemma n76_q_mem_Pm : Mem n76_o_Pm n76_q_PmB := by
  have := n76_q_Pm_close; unfold Mem; simpa [n76_q_PmB, c] using this

/-- Real and imaginary parts of `P_±` to `1.2·10⁻¹⁰`. -/
lemma n76_q_P_bounds :
    |n76_o_Pp.re - 6625887947771658239 / 18446744073709551616| ≤ 1.17e-10 ∧
    |n76_o_Pp.im - 6911823218948966146 / 18446744073709551616| ≤ 1.17e-10 ∧
    |n76_o_Pm.re - (-26188647025809278710) / 18446744073709551616| ≤ 1.17e-10 ∧
    |n76_o_Pm.im - (-3099842217975933878) / 18446744073709551616| ≤ 1.17e-10 := by
  have hp := n76_q_Pp_close
  have hm := n76_q_Pm_close
  have a1 := (Complex.abs_re_le_norm _).trans hp
  have a2 := (Complex.abs_im_le_norm _).trans hp
  have a3 := (Complex.abs_re_le_norm _).trans hm
  have a4 := (Complex.abs_im_le_norm _).trans hm
  simp only [sub_re, sub_im, c] at a1 a2 a3 a4
  rw [n76_q_S_val, n76_q_rS_val] at a1 a2 a3 a4
  push_cast at a1 a2 a3 a4
  refine ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3.trans (by norm_num),
    a4.trans (by norm_num)⟩

/-- **Lemma P296 (b)**, the values: `|P̂₊ − (1.929986432176 + 0.374690687491i)| ≤ 3·10⁻¹⁰`. -/
theorem n76_q_Pp_val :
    ‖n76_o_Pp + π / 2 - (1.929986432176 + 0.374690687491 * I)‖ ≤ 3e-10 := by
  obtain ⟨a1, a2, -, -⟩ := n76_q_P_bounds
  have hpi := Real.pi_gt_d20
  have hpi' := Real.pi_lt_d20
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im]
  rw [abs_le] at a1 a2
  norm_num at a1 a2 ⊢
  refine (add_le_add (abs_le.2 ⟨?_, ?_⟩ : |_| ≤ (1.5e-10 : ℝ))
    (abs_le.2 ⟨?_, ?_⟩ : |_| ≤ (1.5e-10 : ℝ))).trans (by norm_num) <;>
    linarith [a1.1, a1.2, a2.1, a2.2]

/-- **Lemma P296 (b)**, the values: `|P̂₋ − (0.151106926803 − 0.168042783355i)| ≤ 3·10⁻¹⁰`. -/
theorem n76_q_Pm_val :
    ‖n76_o_Pm + π / 2 - (0.151106926803 - 0.168042783355 * I)‖ ≤ 3e-10 := by
  obtain ⟨-, -, a1, a2⟩ := n76_q_P_bounds
  have hpi := Real.pi_gt_d20
  have hpi' := Real.pi_lt_d20
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
    mul_re, mul_im, I_re, I_im]
  rw [abs_le] at a1 a2
  norm_num at a1 a2 ⊢
  refine (add_le_add (abs_le.2 ⟨?_, ?_⟩ : |_| ≤ (1.5e-10 : ℝ))
    (abs_le.2 ⟨?_, ?_⟩ : |_| ≤ (1.5e-10 : ℝ))).trans (by norm_num) <;>
    linarith [a1.1, a1.2, a2.1, a2.2]

end MockTheta.N76
