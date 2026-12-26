module

public import MockTheta.N67AProp2
public import MockTheta.N77M9VShiftI
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N67AProp2` for contours with `|α| < 90°`

The lemmas of `MockTheta.N67AProp2` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_vRadm`, `n77_m9_vIadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of `MockTheta.N77M9W…` (names `n77_m9_vX` for `n77_m9_X`) without the
condition `|x| ≤ ¼`: it is replaced by `Re x < 1` for real `x` and dropped for `Im x ≠ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62 MockTheta.N67

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 MockTheta.N62
  QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### The residues -/

/-- The exponential factor at the pole: `e^{−πiy_n² + πy_n/b}`. -/
lemma n77_m9_vIE_pole (h : n77_m9_vIadm x δ) (n : ℕ) :
    cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) =
      cexp (-(n62_s_t x * ((n : ℂ) * (n + 1) / 2))) * cexp (-(n62_s_t x / 8)) *
        (cexp (-(π * I / 2)) * cexp (-(π * I)) ^ n) := by
  have hb := n77_m9_vIb_ne h
  have hb2 := n77_m9_vIb_sq h
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hbb : (1 / (2 * z9_b x)) * z9_b x = 1 / 2 := by field_simp
  have hpt2 : n62_s_pt x δ (n + 1 / 2) 0 ^ 2 = -(((n : ℂ) + 1 / 2) ^ 2 * x) := by
    rw [n62_s_pt]; push_cast; ring_nf; rw [I_sq, hb2]; ring
  rw [hpt2, n62_s_pt, n62_s_t]
  push_cast
  linear_combination (-(2 * π * I * ((n : ℂ) + 1 / 2))) * hbb

/-! ### The transformation `H(s − iN) = (−1)^N·H(s)·D_N(w)` -/

/-- `w = 2πb·r·e^{−iδ}` lies on the line `e^{iα}ℝ`: `w·e^{−iα} = 2πr|b|`. -/
lemma n77_m9_vIw_line (h : n77_m9_vIadm x δ) (r : ℝ) :
    n29_w x (n62_s_pt x δ 0 r) * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
      ((2 * π * r * ‖z9_b x‖ : ℝ) : ℂ) := by
  unfold n29_w n62_s_pt
  conv_lhs => rw [n77_m9_vIb_eq h]
  push_cast
  rw [show 2 * π * (‖z9_b x‖ * cexp ((arg x / 2 : ℂ) * I)) * (-(I * 0 * (‖z9_b x‖ *
      cexp ((arg x / 2 : ℂ) * I))) + r * cexp (-(δ * I))) * cexp (-((arg x / 2 - δ) * I)) =
      2 * π * r * ‖z9_b x‖ * (cexp ((arg x / 2 : ℂ) * I) * cexp (-(δ * I)) *
        cexp (-((arg x / 2 - δ) * I))) by ring, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (arg x / 2 : ℂ) * I + -(δ * I) + -((arg x / 2 - δ) * I) = 0 by ring,
    Complex.exp_zero, mul_one]

/-! ### From the variable `y` to the variable `s = y/b` -/

lemma n77_m9_vIb_eg (h : n77_m9_vIadm x δ) :
    z9_b x * n62_s_eg x δ = ((‖z9_b x‖ : ℝ) : ℂ) * cexp (-(δ * I)) := by
  conv_lhs => rw [n77_m9_vIb_eq h]
  rw [n62_s_eg, n62_s_gam, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n77_m9_vIpt_s (h : n77_m9_vIadm x δ) (r : ℝ) :
    n62_s_pt x δ 0 (‖z9_b x‖ * r) = z9_b x * (r * n62_s_eg x δ) := by
  rw [n62_s_pt, show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring,
    n77_m9_vIb_eg h]
  push_cast; ring

lemma n77_m9_vIw_s (h : n77_m9_vIadm x δ) (s : ℂ) :
    n29_w x (z9_b x * s) = I * n62_s_t x * s := by
  have hb2 := n77_m9_vIb_sq h
  unfold n29_w n62_s_t
  rw [show 2 * π * z9_b x * (z9_b x * s) = 2 * π * (z9_b x ^ 2) * s by ring, hb2]
  ring_nf; rw [I_sq]; ring

/-- `P·b·f_{1/(2b)}(bs) = e^{t/8}·H(s)`. -/
lemma n77_m9_vIPbf (h : n77_m9_vIadm x δ) (s : ℂ) :
    n33_P x * z9_b x * n67_a_f x (1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8) * n67_a_H x s := by
  have hb := n77_m9_vIb_ne h
  have hb2 := n77_m9_vIb_sq h
  rw [n62_s_P_mul_b (n77_m9_vIx_ne h)]
  unfold n67_a_f n67_a_H
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + π * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2, Complex.exp_add]
  have hk := n77_m9_vRker_cosh s
  calc n62_s_C0 x * cexp (n62_s_t x / 8) *
        (cexp (n62_s_t x * s ^ 2 / 2) * cexp (π * s) * n34_e_iPhi x (z9_b x * s) /
          (1 + cexp (2 * π * s)))
      = cexp (n62_s_t x / 8) * (n62_s_C0 x * cexp (n62_s_t x * s ^ 2 / 2) *
          n34_e_iPhi x (z9_b x * s)) * (cexp (π * s) / (1 + cexp (2 * π * s))) := by ring
    _ = _ := by rw [hk]; ring

/-- `P·q^{1/2}·b·f_{b + 1/(2b)}(bs) = e^{t/8 − t/2}·H₀(s)`. -/
lemma n77_m9_vIPbf0 (h : n77_m9_vIadm x δ) (s : ℂ) :
    n33_P x * QSeries.Modular.qOf (x / 2) * z9_b x *
        n67_a_f x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8 - n62_s_t x / 2) * n67_a_H0 x s := by
  have hb2 := n77_m9_vIb_sq h
  have e1 : n67_a_f x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (I * n62_s_t x * s) * n67_a_f x (1 / (2 * z9_b x)) (z9_b x * s) := by
    unfold n67_a_f
    rw [show -(π * I * (z9_b x * s) ^ 2) + 2 * π * (z9_b x + 1 / (2 * z9_b x)) * (z9_b x * s) =
        (-(π * I * (z9_b x * s) ^ 2) + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s)) +
          I * n62_s_t x * s by
      unfold n62_s_t
      rw [show 2 * π * (z9_b x + 1 / (2 * z9_b x)) * (z9_b x * s) =
        2 * π * (z9_b x ^ 2) * s + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s) by ring, hb2]
      ring_nf; rw [I_sq]; ring, Complex.exp_add]
    ring
  have e2 : QSeries.Modular.qOf (x / 2) = cexp (-(n62_s_t x / 2)) := by
    rw [QSeries.Modular.qOf, n62_s_t]; congr 1; ring
  rw [e1, e2, n67_a_H0, sub_eq_add_neg, Complex.exp_add]
  have := n77_m9_vIPbf h s
  linear_combination (cexp (-(n62_s_t x / 2)) * cexp (I * n62_s_t x * s)) * this

/-- The change of variables `r = |b|·r′`: `∫ F(r·e^{−iδ}) e^{−iδ} dr = ∫ F(b·s)·b·e^{−iγ} dr′`,
`s = r′·e^{−iγ}`. -/
lemma n77_m9_vIcov (h : n77_m9_vIadm x δ) (F : ℂ → ℂ) :
    (∫ r : ℝ, F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      ∫ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) := by
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 (n77_m9_vIb_ne h)
  have hc := Measure.integral_comp_mul_left
    (fun r : ℝ ↦ F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) ‖z9_b x‖
  rw [abs_of_pos (inv_pos.2 hbn), Complex.real_smul] at hc
  have e : ∀ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) =
      ((‖z9_b x‖ : ℝ) : ℂ) * (F (n62_s_pt x δ 0 (‖z9_b x‖ * r)) * cexp (-(δ * I))) := by
    intro r; rw [n77_m9_vIpt_s h, n77_m9_vIb_eg h]; ring
  simp_rw [e]
  rw [integral_const_mul, hc]
  push_cast
  field_simp
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hbn.ne')]
  simp_rw [mul_comm (cexp (-(↑δ * I)))]

end MockTheta.N77
