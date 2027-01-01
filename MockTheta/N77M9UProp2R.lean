module

public import MockTheta.N62SProp2
public import MockTheta.N77M9UShiftR
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N62SProp2` for contours with `|α| < 90°`

The lemmas of `MockTheta.N62SProp2` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_uRadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of the real-`x` part of `MockTheta.N77M9V…` (names `n77_m9_uX` for
`n77_m9_vX`) for every real `x > 0`: `Ψ` is `n77_m9_uPsi` (`MockTheta.N77M9UDefs`) with
`c = min(½, Re(1/x)/2)`, so the conditions `½ < Re(1/x)` and `Re x < 1` are dropped.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 QSeries.Analytic

variable {x : ℂ} {δ : ℝ}

/-! ### The residues -/

lemma n77_m9_uRprod_exp (t : ℂ) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + cexp (t * ((j : ℂ) + 1))) =
      cexp (t * ((n : ℂ) * (n + 1) / 2)) * n43_poch t n := by
  induction n with
  | zero => simp [n43_poch]
  | succ n ih =>
    have e : 1 + cexp (t * ((n : ℂ) + 1)) =
        cexp (t * ((n : ℂ) + 1)) * (1 + cexp (-(((n : ℂ) + 1) * t))) := by
      rw [mul_one_add, ← Complex.exp_add, show t * ((n : ℂ) + 1) +
        -(((n : ℂ) + 1) * t) = 0 by ring, Complex.exp_zero, add_comm]
    have e2 : cexp (t * ((n : ℂ) * (n + 1) / 2)) * cexp (t * ((n : ℂ) + 1)) =
        cexp (t * (((n + 1 : ℕ) : ℂ) * ((n + 1 : ℕ) + 1) / 2)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [Finset.prod_range_succ, ih]
    unfold n43_poch
    rw [Finset.prod_range_succ, e, ← e2]
    push_cast; ring

lemma n77_m9_uRfac_ne {t : ℂ} {N : ℕ} (hN : N * ‖t‖ ≤ 1) {j : ℕ} (hj : j < N) :
    1 + cexp (t * ((j : ℂ) + 1)) ≠ 0 := by
  have h := n43_one_add_exp_ne (u := -(t * ((j : ℂ) + 1))) (by
    rw [norm_neg, norm_mul, mul_comm]
    have : ‖(j : ℂ) + 1‖ ≤ N := by
      rw [show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
      exact_mod_cast hj
    have := Real.pi_gt_three
    nlinarith [norm_nonneg t])
  rwa [neg_neg] at h

lemma n77_m9_uRpt_half (n : ℕ) :
    n62_s_pt x δ (n + 1 / 2) 0 = -(I * z9_b x / 2) - I * n * z9_b x := by
  rw [n62_s_pt]; push_cast; ring

/-- The exponential factor at the pole: `e^{−πiy_n² + πy_n/b}`. -/
lemma n77_m9_uRE_pole (h : n77_m9_uRadm x δ) (n : ℕ) :
    cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) +
        2 * π * (1 / (2 * z9_b x)) * n62_s_pt x δ (n + 1 / 2) 0) =
      cexp (-(n62_s_t x * ((n : ℂ) * (n + 1) / 2))) * cexp (-(n62_s_t x / 8)) *
        (cexp (-(π * I / 2)) * cexp (-(π * I)) ^ n) := by
  have hb := n77_m9_uRb_ne h
  have hb2 := n29_b_sq h.1
  rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hbb : (1 / (2 * z9_b x)) * z9_b x = 1 / 2 := by field_simp
  have hpt2 : n62_s_pt x δ (n + 1 / 2) 0 ^ 2 = -(((n : ℂ) + 1 / 2) ^ 2 * x) := by
    rw [n62_s_pt]; push_cast; ring_nf; rw [I_sq, hb2]; ring
  rw [hpt2, n62_s_pt, n62_s_t]
  push_cast
  linear_combination (-(2 * π * I * ((n : ℂ) + 1 / 2))) * hbb

/-! ### The transformation `H(s − iN) = (−1)^N·H(s)·D_N(w)` -/

lemma n77_m9_uRD_mul (t w : ℂ) (N : ℕ)
    (hne : ∀ j < N, 1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)) ≠ 0) :
    n43_D t w N * ∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2))) =
      cexp (-(N * w + t * N ^ 2 / 2)) := by
  induction N with
  | zero => simp [n43_D]
  | succ N ih =>
    rw [n43_D, Finset.prod_range_succ, Finset.prod_range_succ, ← n43_D]
    set ω := w + t * ((N : ℂ) + 1 - 1 / 2)
    have h1 := hne N (by omega)
    have h2 := n43_one_add_exp_neg_ne h1
    have hg : n43_g (cexp (-ω)) * (1 + cexp ω) = cexp (-ω) := by
      unfold n43_g
      have : cexp (-ω) * cexp ω = 1 := by rw [← Complex.exp_add]; simp
      rw [div_mul_eq_mul_div, div_eq_iff h2]
      linear_combination (cexp (-ω)) * this
    rw [show n43_D t w N * n43_g (cexp (-ω)) *
        ((∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)))) * (1 + cexp ω)) =
        (n43_D t w N * ∏ j ∈ Finset.range N, (1 + cexp (w + t * ((j : ℂ) + 1 - 1 / 2)))) *
          (n43_g (cexp (-ω)) * (1 + cexp ω)) by ring,
      ih fun j hj ↦ hne j (by omega), hg, ← Complex.exp_add]
    congr 1; simp only [ω]; push_cast; ring

/-- `w = 2πb·r·e^{−iδ}` lies on the line `e^{iα}ℝ`: `w·e^{−iα} = 2πr|b|`. -/
lemma n77_m9_uRw_line (h : n77_m9_uRadm x δ) (r : ℝ) :
    n29_w x (n62_s_pt x δ 0 r) * cexp (-(((arg x / 2 - δ : ℝ) : ℂ) * I)) =
      ((2 * π * r * ‖z9_b x‖ : ℝ) : ℂ) := by
  unfold n29_w n62_s_pt
  conv_lhs => rw [n77_m9_uRb_eq h]
  push_cast
  rw [show 2 * π * (‖z9_b x‖ * cexp ((arg x / 2 : ℂ) * I)) * (-(I * 0 * (‖z9_b x‖ *
      cexp ((arg x / 2 : ℂ) * I))) + r * cexp (-(δ * I))) * cexp (-((arg x / 2 - δ) * I)) =
      2 * π * r * ‖z9_b x‖ * (cexp ((arg x / 2 : ℂ) * I) * cexp (-(δ * I)) *
        cexp (-((arg x / 2 - δ) * I))) by ring, ← Complex.exp_add, ← Complex.exp_add]
  rw [show (arg x / 2 : ℂ) * I + -(δ * I) + -((arg x / 2 - δ) * I) = 0 by ring,
    Complex.exp_zero, mul_one]

/-! ### From the variable `y` to the variable `s = y/b` -/


lemma n77_m9_uRb_eg (h : n77_m9_uRadm x δ) :
    z9_b x * n62_s_eg x δ = ((‖z9_b x‖ : ℝ) : ℂ) * cexp (-(δ * I)) := by
  conv_lhs => rw [n77_m9_uRb_eq h]
  rw [n62_s_eg, n62_s_gam, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma n77_m9_uRpt_s (h : n77_m9_uRadm x δ) (r : ℝ) :
    n62_s_pt x δ 0 (‖z9_b x‖ * r) = z9_b x * (r * n62_s_eg x δ) := by
  rw [n62_s_pt, show z9_b x * (r * n62_s_eg x δ) = r * (z9_b x * n62_s_eg x δ) by ring,
    n77_m9_uRb_eg h]
  push_cast; ring

lemma n77_m9_uRw_s (h : n77_m9_uRadm x δ) (s : ℂ) :
    n29_w x (z9_b x * s) = I * n62_s_t x * s := by
  have hb2 := n29_b_sq h.1
  unfold n29_w n62_s_t
  rw [show 2 * π * z9_b x * (z9_b x * s) = 2 * π * (z9_b x ^ 2) * s by ring, hb2]
  ring_nf; rw [I_sq]; ring

/-- `e^{πs}/(1 + e^{2πs}) = 1/(2 cosh πs)`. -/
lemma n77_m9_uRker_cosh (s : ℂ) :
    cexp (π * s) / (1 + cexp (2 * π * s)) = 1 / (2 * Complex.cosh (π * s)) := by
  have h1 : cexp (2 * π * s) = cexp (π * s) * cexp (π * s) := by
    rw [← Complex.exp_add]; ring_nf
  have h2 : 2 * Complex.cosh (π * s) = cexp (π * s) + cexp (-(π * s)) := by
    rw [Complex.cosh]; ring
  have h3 : cexp (π * s) * cexp (-(π * s)) = 1 := by rw [← Complex.exp_add]; simp
  have he : cexp (π * s) ≠ 0 := Complex.exp_ne_zero _
  have key : 1 + cexp (π * s) * cexp (π * s) =
      cexp (π * s) * (cexp (π * s) + cexp (-(π * s))) := by linear_combination (-1 : ℂ) * h3
  rw [h2, h1, key, div_mul_cancel_left₀ he, one_div]

/-- `P·b·f_{1/(2b)}(bs) = e^{t/8}·H(s)`. -/
lemma n77_m9_uRPbf (h : n77_m9_uRadm x δ) (s : ℂ) :
    n33_P x * z9_b x * n77_m9_uf x (1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8) * n77_m9_uH x s := by
  have hb := n77_m9_uRb_ne h
  have hb2 := n29_b_sq h.1
  rw [n62_s_P_mul_b (n77_m9_uRx_ne h)]
  unfold n77_m9_uf n77_m9_uH
  have e1 : -(π * I * (z9_b x * s) ^ 2) + 2 * π * (1 / (2 * z9_b x)) * (z9_b x * s) =
      n62_s_t x * s ^ 2 / 2 + π * s := by
    unfold n62_s_t
    rw [show (z9_b x * s) ^ 2 = z9_b x ^ 2 * s ^ 2 by ring, hb2]
    field_simp
  have e2 : 2 * π * (z9_b x * s) / z9_b x = 2 * π * s := by field_simp
  rw [e1, e2, Complex.exp_add]
  have hk := n77_m9_uRker_cosh s
  calc n62_s_C0 x * cexp (n62_s_t x / 8) *
        (cexp (n62_s_t x * s ^ 2 / 2) * cexp (π * s) * n77_m9_uPsi x (z9_b x * s) /
          (1 + cexp (2 * π * s)))
      = cexp (n62_s_t x / 8) * (n62_s_C0 x * cexp (n62_s_t x * s ^ 2 / 2) *
          n77_m9_uPsi x (z9_b x * s)) * (cexp (π * s) / (1 + cexp (2 * π * s))) := by ring
    _ = _ := by rw [hk]; ring

/-- `P·q^{1/2}·b·f_{b + 1/(2b)}(bs) = e^{t/8 − t/2}·H₀(s)`. -/
lemma n77_m9_uRPbf0 (h : n77_m9_uRadm x δ) (s : ℂ) :
    n33_P x * QSeries.Modular.qOf (x / 2) * z9_b x *
        n77_m9_uf x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (n62_s_t x / 8 - n62_s_t x / 2) * n77_m9_uH0 x s := by
  have hb2 := n29_b_sq h.1
  have e1 : n77_m9_uf x (z9_b x + 1 / (2 * z9_b x)) (z9_b x * s) =
      cexp (I * n62_s_t x * s) * n77_m9_uf x (1 / (2 * z9_b x)) (z9_b x * s) := by
    unfold n77_m9_uf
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
  rw [e1, e2, n77_m9_uH0, sub_eq_add_neg, Complex.exp_add]
  have := n77_m9_uRPbf h s
  linear_combination (cexp (-(n62_s_t x / 2)) * cexp (I * n62_s_t x * s)) * this

/-- The change of variables `r = |b|·r′`: `∫ F(r·e^{−iδ}) e^{−iδ} dr = ∫ F(b·s)·b·e^{−iγ} dr′`,
`s = r′·e^{−iγ}`. -/
lemma n77_m9_uRcov (h : n77_m9_uRadm x δ) (F : ℂ → ℂ) :
    (∫ r : ℝ, F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      ∫ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) := by
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 (n77_m9_uRb_ne h)
  have hc := Measure.integral_comp_mul_left
    (fun r : ℝ ↦ F (n62_s_pt x δ 0 r) * cexp (-(δ * I))) ‖z9_b x‖
  rw [abs_of_pos (inv_pos.2 hbn), Complex.real_smul] at hc
  have e : ∀ r : ℝ, F (z9_b x * (r * n62_s_eg x δ)) * (z9_b x * n62_s_eg x δ) =
      ((‖z9_b x‖ : ℝ) : ℂ) * (F (n62_s_pt x δ 0 (‖z9_b x‖ * r)) * cexp (-(δ * I))) := by
    intro r; rw [n77_m9_uRpt_s h, n77_m9_uRb_eg h]; ring
  simp_rw [e]
  rw [integral_const_mul, hc]
  push_cast
  field_simp
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast hbn.ne')]
  simp_rw [mul_comm (cexp (-(↑δ * I)))]

end MockTheta.N77
