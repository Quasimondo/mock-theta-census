module

public import MockTheta.N77R13Saddle
public import QSeries.Analytic.RaySumFormula
import Mathlib.Tactic

/-!
# v281 Lemma P391: growth of `F_r`, the cone geometry and the kernel decay

* `n77_r13_F_le`: `|F_r(z)| ≤ exp(1/(1 − |q|))·exp(−k²Re(tz²)/2)` for `Re(tz) ≥ 0`.
* `n77_r13_geom`: for `|arg t| ≤ 45°` and `|Im z| ≤ Re z/3`: `Re(tz) ≥ (11/25)|t||z|`,
  `|Im z| ≤ 0.3163|z|`, `Re(tz²) ≥ 0.1414|t||z|²` (the hypotheses of `n77_r13_ray_exp` for
  `W = 2k²tz`, `c = |t|/t`).
* `n77_r13_ker_lo`, `n77_r13_ker_hi`: `|K(z)| ≤ e^{2π Im z}/(1 − e^{−π/4})` for `Im z ≤ −1/8` and
  `|K(z) + 1| ≤ e^{−2π Im z}/(1 − e^{−π/4})` for `Im z ≥ 1/8`, `K = sumKer`.
-/

open Complex Finset Filter Topology QSeries.Modular QSeries.Analytic MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `|F_r(z)| ≤ exp(1/(1 − |q|))·exp(−k²Re(tz²)/2)` for `Re(tz) ≥ 0`. -/
lemma n77_r13_F_le (h : ℤ) (k n r : ℕ) {t z : ℂ} (ht : 0 < t.re) (hz : 0 ≤ (t * z).re) :
    ‖n77_r12_F h k n r t z‖ ≤ Real.exp (1 / (1 - ‖n77_r12_q h k t‖)) *
      Real.exp (-((k : ℝ) ^ 2 * (t * z ^ 2).re / 2)) := by
  have hq := n77_r12_norm_q_lt h k ht
  rw [n77_r12_F, norm_mul, mul_comm]
  gcongr
  · refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.2 ?_)
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    rw [norm_mul, norm_pow]
    have h1 : ‖cexp (-(2 * k * t * z))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re,
        show 2 * (k : ℂ) * t * z = ((2 * k : ℝ) : ℂ) * (t * z) by push_cast; ring,
        re_ofReal_mul]
      have : 0 ≤ 2 * (k : ℝ) * (t * z).re := by positivity
      linarith
    have h2 : ‖n77_r12_q h k t‖ ^ (r + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    calc ‖cexp (-(2 * k * t * z))‖ * ‖n77_r12_q h k t‖ ^ (r + 1) ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  · rw [Complex.norm_exp, Real.exp_le_exp]
    have e : t * ((k : ℂ) ^ 2 * z ^ 2 / 2 + k * ((r : ℂ) + n + 3 / 2) * z +
        (n77_r12_c n r : ℂ)) = (((k : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (t * z ^ 2) +
        (((k : ℝ) * (r + n + 3 / 2) : ℝ) : ℂ) * (t * z) + ((n77_r12_c n r : ℝ) : ℂ) * t := by
      push_cast; ring
    rw [neg_re, e, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
    have h1 : 0 ≤ ((k : ℝ) * (r + n + 3 / 2)) * (t * z).re := by positivity
    have h2 : 0 ≤ (n77_r12_c n r : ℝ) * t.re := by positivity
    linarith

/-- **The cone geometry** for `|arg t| ≤ 45°`, `|Im z| ≤ Re z/3`. -/
lemma n77_r13_geom {t z : ℂ} (ht : n77_r10_Sec t) (hz : |z.im| ≤ z.re / 3) :
    11 / 25 * (‖t‖ * ‖z‖) ≤ (t * z).re ∧ |z.im| ≤ 0.3163 * ‖z‖ ∧
      0.1414 * (‖t‖ * ‖z‖ ^ 2) ≤ (t * z ^ 2).re := by
  obtain ⟨-, hti⟩ := ht
  set a := t.re; set b := t.im; set x := z.re; set y := z.im
  have hx : 0 ≤ x := by linarith [abs_nonneg y]
  have ha : 0 ≤ a := le_trans (abs_nonneg _) hti
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_nonneg b, sq_abs b]
  have hy2 : 9 * y ^ 2 ≤ x ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  have hby : |b * y| ≤ a * x / 3 := by
    rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg y]
  have ht2 : ‖t‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz2 : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : (t * z).re = a * x - b * y := by simp [a, b, x, y, mul_re]
  have hre2 : (t * z ^ 2).re = a * (x ^ 2 - y ^ 2) - 2 * b * x * y := by
    simp [a, b, x, y, mul_re, pow_two]; ring
  have htn := norm_nonneg t
  have hzn := norm_nonneg z
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (2 / 3) * (a * x) ≤ (t * z).re := by
      rw [hre]; have := le_abs_self (b * y); linarith
    have h2 : (‖t‖ * ‖z‖) ^ 2 ≤ (20 / 9) * (a * x) ^ 2 := by
      rw [mul_pow, ht2, hz2]; nlinarith [sq_nonneg a, sq_nonneg x, sq_nonneg y, sq_nonneg b]
    have hax : 0 ≤ a * x := mul_nonneg ha hx
    nlinarith [mul_nonneg htn hzn]
  · have : y ^ 2 ≤ (0.3163 * ‖z‖) ^ 2 := by rw [mul_pow, hz2]; nlinarith
    exact abs_le_of_sq_le_sq' this (by positivity) |> fun h ↦ abs_le.2 h
  · have hxy : |y| * x ≤ x ^ 2 / 3 := by nlinarith [abs_nonneg y]
    have h1 : a * (x ^ 2 + y ^ 2) / 5 ≤ (t * z ^ 2).re := by
      rw [hre2]
      have h3 : |2 * b * x * y| ≤ 2 * a * (x ^ 2 / 3) := by
        rw [show 2 * b * x * y = 2 * x * (b * y) by ring, abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [abs_nonneg (b * y)]
      have := le_abs_self (2 * b * x * y)
      nlinarith [sq_nonneg y]
    have h2 : ‖t‖ ≤ 1.41422 * a := by
      have : ‖t‖ ^ 2 ≤ (1.41422 * a) ^ 2 := by rw [ht2]; nlinarith
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    rw [← hz2] at h1
    nlinarith [sq_nonneg ‖z‖]

/-- `1/(E − 1) ≤ E⁻¹/(1 − e^{−π/4})` for `E ≥ e^{π/4}`. -/
lemma n77_r13_inv_sub_one {E : ℝ} (hE : Real.exp (π / 4) ≤ E) :
    1 / (E - 1) ≤ E⁻¹ / (1 - Real.exp (-(π / 4))) := by
  have h1 : 1 < Real.exp (π / 4) := Real.one_lt_exp_iff.2 (by positivity)
  have hE0 : 0 < E := by linarith
  have he : Real.exp (-(π / 4)) = (Real.exp (π / 4))⁻¹ := Real.exp_neg _
  have h2 : E⁻¹ ≤ Real.exp (-(π / 4)) := by rw [he]; exact inv_anti₀ (by positivity) hE
  have h3 : Real.exp (-(π / 4)) < 1 := Real.exp_lt_one_iff.2 (by linarith [Real.pi_pos])
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
  nlinarith

/-- `|K(z)| ≤ e^{2π Im z}/(1 − e^{−π/4})` for `Im z ≤ −1/8`. -/
lemma n77_r13_ker_lo {z : ℂ} (hz : z.im ≤ -(1 / 8)) :
    ‖sumKer z‖ ≤ Real.exp (2 * π * z.im) / (1 - Real.exp (-(π / 4))) := by
  refine (norm_sumKer_le_of_im_neg (by linarith)).trans ?_
  have := n77_r13_inv_sub_one (E := Real.exp (-(2 * π * z.im))) (Real.exp_le_exp.2 (by
    nlinarith [Real.pi_pos]))
  rwa [← Real.exp_neg, neg_neg] at this

/-- `|K(z) + 1| ≤ e^{−2π Im z}/(1 − e^{−π/4})` for `Im z ≥ 1/8`. -/
lemma n77_r13_ker_hi {z : ℂ} (hz : 1 / 8 ≤ z.im) :
    ‖sumKer z + 1‖ ≤ Real.exp (-(2 * π * z.im)) / (1 - Real.exp (-(π / 4))) := by
  refine (norm_sumKer_add_one_le_of_im_pos (by linarith)).trans ?_
  have := n77_r13_inv_sub_one (E := Real.exp (2 * π * z.im)) (Real.exp_le_exp.2 (by
    nlinarith [Real.pi_pos]))
  rwa [← Real.exp_neg] at this

end MockTheta.N77
