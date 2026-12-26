module

public import MockTheta.N77B9Pf
public import QSeries.Modular.EtaDual
public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# v231 Observation M96 (b): the factor `P(t) = √2·e^{−π²/(12t)}(−q; q)_∞ = 1 + t/24 + O(t²)`

With `q = e^{−t}` and `p = e^{−2π²/t}` the law of `η`
(`QSeries.Modular.qPochhammerInf_neg_self_dual`
at `x = it/(2π)`) gives `P(t) = e^{t/24}(p; p²)_∞`, and `|(p; p²)_∞ − 1| ≤ 2e²p`.
-/

@[expose] public section

open Complex Finset Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V231 MockTheta.V189 MockTheta.Z8 QSeries.Analytic QSeries.Modular

/-- `P(t) = e^{t/24}(p; p²)_∞` with `p = e^{−2π²/t}`. -/
lemma n77_b9_P_eq {t : ℝ} (ht : 0 < t) :
    n77_b9_P t = cexp (t / 24) * qPochhammerInf (cexp (-(2 * π ^ 2 / t)))
      (cexp (-(2 * π ^ 2 / t)) ^ 2) := by
  set x : ℂ := I * t / (2 * π) with hxd
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hx : 0 < x.im := by
    rw [hxd]
    have : (I * t / (2 * π) : ℂ) = ((t / (2 * π) : ℝ) : ℂ) * I := by push_cast; field_simp
    rw [this, im_ofReal_mul, I_im, mul_one]; positivity
  have h := qPochhammerInf_neg_self_dual hx
  have e1 : qOf x = cexp (-t) := by
    rw [qOf, hxd]; congr 1; field_simp
    all_goals (try ring_nf); all_goals (try simp [I_sq]); all_goals (try ring_nf)
  have e2 : qOf (-x / 24) = cexp (t / 24) := by
    rw [qOf, hxd]; congr 1; field_simp
    all_goals (try ring_nf); all_goals (try simp [I_sq]); all_goals (try ring_nf)
  have e3 : qOf (1 / x / 48) = cexp (π ^ 2 / (12 * t)) := by
    rw [qOf, hxd]; congr 1; field_simp
    all_goals (try ring_nf); all_goals (try simp [I_sq]); all_goals (try ring_nf)
  have e4 : qOf (-1 / x / 2) = cexp (-(2 * π ^ 2 / t)) := by
    rw [qOf, hxd]; congr 1; field_simp
    all_goals (try ring_nf); all_goals (try simp [I_sq]); all_goals (try ring_nf)
  rw [e1, e2, e3, e4] at h
  have hu : z8_u0 1 t 1 = -cexp (-t) := by simp [z8_u0]
  have hQ : z8_Q 1 t = cexp (-t) := by simp [z8_Q]
  have h2 : cexp ((Real.log 2 : ℂ) / 2) = ((√2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num), Complex.cpow_def_of_ne_zero
      (by norm_num)]
    congr 1; push_cast; rw [Complex.ofReal_log (by norm_num)]; push_cast; ring
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < √2 by positivity).ne'
  rw [n77_b9_P, hu, hQ, h, sub_eq_add_neg, Complex.exp_add, h2]
  have e5 : cexp (π ^ 2 / (12 * t)) * cexp (-(π ^ 2 / (12 * t))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e6 : (-((π : ℂ) ^ 2 / (12 * t))) = -(↑π ^ 2 / (12 * ↑t)) := rfl
  have hr' : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr
  rw [div_eq_mul_inv]
  linear_combination (cexp (t / 24) *
    qPochhammerInf (cexp (-(2 * π ^ 2 / t))) (cexp (-(2 * π ^ 2 / t)) ^ 2)) *
      (((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ)⁻¹) * e5 + (cexp (t / 24) *
    qPochhammerInf (cexp (-(2 * π ^ 2 / t))) (cexp (-(2 * π ^ 2 / t)) ^ 2)) * hr'

/-- **`P(t) = 1 + t/24 + O(t²)`** on `0 < t ≤ 1`, with `|P(t)| ≤ 2e`. -/
theorem n77_b9_P_expand : ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ‖n77_b9_P t - 1 - t / 24‖ ≤ C * t ^ 2 ∧ ‖n77_b9_P t‖ ≤ 2 * Real.exp 1 := by
  refine ⟨Real.exp 1 * 2 * Real.exp 2 * (4 / (2 * π ^ 2) ^ 2) + 1 / 576, fun t ht ht1 ↦ ?_⟩
  rw [n77_b9_P_eq ht]
  set p := cexp (-(2 * π ^ 2 / t)) with hpd
  set R := qPochhammerInf p (p ^ 2)
  have hu : 0 < 2 * π ^ 2 / t := by positivity
  have hpn : ‖p‖ = Real.exp (-(2 * π ^ 2 / t)) := by
    rw [hpd, Complex.norm_exp]; congr 1; norm_cast
  have hp1 : ‖p‖ ≤ 1 := by rw [hpn, Real.exp_le_one_iff]; linarith
  have hpsq : ‖p‖ ≤ 4 / (2 * π ^ 2) ^ 2 * t ^ 2 := by
    rw [hpn]
    refine (Z10.z10_exp_neg_le_sq hu).trans (le_of_eq ?_)
    field_simp
  have hp2 : ‖p ^ 2‖ ≤ 1 / 2 := by
    rw [norm_pow]
    have h1 : ‖p‖ ≤ Real.exp (-2) := by
      rw [hpn]; gcongr
      rw [le_div_iff₀ ht]
      nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (-2) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      have := Real.add_one_le_exp 2; linarith
    nlinarith [norm_nonneg p]
  have hR := norm_qPochhammerInf_sub_one_le_mul hp1 hp2
  have hs : ‖(t : ℂ) / 24‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]; norm_num; linarith
  have he := Complex.norm_exp_sub_one_sub_id_le hs
  have hen : ‖cexp ((t : ℂ) / 24)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]; gcongr
    have : ((t : ℂ) / 24).re = t / 24 := by norm_cast
    rw [this]; linarith
  have hR1 : ‖R‖ ≤ 2 := by
    have : ‖R‖ ≤ ‖R - 1‖ + 1 := by
      have := norm_add_le (R - 1) 1; simpa using this
    have h2 : 2 * Real.exp 2 * ‖p‖ ≤ 1 := by
      have h1 : ‖p‖ ≤ Real.exp (-4) := by
        rw [hpn]; gcongr
        rw [le_div_iff₀ ht]
        nlinarith [Real.pi_gt_three]
      have : Real.exp 2 * Real.exp (-4) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
      have h4 : Real.exp (-2) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp 2; linarith
      nlinarith [Real.exp_pos 2]
    linarith
  constructor
  · have e : cexp (t / 24) * R - 1 - t / 24 = cexp (t / 24) * (R - 1) +
        (cexp (t / 24) - 1 - t / 24) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h3 : ‖(t : ℂ) / 24‖ ^ 2 = t ^ 2 / 576 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]; norm_num; ring
    calc ‖cexp (t / 24)‖ * ‖R - 1‖ + ‖cexp (t / 24) - 1 - t / 24‖ ≤
          Real.exp 1 * (2 * Real.exp 2 * (4 / (2 * π ^ 2) ^ 2 * t ^ 2)) + t ^ 2 / 576 := by
          gcongr
          · exact hR.trans (by gcongr)
          · exact he.trans h3.le
      _ = _ := by ring
  · rw [norm_mul]
    calc ‖cexp (t / 24)‖ * ‖R‖ ≤ Real.exp 1 * 2 := by gcongr
      _ = _ := by ring

end MockTheta.N77
