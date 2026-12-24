module

public import MockTheta.N75MP172c
import Mathlib.Tactic

/-!
# v178 Lemma P172 (c), (d): the estimates

`n75_m_D_le`: `|D_r(k)| ≤ |(x; q)_{n₀}|·e^{(π²/6 − Re Li₂(a^N))/(N²t) + 2(1 + C_N) log(2/t)}`
with `x = −e^{−Ntk}q^{r+1}`, `a = xq^{n₀}`, whenever `|a| ≤ e^{−t}`. Then (c) with `n₀ = N(J + 1)`
and (d) with `n₀ = NJ + M − r` (where `a = e^{−iϑ}q`).
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

/-- The tail bound: `|(a; q)_∞| ≤ e^{−Re Li₂(a^N)/(N²t) + (1 + C_N) log(2/t)}` for
`|a| ≤ e^{−t}`, `0 < t ≤ 1`. -/
lemma n75_m_tail_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) {a : ℂ} (ha : ‖a‖ ≤ Real.exp (-t)) :
    ‖qPochhammerInf a (ζ * cexp (-(t : ℂ)))‖ ≤
      Real.exp (-(li2 (a ^ (2 * M))).re / ((2 * M : ℝ) ^ 2 * t) +
        (1 + rootGapConst (2 * M)) * Real.log (2 / t)) := by
  have ha1 : ‖a‖ < 1 := ha.trans_lt (Real.exp_lt_one_iff.2 (by linarith))
  have h := abs_log_norm_qPochhammerInf_add_li2_le (by omega : 0 < 2 * M) hζ ht ha1
  rw [← n75_m_q_real] at h
  have hl := n75_m_log_le ht ht1 (norm_nonneg a) ha
  have hC := rootGapConst_nonneg (2 * M)
  have hc : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hc] at h
  rcases eq_or_ne (qPochhammerInf a (ζ * cexp (-(t : ℂ)))) 0 with h0 | h0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (norm_pos_iff.2 h0)]
    refine Real.exp_le_exp.2 ?_
    have h2 := (abs_le.1 h).2
    have h3 : (1 + rootGapConst (2 * M)) * Real.log (1 / (1 - ‖a‖)) ≤
        (1 + rootGapConst (2 * M)) * Real.log (2 / t) := mul_le_mul_of_nonneg_left hl (by linarith)
    rw [neg_div]
    linarith

/-- The denominator: `1/|(−q; q)_∞| ≤ e^{π²/(6N²t) + (1 + C_N) log(2/t)}`. -/
lemma n75_m_den_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) :
    1 / ‖qPochhammerInf (-(ζ * cexp (-(t : ℂ)))) (ζ * cexp (-(t : ℂ)))‖ ≤
      Real.exp (π ^ 2 / 6 / ((2 * M : ℝ) ^ 2 * t) +
        (1 + rootGapConst (2 * M)) * Real.log (2 / t)) := by
  have hqn : ‖-(ζ * cexp (-(t : ℂ)))‖ = Real.exp (-t) := by rw [norm_neg, n75_m_norm_q hζ hM]
  have ha1 : ‖-(ζ * cexp (-(t : ℂ)))‖ < 1 := by
    rw [hqn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have h := abs_log_norm_qPochhammerInf_add_li2_le (by omega : 0 < 2 * M) hζ ht ha1
  rw [← n75_m_q_real] at h
  have hl := n75_m_log_le ht ht1 (norm_nonneg _) hqn.le
  have hC := rootGapConst_nonneg (2 * M)
  have hc : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hc] at h
  have h0 := n75_m_den_ne hζ hM ht
  have hpos := norm_pos_iff.2 h0
  have hli : (li2 ((-(ζ * cexp (-(t : ℂ)))) ^ (2 * M))).re ≤ π ^ 2 / 6 :=
    n75_m_re_li2_le (by
      rw [norm_pow, hqn]
      exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)))
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hN : (0 : ℝ) < (2 * M : ℝ) ^ 2 * t := by positivity
  have hd : (li2 ((-(ζ * cexp (-(t : ℂ)))) ^ (2 * M))).re / ((2 * M : ℝ) ^ 2 * t) ≤
      π ^ 2 / 6 / ((2 * M : ℝ) ^ 2 * t) := div_le_div_of_nonneg_right hli hN.le
  have h2 := (abs_le.1 h).1
  have h3 : (1 + rootGapConst (2 * M)) * Real.log (1 / (1 - ‖-(ζ * cexp (-(t : ℂ)))‖)) ≤
      (1 + rootGapConst (2 * M)) * Real.log (2 / t) := mul_le_mul_of_nonneg_left hl (by linarith)
  rw [div_le_iff₀ hpos, ← Real.exp_log hpos, ← Real.exp_add]
  refine Real.one_le_exp ?_
  linarith

/-- **The general bound.** With `x = −e^{−Ntk}q^{r+1}` and `a = xq^{n₀}`, `|a| ≤ e^{−t}`:
`|D_r(k)| ≤ |(x; q)_{n₀}|·e^{(π²/6 − Re Li₂(a^N))/(N²t) + 2(1 + C_N) log(2/t)}`. -/
lemma n75_m_D_le (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (r : ℕ) (k : ℂ) (n₀ : ℕ)
    (ha : ‖-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) *
      (ζ * cexp (-(t : ℂ))) ^ n₀‖ ≤ Real.exp (-t)) :
    ‖n75_m_D M ζ t r k‖ ≤
      ‖qPochhammer (-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)))
        (ζ * cexp (-(t : ℂ))) n₀‖ *
      Real.exp ((π ^ 2 / 6 - (li2 ((-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) *
        (ζ * cexp (-(t : ℂ))) ^ n₀) ^ (2 * M))).re) / ((2 * M : ℝ) ^ 2 * t) +
        2 * (1 + rootGapConst (2 * M)) * Real.log (2 / t)) := by
  set q := ζ * cexp (-(t : ℂ)) with hqd
  set x := -(cexp (-(2 * M * t * k)) * q ^ (r + 1)) with hx
  have hq := n75_m_norm_q_lt hζ hM ht
  have htl := n75_m_tail_le hζ hM ht ht1 ha
  have hdn := n75_m_den_le hζ hM ht ht1
  unfold n75_m_D
  rw [← hqd, ← hx, qPochhammerInf_eq_qPochhammer_mul x hq n₀, norm_div, norm_mul,
    div_eq_mul_one_div]
  have e : (π ^ 2 / 6 - (li2 ((x * q ^ n₀) ^ (2 * M))).re) / ((2 * M : ℝ) ^ 2 * t) +
      2 * (1 + rootGapConst (2 * M)) * Real.log (2 / t) =
      (-(li2 ((x * q ^ n₀) ^ (2 * M))).re / ((2 * M : ℝ) ^ 2 * t) +
        (1 + rootGapConst (2 * M)) * Real.log (2 / t)) +
      (π ^ 2 / 6 / ((2 * M : ℝ) ^ 2 * t) + (1 + rootGapConst (2 * M)) * Real.log (2 / t)) := by
    ring
  rw [e, Real.exp_add, mul_assoc]
  gcongr

end MockTheta.N75
