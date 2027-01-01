module

public import QSeries.Analytic.QPochhammerHolo
public import QSeries.Analytic.SechFourier
import Mathlib.Tactic

/-!
# v176 Lemma P170 (a) and (d): the factor `(−q)_m` for complex `m`

With `q = e^{−t}`, `t > 0`, and `q^{s+1} = e^{−t(s+1)}`,
`P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞` (`n57_P`), so that `P(m) = (−q)_m` (`n57_P_natCast`).

* (a) `P` is holomorphic (analytic) on `Re s > −1`: the denominator is an entire function of `s`
  (`QSeries.Analytic.differentiable_qPochhammerInf`), and its factors `1 + q^{s+1+j}` have
  `|q^{s+1+j}| < 1` there (`QSeries.Analytic.qPochhammerInf_ne_zero`).
* (d) `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)` for `r > 0`
  (`QSeries.Analytic.integral_cpow_div_cosh`, the Fourier transform of `1/cosh`; the text uses
  the residue theorem for `r^s·π/sin(πs)` instead).
-/

@[expose] public section

open Complex Set Filter
open scoped Real

noncomputable section

namespace MockTheta.N57

open QSeries.Analytic

/-- `q = e^{−t}` as a complex number. -/
def n57_q (t : ℝ) : ℂ := (Real.exp (-t) : ℂ)

/-- `P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞`, `q^{s+1} = e^{−t(s+1)}`. -/
def n57_P (t : ℝ) (s : ℂ) : ℂ :=
  qPochhammerInf (-n57_q t) (n57_q t) / qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_q t)

lemma n57_norm_q {t : ℝ} (ht : 0 < t) : ‖n57_q t‖ < 1 := by
  rw [n57_q, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_lt_exp.2 (by linarith : -t < 0)).trans_eq Real.exp_zero

lemma n57_q_pow (t : ℝ) (n : ℕ) : n57_q t ^ n = cexp (-(t * n)) := by
  rw [n57_q, Complex.ofReal_exp, ← Complex.exp_nat_mul]; push_cast; ring_nf

/-- The denominator of `P` does not vanish on `Re s > −1`. -/
lemma n57_den_ne_zero {t : ℝ} (ht : 0 < t) {s : ℂ} (hs : -1 < s.re) :
    qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_q t) ≠ 0 := by
  refine qPochhammerInf_ne_zero _ (n57_norm_q ht) fun i h ↦ ?_
  have h1 : ‖-cexp (-(t * (s + 1))) * n57_q t ^ i‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_exp]
    have e1 : Real.exp (-(↑t * (s + 1))).re < 1 := by
      have : (-((t : ℂ) * (s + 1))).re = -(t * (s.re + 1)) := by simp
      rw [this]
      exact (Real.exp_lt_exp.2 (by nlinarith : -(t * (s.re + 1)) < 0)).trans_eq Real.exp_zero
    have e2 : ‖n57_q t‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) (n57_norm_q ht).le
    calc _ ≤ Real.exp (-(↑t * (s + 1))).re * 1 :=
          mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le
      _ < 1 := by rw [mul_one]; exact e1
  rw [h, norm_one] at h1
  exact lt_irrefl _ h1

/-- `P(m) = (−q)_m`. -/
lemma n57_P_natCast {t : ℝ} (ht : 0 < t) (m : ℕ) :
    n57_P t m = qPochhammer (-n57_q t) (n57_q t) m := by
  have h := qPochhammerInf_eq_qPochhammer_mul (-n57_q t) (n57_norm_q ht) m
  have e : -n57_q t * n57_q t ^ m = -cexp (-(t * ((m : ℂ) + 1))) := by
    rw [neg_mul, ← pow_succ', n57_q_pow]; push_cast; ring_nf
  rw [e] at h
  have hd := n57_den_ne_zero ht (s := m) (by simp; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  rw [n57_P, h, mul_div_assoc, div_self hd, mul_one]

/-- **Lemma P170 (a and d)** of v176: (a) `P(s) = (−q; q)_∞/(−q^{s+1}; q)_∞` is analytic in
`Re s > −1`; (d) `½∫_ℝ r^{−½+iτ}/cosh(πτ) dτ = 1/(1 + r)` for `r > 0`.

[formalises: v176 Lemma P170 (a and d)]

Scope: `q = e^{−t}` with `t > 0` (`n57_q`), `q^{s+1} = e^{−t(s+1)}`, `P = n57_P t` (and
`P(m) = (−q)_m`, `n57_P_natCast`); (a) as `AnalyticOnNhd` on the open half-plane, (d) with the
principal power `r^{−½+iτ}`. Parts (b), (c) are not formalised. -/
theorem n57_lemmaP170_ad :
    (∀ t : ℝ, 0 < t → AnalyticOnNhd ℂ (n57_P t) {s : ℂ | -1 < s.re}) ∧
    (∀ r : ℝ, 0 < r →
      (1 / 2 : ℂ) * ∫ τ : ℝ, (r : ℂ) ^ (-(1 / 2 : ℂ) + I * τ) / Complex.cosh (π * τ) =
        1 / (1 + r)) := by
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ integral_cpow_div_cosh hr⟩
  have hopen : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  have hd : DifferentiableAt ℂ
      (fun s : ℂ ↦ qPochhammerInf (-cexp (-(t * (s + 1)))) (n57_q t)) s := by
    have h1 : DifferentiableAt ℂ (fun s : ℂ ↦ -cexp (-(t * (s + 1)))) s := by fun_prop
    exact ((differentiable_qPochhammerInf (n57_norm_q ht)) _).comp s h1
  exact (DifferentiableAt.div (differentiableAt_const _) hd
    (n57_den_ne_zero ht hs)).differentiableWithinAt

end MockTheta.N57
