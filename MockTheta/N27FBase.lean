module

public import MockTheta.N27Mu
public import QSeries.Analytic.QPochhammerLower
import Mathlib.Tactic

/-!
# Lemma P12 of v59 and a toolkit for the fixed point `y = −q^{1/2}`

For `Im τ < 0`, `R = e^{−πiτ}`, `P = e^{πi/τ}`, `R^α = e^{−πiατ}`:

* `n27_lemmaP12` (**Lemma P12 of v59**): `μ((j + ½)τ) = ½·R^{(j+½)²}·[(iτ)^{−1/2} + i·θ_j(R)]`,
  and its case `j = 0`, `n27_f_mu_half_tau`: `μ(τ/2) = ½·R^{1/4}·[(iτ)^{−1/2} + i]`. The proof
  uses no contour integral: `μ(1 − c) = μ(c)`, (M1) and (M2) at `c = −τ/2` give `μ(τ/2)`, and
  (M2) at `c = (j + ½)τ` with `θ_{j+1} = θ_j + 2R^{−(j+1)²}` is the induction step;
* `n27_f_cpow`: `(iτ)^{−1/2} = −i·c(τ)`, `c(τ) = e^{πi/4}τ^{−1/2}` (principal powers);
* exponential bookkeeping: `R = (R^{1/4})⁴`, `Q = R²`, `Q^{n/2} = Rⁿ`, `c_j = R^{j²}/(R²; R²)_j`,
  `(−1)ⁿ = e^{±πin}`, `w̃ = e^{2πi(−τ/2)/τ} = −1`;
* the partial theta sums: `θ_j = 1 + 2·Σ_{n<j} t^{−(n+1)²}` (`n27_f_th_range`);
* norms and summability: `|R| < 1`, `|P| < 1`, `|1/(q; q)_k| ≤ 1/(|q|; |q|)_∞`, and a series
  whose terms are `O((k + 1)·|t|^k)`, `|t| < 1`, is summable.
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

open QSeries.AppellLerch QSeries.Analytic

variable {τ : ℂ}

/-! ### Exponential bookkeeping -/

lemma n27_f_R_ne_zero (τ : ℂ) : n27_R τ ≠ 0 := Complex.exp_ne_zero _

lemma n27_f_P_ne_zero (τ : ℂ) : n27_P τ ≠ 0 := Complex.exp_ne_zero _

/-- `R = (R^{1/4})⁴`. -/
lemma n27_f_R_u (τ : ℂ) : n27_R τ = cexp (-(π * I * τ / 4)) ^ 4 := by
  rw [n27_R, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `Q^{n/2} = Rⁿ`. -/
lemma n27_f_Qp_nat (τ : ℂ) (n : ℕ) : n27_Qp τ ((n : ℂ) / 2) = n27_R τ ^ n := by
  rw [n27_Qp, n27_R, ← Complex.exp_nat_mul]; congr 1; ring

/-- `Q = R²`. -/
lemma n27_f_Q_R (τ : ℂ) : n27_Q τ = n27_R τ ^ 2 := by
  rw [n27_Q, n27_R, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `c_j = R^{j²}/(R²; R²)_j`. -/
lemma n27_f_c_R (τ : ℂ) (j : ℕ) :
    n27_c τ j = n27_R τ ^ (j ^ 2) / (n27_R τ ^ 2; n27_R τ ^ 2)_j := by
  rw [n27_c, n27_f_Q_R, show ((j : ℂ) ^ 2 / 2) = ((j ^ 2 : ℕ) : ℂ) / 2 by push_cast; ring,
    n27_f_Qp_nat]

lemma n27_f_neg_one_pow (n : ℕ) : (-1 : ℂ) ^ n = cexp (π * I * n) := by
  rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma n27_f_neg_one_pow_neg (n : ℕ) : (-1 : ℂ) ^ n = cexp (-(π * I * n)) := by
  rw [show -(π * I * n) = n * (-(π * I)) by ring, Complex.exp_nat_mul, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

lemma n27_f_neg_one_pow_mul_two (n : ℕ) : (-1 : ℂ) ^ (n * 2) = 1 := by
  rw [pow_mul']; norm_num

/-- `−i = e^{−πi/2}`. -/
lemma n27_f_neg_I : -I = cexp (-(π * I / 2)) := by
  rw [Complex.exp_neg, cexp_pi_I_div_two]
  simp

/-- `w̃ = e^{2πic₀/τ} = −1` at `c₀ = −τ/2`. -/
lemma n27_f_om (hτ : τ.im < 0) : cexp (2 * π * I * (-τ / 2) / τ) = -1 := by
  have hτ0 := n27_x_ne_zero hτ
  rw [show 2 * π * I * (-τ / 2) / τ = -(π * I) by field_simp, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

/-- `(iτ)^{−1/2} = −i·c(τ)` for `Im τ < 0` (principal powers). -/
lemma n27_f_cpow (hτ : τ.im < 0) : (I * τ) ^ (-(1 / 2) : ℂ) = -I * n27_cc τ := by
  have hτ0 := n27_x_ne_zero hτ
  have hlog : Complex.log (I * τ) = Complex.log τ + π / 2 * I := by
    rw [(Complex.log_mul_eq_add_log_iff I_ne_zero hτ0).2, Complex.log_I]
    · ring
    rw [Complex.arg_I]
    have h1 : τ.arg < 0 := Complex.arg_neg_iff.2 hτ
    have h2 := Complex.neg_pi_lt_arg τ
    constructor <;> linarith [Real.pi_pos]
  rw [n27_cc, Complex.cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hτ0),
    Complex.cpow_def_of_ne_zero hτ0, hlog, n27_f_neg_I]
  simp only [← Complex.exp_add]
  congr 1
  ring

/-! ### The partial theta sums -/

lemma n27_f_th_zero (t : ℂ) : n27_th t 0 = 1 := by simp [n27_th]

/-- `θ_{j+1} = θ_j + 2t^{−(j+1)²}`. -/
lemma n27_f_th_succ (t : ℂ) (j : ℕ) :
    n27_th t (j + 1) = n27_th t j + 2 * (t ^ ((j + 1) ^ 2))⁻¹ := by
  have hI : Finset.Icc (-((j + 1 : ℕ) : ℤ)) ((j + 1 : ℕ) : ℤ) =
      insert (-((j + 1 : ℕ) : ℤ)) (insert ((j + 1 : ℕ) : ℤ) (Finset.Icc (-(j : ℤ)) j)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    push_cast
    omega
  rw [n27_th, n27_th, hI, Finset.sum_insert, Finset.sum_insert]
  · have h1 : (-((j + 1 : ℕ) : ℤ)).natAbs = j + 1 := by omega
    have h2 : ((j + 1 : ℕ) : ℤ).natAbs = j + 1 := by omega
    rw [h1, h2]
    ring
  · simp only [Finset.mem_Icc]; push_cast; omega
  · simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

/-- `θ_j = 1 + 2·Σ_{n<j} t^{−(n+1)²}`. -/
lemma n27_f_th_range (t : ℂ) (j : ℕ) :
    n27_th t j = 1 + 2 * ∑ n ∈ Finset.range j, (t ^ ((n + 1) ^ 2))⁻¹ := by
  induction j with
  | zero => simp [n27_f_th_zero]
  | succ j ih => rw [n27_f_th_succ, ih, Finset.sum_range_succ]; ring

lemma n27_f_sum_Icc_one (f : ℕ → ℂ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, f i = ∑ n ∈ Finset.range k, f (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-! ### Norms and summability -/

lemma n27_f_norm_R_lt_one (hτ : τ.im < 0) : ‖n27_R τ‖ < 1 := by
  rw [n27_R, Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [neg_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    zero_mul, zero_sub, neg_neg, mul_im]
  nlinarith [Real.pi_pos]

lemma n27_f_norm_P_lt_one (hτ : τ.im < 0) : ‖n27_P τ‖ < 1 := by
  rw [n27_P, Complex.norm_exp, Real.exp_lt_one_iff, Complex.div_re]
  have h0 : 0 < Complex.normSq τ := Complex.normSq_pos.2 (n27_x_ne_zero hτ)
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, mul_im]
  have : π * τ.im / Complex.normSq τ < 0 := div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) h0
  simpa using this

/-- `‖1/(q; q)_k‖ ≤ 1/(‖q‖; ‖q‖)_∞`. -/
lemma n27_f_norm_inv_qpoch_le {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    ‖((q; q)_k)⁻¹‖ ≤ (qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  have h0 := qPochhammerInf_norm_pos hq
  have h1 := (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq k).trans
    (norm_qPochhammer_ge_of_norm_le hq le_rfl k)
  rw [norm_inv]
  exact inv_anti₀ h0 h1

/-- A series with terms `O((k + 1)·‖t‖^k)`, `‖t‖ < 1`, is summable. -/
lemma n27_f_summable_of_le {t : ℂ} (ht : ‖t‖ < 1) {f : ℕ → ℂ} {C : ℝ}
    (h : ∀ k, ‖f k‖ ≤ C * (((k : ℝ) + 1) * ‖t‖ ^ k)) : Summable f := by
  have hr : ‖(‖t‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg t)]
  have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * ‖t‖ ^ k := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
      (summable_geometric_of_lt_one (norm_nonneg t) ht)
    refine this.congr fun k ↦ ?_
    ring
  exact Summable.of_norm_bounded (h1.mul_left C) h

/-- `‖t^b·t^{−a}‖ ≤ 1` for `a ≤ b`, `‖t‖ ≤ 1`. -/
lemma n27_f_norm_pow_mul_inv_le {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    ‖t ^ b * (t ^ a)⁻¹‖ ≤ 1 := by
  rw [← pow_sub₀ t ht0 hab, norm_pow]
  exact pow_le_one₀ (norm_nonneg t) ht

lemma n27_f_norm_sum_le_card {s : Finset ℕ} {g : ℕ → ℂ} (h : ∀ n ∈ s, ‖g n‖ ≤ 1) :
    ‖∑ n ∈ s, g n‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul s (fun n ↦ ‖g n‖) 1 h

/-! ### Lemma P12 -/

/-- `μ(1 − c) = μ(c)`. -/
lemma n27_f_mu_one_sub (τ c : ℂ) : n27_mu τ (1 - c) = n27_mu τ c := by
  rw [n27_mu, n27_mu, ← mordellH_neg]
  congr 2
  ring

/-- **Lemma P12 of v59**: for `j ≥ 0` and `Im τ < 0`,
`μ((j + ½)τ) = ½·R^{(j+½)²}·[(iτ)^{−1/2} + i·θ_j(R)]`, `R^{(j+½)²} = e^{−πiτ(j+½)²}`
(`= n27_Qp τ ((j + ½)²/2)`), `θ_j(R) = Σ_{|n|≤j} R^{−n²}`.

Scope: the whole lemma, including the remark "in particular `μ(τ/2) = ½R^{1/4}[(iτ)^{−1/2} + i]`",
which is the case `j = 0` (stated separately as `n27_f_mu_half_tau`). The proof differs from the
text: instead of shifting the contour across the poles, it uses `μ(1 − c) = μ(c)`, (M1) and (M2)
at `c = −τ/2`, and induction on `j` with (M2) at `c = (j + ½)τ`.
[formalises: v59 Lemma P12] -/
theorem n27_lemmaP12 {τ : ℂ} (hτ : τ.im < 0) (j : ℕ) :
    n27_mu τ ((j + 1 / 2) * τ) = 1 / 2 * n27_Qp τ ((j + 1 / 2) ^ 2 / 2) *
      ((I * τ) ^ (-(1 / 2) : ℂ) + I * n27_th (n27_R τ) j) := by
  have hτ0 := n27_x_ne_zero hτ
  induction j with
  | zero =>
    have h1 := n27_mu_add_one hτ (-τ / 2)
    have h2 := n27_mu_add_x hτ (-τ / 2)
    rw [show -τ / 2 + 1 = 1 - τ / 2 by ring, n27_f_mu_one_sub] at h1
    rw [show -τ / 2 + τ = τ / 2 by ring] at h2
    have e1 : n27_Qp τ (1 / 2) * cexp (-(2 * π * I * (-τ / 2))) = 1 := by
      rw [n27_Qp, ← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    have e2 : n27_Qp τ (3 / 8) * cexp (-(π * I * (-τ / 2))) = n27_Qp τ (1 / 8) := by
      rw [n27_Qp, n27_Qp, ← Complex.exp_add]
      congr 1
      ring
    have e3 : n27_gam τ (-τ / 2) = (I * τ) ^ (-(1 / 2) : ℂ) * n27_Qp τ (1 / 8) := by
      rw [n27_gam, n27_Qp]
      congr 2
      field_simp
      ring
    rw [e1, one_mul, mul_assoc I, e2] at h2
    rw [e3] at h1
    rw [n27_f_th_zero]
    push_cast
    rw [zero_add, show ((1 : ℂ) / 2) ^ 2 / 2 = 1 / 8 by norm_num,
      show (1 / 2 : ℂ) * τ = τ / 2 by ring]
    linear_combination (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h1
  | succ j ih =>
    have h2 := n27_mu_add_x hτ ((j + 1 / 2) * τ)
    rw [show (j + 1 / 2) * τ + τ = ((j + 1 : ℕ) + 1 / 2 : ℂ) * τ by push_cast; ring, ih] at h2
    rw [h2, n27_f_th_succ]
    have e1 : n27_Qp τ (1 / 2) * cexp (-(2 * π * I * ((j + 1 / 2) * τ))) *
        n27_Qp τ ((j + 1 / 2) ^ 2 / 2) = n27_Qp τ (((j + 1 : ℕ) + 1 / 2) ^ 2 / 2) := by
      simp only [n27_Qp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have e2 : n27_Qp τ (3 / 8) * cexp (-(π * I * ((j + 1 / 2) * τ))) =
        n27_Qp τ (((j + 1 : ℕ) + 1 / 2) ^ 2 / 2) * (n27_R τ ^ ((j + 1) ^ 2))⁻¹ := by
      rw [n27_R, ← Complex.exp_nat_mul, ← Complex.exp_neg]
      simp only [n27_Qp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (1 / 2 * ((I * τ) ^ (-(1 / 2) : ℂ) + I * n27_th (n27_R τ) j)) * e1 +
      I * e2

/-- The remark after Lemma P12 of v59: `μ(τ/2) = ½·R^{1/4}·[(iτ)^{−1/2} + i]`,
`R^{1/4} = e^{−πiτ/4}`. -/
theorem n27_f_mu_half_tau (hτ : τ.im < 0) :
    n27_mu τ (τ / 2) = 1 / 2 * cexp (-(π * I * τ / 4)) * ((I * τ) ^ (-(1 / 2) : ℂ) + I) := by
  have h := n27_lemmaP12 hτ 0
  rw [n27_f_th_zero] at h
  push_cast at h
  rw [show (0 + 1 / 2 : ℂ) * τ = τ / 2 by ring, mul_one] at h
  rw [h, n27_Qp]
  congr 3
  ring

end MockTheta.N27
