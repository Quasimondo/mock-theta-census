module

public import QSeries.Analytic.QPochhammerZeros
public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# A lower bound for `|(v; q)_∞|` away from its zeros

* `norm_qPochhammerInf_ge` (**Lemma P90 (i) of v110**): for `0 < |q| < 1`, `v ∈ ℂ` and
  `0 < δ ≤ 1` with `δ ≤ |1 − vqⁿ|` for all `n ≥ 0`,
  `|(v; q)_∞| ≥ δ²·|q|^{1/2}·(|q|; |q|)_∞²·exp((log⁺|v|)²/(2·log(1/|q|)))`.
  The proof of the text: with `|v| = |q|^{−ν−t}` (`ν ≥ 0` an integer, `0 ≤ t < 1`) the factors
  `n < ν` give `|v|^ν|q|^{ν(ν−1)/2}(|q|; |q|)_∞`, the factors `n = ν, ν + 1` at least `δ` each, and
  the rest at least `(|q|; |q|)_∞`.
* `norm_qPochhammerInf_ge_of_norm_le`: `|(a; q)_∞| ≥ (|q|; |q|)_∞` for `|a| ≤ |q|`.
* `hasDerivAt_qPochhammerInf_zero`: the derivative of `a ↦ (a; q)_∞` at its zero `q^{−n}` is
  `−qⁿ·(q^{−n}; q)_n·(q; q)_∞`, and `(q^{−n}; q)_n = (−1)ⁿq^{−n(n+1)/2}(q; q)_n`
  (`qPochhammer_inv_pow`).
-/

@[expose] public section

namespace QSeries.Analytic

open Finset Filter Topology

/-- `(r; r)_∞ ≤ (r; r)_n` for `0 ≤ r < 1`. -/
lemma qPochhammerInf_le_qPochhammer_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    qPochhammerInf r r ≤ qPochhammer r r n := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [qPochhammerInf_eq_qPochhammer_mul _ hn n]
  have hx := qPochhammerInf_real_mem (b := r * r ^ n) (by positivity)
    (mul_pow_le_one' hr1.le hr0 hr1.le n) hr0 hr1
  have hp := qPochhammer_real_mem hr0 hr1.le hr0 hr1.le n
  calc qPochhammer r r n * qPochhammerInf (r * r ^ n) r ≤ qPochhammer r r n * 1 := by
        gcongr; exacts [hp.1, hx.2]
    _ = _ := mul_one _

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
/-- `‖(a; q)_n‖ ≥ (‖q‖; ‖q‖)_n` for `‖a‖ ≤ ‖q‖`. -/
lemma norm_qPochhammer_ge_of_norm_le (hq : ‖q‖ < 1) {a : 𝕜} (ha : ‖a‖ ≤ ‖q‖) (n : ℕ) :
    qPochhammer ‖q‖ ‖q‖ n ≤ ‖qPochhammer a q n‖ := by
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  rw [qPochhammer, qPochhammer, norm_prod]
  refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
  · have : ‖q‖ * ‖q‖ ^ i ≤ 1 := mul_pow_le_one' hq.le h0 hq.le i
    linarith
  · have := norm_sub_norm_le (1 : 𝕜) (a * q ^ i)
    rw [norm_one, norm_mul, norm_pow] at this
    have : ‖a‖ * ‖q‖ ^ i ≤ ‖q‖ * ‖q‖ ^ i := by gcongr
    linarith

/-- `‖(a; q)_∞‖ ≥ (‖q‖; ‖q‖)_∞` for `‖a‖ ≤ ‖q‖`. -/
theorem norm_qPochhammerInf_ge_of_norm_le (hq : ‖q‖ < 1) {a : 𝕜} (ha : ‖a‖ ≤ ‖q‖) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammerInf a q‖ :=
  ge_of_tendsto' (tendsto_qPochhammer_qPochhammerInf a hq).norm fun n ↦
    (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n).trans
      (norm_qPochhammer_ge_of_norm_le hq ha n)

omit [CompleteSpace 𝕜] in
/-- The factors `n < ν`: `‖(v; q)_ν‖ ≥ ‖v‖^ν‖q‖^{ν(ν−1)/2}(‖q‖; ‖q‖)_∞` when
`‖v‖‖q‖^ν ≥ 1`. -/
lemma norm_qPochhammer_ge_large (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {v : 𝕜} {ν : ℕ}
    (hv : 1 ≤ ‖v‖ * ‖q‖ ^ ν) :
    ‖v‖ ^ ν * ‖q‖ ^ ν.choose 2 * qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammer v q ν‖ := by
  have hr := norm_pos_iff.mpr hq0
  have h0 : 0 ≤ ‖q‖ := hr.le
  have hfac : ∀ n ∈ range ν, ‖v‖ * ‖q‖ ^ n * (1 - ‖q‖ * ‖q‖ ^ (ν - 1 - n)) ≤ ‖1 - v * q ^ n‖ := by
    intro n hn
    rw [mem_range] at hn
    have hpow : ‖q‖ ^ ν = ‖q‖ ^ n * (‖q‖ * ‖q‖ ^ (ν - 1 - n)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have h1 : ‖v‖ * ‖q‖ ^ n * (‖q‖ * ‖q‖ ^ (ν - 1 - n)) ≥ 1 := by rw [mul_assoc, ← hpow]; exact hv
    have h2 := norm_sub_norm_le (v * q ^ n) 1
    rw [norm_one, norm_mul, norm_pow, norm_sub_rev] at h2
    nlinarith
  calc ‖v‖ ^ ν * ‖q‖ ^ ν.choose 2 * qPochhammerInf ‖q‖ ‖q‖
      ≤ ‖v‖ ^ ν * ‖q‖ ^ ν.choose 2 * qPochhammer ‖q‖ ‖q‖ ν := by
        gcongr; exact qPochhammerInf_le_qPochhammer_real h0 hq ν
    _ = ∏ n ∈ range ν, (‖v‖ * ‖q‖ ^ n * (1 - ‖q‖ * ‖q‖ ^ (ν - 1 - n))) := by
        have hs : ∑ i ∈ range ν, i = ν.choose 2 := by rw [sum_range_id, Nat.choose_two_right]
        rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum,
          hs, qPochhammer]
        congr 1
        rw [← prod_range_reflect]
    _ ≤ ∏ n ∈ range ν, ‖1 - v * q ^ n‖ := by
        refine prod_le_prod₀ (fun n hn ↦ ?_) hfac
        have : ‖q‖ * ‖q‖ ^ (ν - 1 - n) ≤ 1 := mul_pow_le_one' hq.le h0 hq.le _
        have : 0 ≤ 1 - ‖q‖ * ‖q‖ ^ (ν - 1 - n) := by linarith
        positivity
    _ = ‖qPochhammer v q ν‖ := by rw [qPochhammer, norm_prod]

/-- **Lemma P90 (i) of v110**: for `0 < ‖q‖ < 1` and `0 < δ ≤ 1` with `δ ≤ ‖1 − vqⁿ‖` for all
`n ≥ 0`, `‖(v; q)_∞‖ ≥ δ²·‖q‖^{1/2}·(‖q‖; ‖q‖)_∞²·exp((log⁺‖v‖)²/(2·log(1/‖q‖)))`. -/
theorem norm_qPochhammerInf_ge (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {v : 𝕜} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hδ : ∀ n : ℕ, δ ≤ ‖1 - v * q ^ n‖) :
    δ ^ 2 * Real.sqrt ‖q‖ * qPochhammerInf ‖q‖ ‖q‖ ^ 2 *
      Real.exp (max (Real.log ‖v‖) 0 ^ 2 / (2 * Real.log ‖q‖⁻¹)) ≤ ‖qPochhammerInf v q‖ := by
  set r := ‖q‖ with hr_def
  have hr0 : 0 < r := norm_pos_iff.mpr hq0
  have hℓ : 0 < Real.log r⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hr0, hq⟩)
  set ℓ := Real.log r⁻¹ with hℓ_def
  have hrℓ : r = Real.exp (-ℓ) := by rw [hℓ_def, Real.log_inv, neg_neg, Real.exp_log hr0]
  set P := qPochhammerInf r r with hP
  have hPpos : 0 < P := qPochhammerInf_norm_pos hq
  have hP1 : P ≤ 1 := (qPochhammerInf_real_mem hr0.le hq.le hr0.le hq).2
  have hsq : Real.sqrt r ≤ 1 := Real.sqrt_le_one.mpr hq.le
  by_cases hv : ‖v‖ < 1
  · have hlog : max (Real.log ‖v‖) 0 = 0 :=
      max_eq_right (Real.log_nonpos (norm_nonneg v) hv.le)
    rw [hlog, sq (0 : ℝ), mul_zero, zero_div, Real.exp_zero, mul_one,
      qPochhammerInf_eq_one_sub_mul v hq, norm_mul]
    have h1 := hδ 0
    rw [pow_zero, mul_one] at h1
    have h2 : P ≤ ‖qPochhammerInf (v * q) q‖ := norm_qPochhammerInf_ge_of_norm_le hq (by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg q) hv.le)
    calc δ ^ 2 * Real.sqrt r * P ^ 2 ≤ δ * P := by
          have : δ * Real.sqrt r * P ≤ 1 := by
            have := mul_le_mul (mul_le_mul hδ1 hsq (Real.sqrt_nonneg _) zero_le_one) hP1
              hPpos.le (by norm_num)
            simpa using this
          nlinarith [mul_pos hδ0 hPpos]
      _ ≤ ‖1 - v‖ * ‖qPochhammerInf (v * q) q‖ := mul_le_mul h1 h2 hPpos.le (norm_nonneg _)
  · push Not at hv
    have hlv : 0 ≤ Real.log ‖v‖ := Real.log_nonneg hv
    have hv0 : 0 < ‖v‖ := by linarith
    set L := Real.log ‖v‖ / ℓ with hL
    have hL0 : 0 ≤ L := div_nonneg hlv hℓ.le
    have hvL : ‖v‖ = Real.exp (L * ℓ) := by
      rw [hL, div_mul_cancel₀ _ hℓ.ne', Real.exp_log hv0]
    set ν := ⌊L⌋₊ with hν
    have hν1 : (ν : ℝ) ≤ L := Nat.floor_le hL0
    have hν2 : L < ν + 1 := Nat.lt_floor_add_one L
    have hpow : ∀ k : ℕ, r ^ k = Real.exp (-(k * ℓ)) := fun k ↦ by
      rw [hrℓ, ← Real.exp_nat_mul]; ring_nf
    have hB : 1 ≤ ‖v‖ * r ^ ν := by
      rw [hvL, hpow, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hA : ‖v * q ^ (ν + 2)‖ ≤ r := by
      rw [norm_mul, norm_pow, ← hr_def, hvL, hpow, ← Real.exp_add, hrℓ]
      refine Real.exp_le_exp.2 ?_
      push_cast; nlinarith
    have hfact : qPochhammerInf v q = qPochhammer v q ν * (1 - v * q ^ ν) *
        (1 - v * q ^ (ν + 1)) * qPochhammerInf (v * q ^ (ν + 2)) q := by
      rw [qPochhammerInf_eq_qPochhammer_mul v hq (ν + 2), qPochhammer, qPochhammer,
        prod_range_succ, prod_range_succ]
    have hlow := norm_qPochhammer_ge_large hq0 hq hB
    have hinf := norm_qPochhammerInf_ge_of_norm_le hq hA
    rw [hfact, norm_mul, norm_mul, norm_mul]
    have hmax : max (Real.log ‖v‖) 0 = L * ℓ := by
      rw [max_eq_left hlv, hL, div_mul_cancel₀ _ hℓ.ne']
    rw [hmax]
    -- the exponent: `√r·exp(L²ℓ/2) ≤ ‖v‖^ν r^{ν(ν−1)/2}`
    have hexp : Real.sqrt r * Real.exp ((L * ℓ) ^ 2 / (2 * ℓ)) ≤ ‖v‖ ^ ν * r ^ ν.choose 2 := by
      rw [hvL, hpow, ← Real.exp_nat_mul, ← Real.exp_add, hrℓ, Real.sqrt_eq_rpow,
        ← Real.exp_mul, ← Real.exp_add, Nat.cast_choose_two]
      refine Real.exp_le_exp.2 ?_
      have : (L * ℓ) ^ 2 / (2 * ℓ) = L ^ 2 * ℓ / 2 := by field_simp
      rw [this]
      have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
      have h1 : (L - ν) ^ 2 ≤ ν + 1 := by nlinarith
      nlinarith [mul_nonneg hℓ.le (sub_nonneg.2 h1)]
    calc δ ^ 2 * Real.sqrt r * P ^ 2 * Real.exp ((L * ℓ) ^ 2 / (2 * ℓ))
        = (Real.sqrt r * Real.exp ((L * ℓ) ^ 2 / (2 * ℓ))) * P * δ * δ * P := by ring
      _ ≤ (‖v‖ ^ ν * r ^ ν.choose 2) * P * δ * δ * P := by gcongr
      _ ≤ ‖qPochhammer v q ν‖ * ‖1 - v * q ^ ν‖ * ‖1 - v * q ^ (ν + 1)‖ *
          ‖qPochhammerInf (v * q ^ (ν + 2)) q‖ := by
        gcongr
        all_goals first | exact hδ ν | exact hδ (ν + 1)

/-! ### The derivative at a zero -/

/-- The derivative of `a ↦ (a; q)_∞` at its zero `q^{−n}` is `−qⁿ·(q^{−n}; q)_n·(q; q)_∞`. -/
theorem hasDerivAt_qPochhammerInf_zero {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (n : ℕ) :
    HasDerivAt (fun a ↦ qPochhammerInf a q)
      (-(q ^ n) * (qPochhammer (q ^ n)⁻¹ q n * qPochhammerInf q q)) (q ^ n)⁻¹ := by
  have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq0
  set w : ℂ → ℂ := fun a ↦ qPochhammer a q n * qPochhammerInf (a * q ^ (n + 1)) q
  have he : (fun a ↦ qPochhammerInf a q) = fun a ↦ (1 - a * q ^ n) * w a :=
    funext fun a ↦ qPochhammerInf_eq_one_sub_mul_pow hq n a
  have hw : DifferentiableAt ℂ w (q ^ n)⁻¹ := by
    refine DifferentiableAt.mul ?_ ((differentiable_qPochhammerInf hq).differentiableAt.comp _
      (differentiableAt_id.mul_const _))
    simp only [qPochhammer]
    exact (Differentiable.fun_finsetProd fun k _ ↦
      (differentiable_const _).sub (differentiable_id.mul_const _)).differentiableAt
  have hd : HasDerivAt (fun a ↦ (1 - a * q ^ n) * w a)
      ((-(1 * q ^ n)) * w (q ^ n)⁻¹ + (1 - (q ^ n)⁻¹ * q ^ n) * deriv w (q ^ n)⁻¹) (q ^ n)⁻¹ :=
    (((hasDerivAt_id _).mul_const _).const_sub 1).mul hw.hasDerivAt
  rw [he]
  convert hd using 1
  rw [inv_mul_cancel₀ hqn, sub_self, zero_mul, add_zero, one_mul]
  simp only [w, pow_succ, ← mul_assoc, inv_mul_cancel₀ hqn, one_mul]

/-- `(q^{−n}; q)_n·q^{n(n+1)/2} = (−1)ⁿ(q; q)_n`. -/
theorem qPochhammer_inv_pow {q : ℂ} (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammer (q ^ n)⁻¹ q n * q ^ (n + 1).choose 2 = (-1) ^ n * qPochhammer q q n := by
  have hs : (n + 1).choose 2 = ∑ j ∈ range n, (n - j) := by
    rw [← sum_range_reflect (fun j ↦ n - j) n, Nat.choose_two_right]
    have : ∑ j ∈ range n, (n - (n - 1 - j)) = ∑ j ∈ range n, (j + 1) :=
      sum_congr rfl fun j hj ↦ by rw [mem_range] at hj; omega
    rw [this, sum_add_distrib, sum_range_id, sum_const, card_range, smul_eq_mul, mul_one]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk
    · rw [show (k + k + 1) * (k + k + 1 - 1) = 2 * (k * (k + k + 1)) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ two_pos,
        show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by rw [← two_mul]; ring,
        Nat.mul_div_cancel_left _ two_pos]
      rcases k with _ | k
      · simp
      · rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]; ring
    · rw [show (2 * k + 1 + 1) * (2 * k + 1 + 1 - 1) = 2 * ((k + 1) * (2 * k + 1)) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ two_pos,
        show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by
        rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ two_pos]
      ring
  rw [hs, ← prod_pow_eq_pow_sum, qPochhammer, qPochhammer, ← prod_mul_distrib,
    ← prod_range_reflect (fun j ↦ (1 - q * q ^ j)) n,
    show ((-1 : ℂ)) ^ n = ∏ _j ∈ range n, (-1 : ℂ) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have e : q ^ n = q ^ j * q ^ (n - j) := by rw [← pow_add]; congr 1; omega
  have e2 : q * q ^ (n - 1 - j) = q ^ (n - j) := by
    rw [← pow_succ']; congr 1; omega
  rw [e2, e]
  have : q ^ j ≠ 0 := pow_ne_zero _ hq0
  have : q ^ (n - j) ≠ 0 := pow_ne_zero _ hq0
  field_simp
  ring

end QSeries.Analytic
