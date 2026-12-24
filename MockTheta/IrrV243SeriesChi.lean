module

public import MockTheta.IrrV243Series
public import MockTheta.IrrV243Crit
import Mathlib.Tactic

/-!
# v243 Theorem 262, Step 1 for `χ` and `ρ`: the series `F_c(z; Q)` over `ℤ[ω₃]`

For real `|q| ≤ 1/2` and `ω = ω₃`:
* `χ(q) = Σ q^{n²}(−q; q)_n/(−q³; q³)_n = (1 + ω) − ω F_{−qω}(−qω²; q)`: since
  `1 + y³ = (1 + y)(1 + ωy)(1 + ω²y)`, the terms are `t_n = q^{n²}/((−qω; q)_n (−qω²; q)_n)`, and
  the terms `s_n` of the Rogers–Fine side of `F_{−qω}(−qω²; q)` (`fs243_rogers_fine`) satisfy
  `t_n + ω s_n = d_n − d_{n+1}` with `d_n = t_n (1 + ωqⁿ)`, `d_0 = 1 + ω`;
* `(1 − qω) ρ(q) = F_{q³ω}(qω²; q²)` for `ρ(q) = Σ q^{2n²+2n}(q; q²)_{n+1}/(q³; q⁶)_{n+1}`:
  since `1 − y³ = (1 − y)(1 − ωy)(1 − ω²y)`, the Rogers–Fine terms are `(1 − qω)` times those
  of `ρ`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V243

open MockTheta.V239

/-- Ramanujan's third-order `χ(q) = Σ q^{n²}(−q; q)_n/(−q³; q³)_n`. -/
noncomputable def mtχ (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (n ^ 2) * apoch (-q) q 0 n / apoch (-(q ^ 3)) (q ^ 3) 0 n

/-- Ramanujan's third-order `ρ(q) = Σ q^{2n²+2n}(q; q²)_{n+1}/(q³; q⁶)_{n+1}`. -/
noncomputable def mtρ (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) * apoch q (q ^ 2) 0 (n + 1) / apoch (q ^ 3) (q ^ 6) 0 (n + 1)

lemma fc243_ω_rel : crit243_ω ^ 2 + crit243_ω + 1 = 0 := by
  linear_combination crit243_ω_sq

lemma fc243_ω_cube : crit243_ω ^ 3 = 1 := by
  linear_combination (crit243_ω - 1) * fc243_ω_rel

lemma fc243_norm_ω : ‖crit243_ω‖ = 1 := by
  have h := crit243_norm_sq 0 1
  simp only [Int.cast_zero, Int.cast_one, zero_add, one_mul] at h
  norm_num at h
  rcases h with h | h
  · exact h
  · linarith [norm_nonneg crit243_ω]

/-- `1 + y³ = (1 + y)(1 + ωy)(1 + ω²y)`. -/
lemma fc243_fac_plus (y : ℂ) :
    1 + y ^ 3 = (1 + y) * ((1 + crit243_ω * y) * (1 + crit243_ω ^ 2 * y)) := by
  linear_combination (-(1 + y) * (y + (crit243_ω - 1) * y ^ 2)) * fc243_ω_rel

/-- `1 − y³ = (1 − y)(1 − ωy)(1 − ω²y)`. -/
lemma fc243_fac_minus (y : ℂ) :
    1 - y ^ 3 = (1 - y) * ((1 - crit243_ω * y) * (1 - crit243_ω ^ 2 * y)) := by
  linear_combination (-(1 - y) * (-y + (crit243_ω - 1) * y ^ 2)) * fc243_ω_rel

lemma fc243_cast_apoch (a b : ℝ) (k n : ℕ) :
    ((apoch a b k n : ℝ) : ℂ) = apoch (a : ℂ) (b : ℂ) k n := by
  simp [apoch]

/-- `(−q³; q³)_n = (−q; q)_n (−qω; q)_n (−qω²; q)_n`. -/
lemma fc243_apoch_chi (Q : ℂ) (n : ℕ) :
    apoch (-(Q ^ 3)) (Q ^ 3) 0 n = apoch (-Q) Q 0 n *
      (apoch (-(Q * crit243_ω)) Q 0 n * apoch (-(Q * crit243_ω ^ 2)) Q 0 n) := by
  simp only [apoch, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h := fc243_fac_plus (Q * Q ^ i)
  rw [zero_add]
  linear_combination h

/-- `(q³; q⁶)_n = (q; q²)_n (qω; q²)_n (qω²; q²)_n`. -/
lemma fc243_apoch_rho (Q : ℂ) (n : ℕ) :
    apoch (Q ^ 3) (Q ^ 6) 0 n = apoch Q (Q ^ 2) 0 n *
      (apoch (Q * crit243_ω) (Q ^ 2) 0 n * apoch (Q * crit243_ω ^ 2) (Q ^ 2) 0 n) := by
  simp only [apoch, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have h := fc243_fac_minus (Q * (Q ^ 2) ^ i)
  rw [zero_add]
  linear_combination h

/-- The term `t_n = q^{n²}/((−qω; q)_n (−qω²; q)_n)` of `χ(q)`. -/
noncomputable def fc243_t (Q : ℂ) (n : ℕ) : ℂ :=
  Q ^ (n ^ 2) / (apoch (-(Q * crit243_ω)) Q 0 n * apoch (-(Q * crit243_ω ^ 2)) Q 0 n)

/-- `d_n = t_n (1 + ωqⁿ)`. -/
noncomputable def fc243_d (Q : ℂ) (n : ℕ) : ℂ := fc243_t Q n * (1 + crit243_ω * Q ^ n)

lemma fc243_tel {Q : ℂ} (hQ : ‖Q‖ ≤ 1 / 2) (n : ℕ) :
    fc243_t Q n + crit243_ω * fs243_T Q (-(Q * crit243_ω)) (-(Q * crit243_ω ^ 2)) n =
      fc243_d Q n - fc243_d Q (n + 1) := by
  set ω := crit243_ω with hωdef
  have hω1 : ‖ω‖ = 1 := fc243_norm_ω
  have hb : ‖-(Q * ω)‖ ≤ 1 / 2 := by rw [norm_neg, norm_mul, hω1, mul_one]; exact hQ
  have hc : ‖-(Q * ω ^ 2)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_mul, norm_pow, hω1, one_pow, mul_one]; exact hQ
  have hB := fs243_apoch_ne hb hQ 0 n
  have hC := fs243_apoch_ne hc hQ 0 n
  have hB1 := fs243_apoch_ne hb hQ 0 (n + 1)
  have hC1 := fs243_apoch_ne hc hQ 0 (n + 1)
  rw [fs243_apoch_succ, zero_add] at hB1 hC1
  have hb1 : 1 - -(Q * ω) * Q ^ n ≠ 0 := right_ne_zero_of_mul hB1
  have hc1 : 1 - -(Q * ω ^ 2) * Q ^ n ≠ 0 := right_ne_zero_of_mul hC1
  have hbt : (-(Q * ω)) ^ n * (-(Q * ω ^ 2)) ^ n = (Q ^ n) ^ 2 := by
    rw [← mul_pow, show -(Q * ω) * -(Q * ω ^ 2) = Q ^ 2 by
      linear_combination Q ^ 2 * fc243_ω_cube, ← pow_mul, ← pow_mul, mul_comm]
  have hY1 : Q ^ (n ^ 2) = Q ^ (n * (n - 1)) * Q ^ n := by rw [fs243_exp1, pow_add]
  have hY2 : Q ^ ((n + 1) ^ 2) = Q ^ (n * (n - 1)) * (Q ^ n) ^ 3 * Q := by
    rw [fs243_exp2, pow_add, pow_add, show Q ^ (3 * n) = (Q ^ n) ^ 3 by rw [← pow_mul, mul_comm],
      pow_one]
  simp only [fc243_t, fc243_d, fs243_T]
  rw [fs243_apoch_succ _ _ 0 n, fs243_apoch_succ _ _ 0 n, zero_add, hbt, hY1, hY2, pow_succ Q n]
  generalize apoch (-(Q * ω)) Q 0 n = B at *
  generalize apoch (-(Q * ω ^ 2)) Q 0 n = C at *
  generalize Q ^ (n * (n - 1)) = Y
  generalize Q ^ n = x at *
  rw [show 1 - -(Q * ω) * x = 1 + ω * (Q * x) by ring,
    show 1 - -(Q * ω ^ 2) * x = 1 + ω ^ 2 * (Q * x) by ring] at *
  rw [show x * Q = Q * x by ring]
  generalize hu : 1 + ω * (Q * x) = u at *
  generalize hv : 1 + ω ^ 2 * (Q * x) = v at *
  have hu0 : u ≠ 0 := right_ne_zero_of_mul hB1
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hC1
  field_simp
  rw [hωdef] at hv
  linear_combination (crit243_ω * Y * x ^ 2) * hv +
    (-(Y * x ^ 3 * Q * (crit243_ω - 1))) * fc243_ω_rel

lemma fc243_norm_real {q : ℝ} (hq : |q| ≤ 1 / 2) : ‖(q : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact hq

lemma fc243_term_chi {q : ℝ} (hq : |q| ≤ 1 / 2) (n : ℕ) :
    ((q ^ (n ^ 2) * apoch (-q) q 0 n / apoch (-(q ^ 3)) (q ^ 3) 0 n : ℝ) : ℂ) =
      fc243_t (q : ℂ) n := by
  have hQ := fc243_norm_real hq
  have hA := fs243_apoch_ne (c := -(q : ℂ)) (by rwa [norm_neg]) hQ 0 n
  push_cast [fc243_cast_apoch]
  rw [fc243_apoch_chi, fc243_t]
  field_simp

/-- **v243 Theorem 262, Step 1 for `χ`**: `χ(q) = (1 + ω) − ω F_{−qω}(−qω²; q)` for real
`|q| ≤ 1/2`, `ω = ω₃`. [formalises: v243 Theorem 262 (Step 1, χ and ρ)] -/
theorem mtχ_eq {q : ℝ} (hq : |q| ≤ 1 / 2) :
    (mtχ q : ℂ) = (1 + crit243_ω) -
      crit243_ω * Fs (q : ℂ) (-((q : ℂ) * crit243_ω)) (-((q : ℂ) * crit243_ω ^ 2)) := by
  have hQ := fc243_norm_real hq
  have hω1 : ‖crit243_ω‖ = 1 := fc243_norm_ω
  have hb : ‖-((q : ℂ) * crit243_ω)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_mul, hω1, mul_one]; exact hQ
  have hc : ‖-((q : ℂ) * crit243_ω ^ 2)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_mul, norm_pow, hω1, one_pow, mul_one]; exact hQ
  have hRF := fs243_rogers_fine hQ hb hc
  have hpow : ∀ n : ℕ, ‖(q : ℂ) ^ (n ^ 2)‖ ≤ (1 / 2) ^ n := by
    intro n
    rw [norm_pow]
    calc ‖(q : ℂ)‖ ^ (n ^ 2) ≤ (1 / 2) ^ (n ^ 2) := pow_le_pow_left₀ (norm_nonneg _) hQ _
      _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have htb : ∀ n, ‖fc243_t (q : ℂ) n‖ ≤ 16 * (1 / 2) ^ n := fun n ↦
    fs243_norm_frac_le (hpow n) (fs243_norm_apoch_ge hb hQ 0 n) (fs243_norm_apoch_ge hc hQ 0 n)
  have hts : Summable (fc243_t (q : ℂ)) :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left 16) htb
  have hdb : ∀ n, ‖fc243_d (q : ℂ) n‖ ≤ 16 * (1 / 2) ^ n * 2 := by
    intro n
    rw [fc243_d, norm_mul]
    have : ‖1 + crit243_ω * (q : ℂ) ^ n‖ ≤ 2 := by
      have h := norm_add_le (1 : ℂ) (crit243_ω * (q : ℂ) ^ n)
      have : ‖crit243_ω * (q : ℂ) ^ n‖ ≤ 1 := by
        rw [norm_mul, hω1, one_mul, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
      rw [norm_one] at h; linarith
    exact mul_le_mul (htb n) this (norm_nonneg _) (by positivity)
  have hdlim : Tendsto (fc243_d (q : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hdb ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 16).mul_const 2
  have hsum := (hts.add (hRF.summable.mul_left crit243_ω)).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N ↦ ∑ n ∈ range N, (fc243_t (q : ℂ) n + crit243_ω *
      fs243_T (q : ℂ) (-((q : ℂ) * crit243_ω)) (-((q : ℂ) * crit243_ω ^ 2)) n)) atTop
      (𝓝 (1 + crit243_ω)) := by
    have e : (fun N ↦ ∑ n ∈ range N, (fc243_t (q : ℂ) n + crit243_ω *
        fs243_T (q : ℂ) (-((q : ℂ) * crit243_ω)) (-((q : ℂ) * crit243_ω ^ 2)) n)) =
        fun N ↦ fc243_d (q : ℂ) 0 - fc243_d (q : ℂ) N := by
      funext N
      rw [sum_congr rfl fun n _ ↦ fc243_tel hQ n, sum_range_sub']
    rw [e, show 1 + crit243_ω = fc243_d (q : ℂ) 0 - 0 by simp [fc243_d, fc243_t, apoch]]
    exact tendsto_const_nhds.sub hdlim
  have key := tendsto_nhds_unique hsum h2
  rw [hts.tsum_add (hRF.summable.mul_left crit243_ω), tsum_mul_left, hRF.tsum_eq] at key
  rw [mtχ, Complex.ofReal_tsum, tsum_congr (fc243_term_chi hq)]
  linear_combination key

lemma fc243_term_rho {q : ℝ} (hq : |q| ≤ 1 / 2) (n : ℕ) :
    fs243_T ((q : ℂ) ^ 2) ((q : ℂ) ^ 3 * crit243_ω) ((q : ℂ) * crit243_ω ^ 2) n =
      ((q ^ (2 * n ^ 2 + 2 * n) * apoch q (q ^ 2) 0 (n + 1) /
        apoch (q ^ 3) (q ^ 6) 0 (n + 1) : ℝ) : ℂ) * (1 - (q : ℂ) * crit243_ω) := by
  have hQ := fc243_norm_real hq
  have hω1 : ‖crit243_ω‖ = 1 := fc243_norm_ω
  have hq1 : ‖(q : ℂ)‖ ≤ 1 := by linarith
  have hQ2 : ‖(q : ℂ) ^ 2‖ ≤ 1 / 2 := by rw [norm_pow]; nlinarith [norm_nonneg (q : ℂ)]
  have hβ : ‖(q : ℂ) ^ 3 * crit243_ω‖ ≤ 1 / 2 := by
    rw [norm_mul, hω1, mul_one, norm_pow]
    have : ‖(q : ℂ)‖ ^ 3 ≤ ‖(q : ℂ)‖ := pow_le_of_le_one (norm_nonneg _) hq1 (by norm_num)
    linarith
  have hτ : ‖(q : ℂ) * crit243_ω ^ 2‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow, hω1, one_pow, mul_one]; exact hQ
  have hqω : ‖(q : ℂ) * crit243_ω‖ ≤ 1 / 2 := by rw [norm_mul, hω1, mul_one]; exact hQ
  have hA := fs243_apoch_ne hQ hQ2 0 (n + 1)
  have hB := fs243_apoch_ne hβ hQ2 0 n
  have hC := fs243_apoch_ne hτ hQ2 0 (n + 1)
  have h1 := fs243_one_sub_ne hqω
  have he : ((q : ℂ) ^ 3 * crit243_ω) ^ n * ((q : ℂ) * crit243_ω ^ 2) ^ n *
      ((q : ℂ) ^ 2) ^ (n * (n - 1)) = (q : ℂ) ^ (2 * n ^ 2 + 2 * n) := by
    rw [← mul_pow, show (q : ℂ) ^ 3 * crit243_ω * ((q : ℂ) * crit243_ω ^ 2) = (q : ℂ) ^ 4 by
      linear_combination (q : ℂ) ^ 4 * fc243_ω_cube, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel]; ring
  push_cast [fc243_cast_apoch]
  rw [fs243_T, he, fc243_apoch_rho, fs243_apoch_shift ((q : ℂ) * crit243_ω) ((q : ℂ) ^ 2) n,
    show (q : ℂ) * crit243_ω * (q : ℂ) ^ 2 = (q : ℂ) ^ 3 * crit243_ω by ring]
  generalize apoch (q : ℂ) ((q : ℂ) ^ 2) 0 (n + 1) = A at *
  generalize apoch ((q : ℂ) ^ 3 * crit243_ω) ((q : ℂ) ^ 2) 0 n = B at *
  generalize apoch ((q : ℂ) * crit243_ω ^ 2) ((q : ℂ) ^ 2) 0 (n + 1) = C at *
  field_simp

/-- **v243 Theorem 262, Step 1 for `ρ`**: `(1 − qω) ρ(q) = F_{q³ω}(qω²; q²)` for real
`|q| ≤ 1/2`, `ω = ω₃`. [formalises: v243 Theorem 262 (Step 1, χ and ρ)] -/
theorem mtρ_eq {q : ℝ} (hq : |q| ≤ 1 / 2) :
    (mtρ q : ℂ) * (1 - (q : ℂ) * crit243_ω) =
      Fs ((q : ℂ) ^ 2) ((q : ℂ) ^ 3 * crit243_ω) ((q : ℂ) * crit243_ω ^ 2) := by
  have hQ := fc243_norm_real hq
  have hω1 : ‖crit243_ω‖ = 1 := fc243_norm_ω
  have hq1 : ‖(q : ℂ)‖ ≤ 1 := by linarith
  have hQ2 : ‖(q : ℂ) ^ 2‖ ≤ 1 / 2 := by rw [norm_pow]; nlinarith [norm_nonneg (q : ℂ)]
  have hβ : ‖(q : ℂ) ^ 3 * crit243_ω‖ ≤ 1 / 2 := by
    rw [norm_mul, hω1, mul_one, norm_pow]
    have : ‖(q : ℂ)‖ ^ 3 ≤ ‖(q : ℂ)‖ := pow_le_of_le_one (norm_nonneg _) hq1 (by norm_num)
    linarith
  have hτ : ‖(q : ℂ) * crit243_ω ^ 2‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_pow, hω1, one_pow, mul_one]; exact hQ
  have hRF := fs243_rogers_fine hQ2 hβ hτ
  rw [mtρ, Complex.ofReal_tsum, ← tsum_mul_right]
  exact (tsum_congr (fc243_term_rho hq)).symm.trans hRF.tsum_eq

end MockTheta.V243
