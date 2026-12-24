module

public import MockTheta.N75AObs
public import QSeries.Analytic.ErfcxExpansion
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic

/-!
# v193 Theorem 203: the asymptotic expansion of `Λ`

`L_{2m+1} = Σ_{k≥1} sin(πk/3)/k^{2m+1}` (`n75_r_Lc`, the limit of the partial sums, `π/3` for
`m = 0`), and for every `J ≥ 1` and `y > 0`:

    ‖Λ(y) − Σ_{m<J} (2/π)·(2m − 1)!!·L_{2m+1}·(3i/(2πy))^m‖ ≤ C_J·y^{−J}

(`n75_r_Lam_expansion_pos`), from the expansion of `erfcx` with remainder
(`QSeries.Analytic.norm_erfcx_sub_sum_le`) at `w_k = k(πy/3)^{1/2}e^{iπ/4}`,
`Re w_k = k(πy/6)^{1/2}`.
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N75

/-! ### The constants `L_{2m+1}` -/

/-- `L_{2m+1} = Σ_{k≥1} sin(πk/3)/k^{2m+1}` (`π/3` for `m = 0`, where the series converges
conditionally, `n75_L1_eq`). -/
def n75_r_Lc (m : ℕ) : ℂ :=
  if m = 0 then (π : ℂ) / 3 else ∑' k : ℕ, n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)

lemma n75_r_norm_term_le (k m : ℕ) (hm : 1 ≤ m) :
    ‖n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  rw [norm_div, norm_pow, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ (2 * m + 1) :=
    pow_le_pow_right₀ hk (by lia)
  calc ‖n75_sk k‖ / ((k : ℝ) + 1) ^ (2 * m + 1) ≤ 1 / ((k : ℝ) + 1) ^ (2 * m + 1) :=
        div_le_div_of_nonneg_right (n75_norm_s_le k) (by positivity)
    _ ≤ 1 / ((k : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le (by positivity) h1

lemma n75_r_summable_term (m : ℕ) (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)) :=
  Summable.of_norm_bounded n75_summable_inv_sq fun k ↦ n75_r_norm_term_le k m hm

/-- The partial sums of `L_{2m+1}` converge to `n75_r_Lc m`. -/
theorem n75_r_Lc_tendsto (m : ℕ) :
    Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)) atTop
      (𝓝 (n75_r_Lc m)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [n75_r_Lc, ↓reduceIte, mul_zero, zero_add, pow_one]
    exact n75_L1_eq
  · simp only [n75_r_Lc, hm.ne', ↓reduceIte]
    exact (n75_r_summable_term m hm).hasSum.tendsto_sum_nat

/-! ### The coefficients -/

/-- `(2m)! = 2^m·m!·(2m − 1)!!`. -/
lemma n75_r_factorial_two_mul (m : ℕ) : (2 * m)! = 2 ^ m * m ! * (2 * m - 1)‼ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * n + 1)
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, Nat.doubleFactorial_two_mul] at h
    rw [h, show 2 * (n + 1) - 1 = 2 * n + 1 by lia]

/-- The coefficient `(2/π)·(2m − 1)!!·L_{2m+1}·(3i/(2πy))^m` of `Λ`. -/
def n75_r_lamCoef (m : ℕ) (y : ℝ) : ℂ :=
  2 / π * ((2 * m - 1)‼ : ℂ) * n75_r_Lc m * (3 * I / (2 * π * y)) ^ m

/-- `T_m(y) = (2/√π)(−1)^m(2m)!/(m!(2c)^{2m+1})`, `c = (πy/3)^{1/2}e^{iπ/4}`. -/
def n75_r_T (y : ℝ) (m : ℕ) : ℂ :=
  2 / ((√π : ℝ) : ℂ) * ((-1) ^ m * ((2 * m)! : ℂ) /
    ((m ! : ℂ) * (2 * (((√(π * y / 3) : ℝ) : ℂ) * cexp (π * I / 4))) ^ (2 * m + 1)))

lemma n75_r_T_coef {y : ℝ} (hy : 0 < y) (m : ℕ) :
    2 * cexp (π * I / 4) * ((√(y / 3) : ℝ) : ℂ) * n75_r_T y m * n75_r_Lc m =
      n75_r_lamCoef m y := by
  set a : ℝ := √(π * y / 3) with ha_def
  set b : ℝ := √(y / 3) with hb_def
  set e := cexp (π * I / 4)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hab : √π * b = a := by rw [ha_def, hb_def, ← Real.sqrt_mul Real.pi_pos.le]; ring_nf
  have hab' : ((√π : ℝ) : ℂ) * (b : ℂ) = a := by rw [← ofReal_mul, hab]
  have ha2 : (a : ℂ) ^ 2 = π * y / 3 := by
    rw [← ofReal_pow, ha_def, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hpp : ((√π : ℝ) : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have he : e * e = I := n75_exp_pi_four_sq
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have hpow : (2 * ((a : ℂ) * e)) ^ (2 * m + 1) = 2 * 4 ^ m * a * e * (π * y / 3) ^ m * I ^ m := by
    have h1 : (2 : ℂ) ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    have h2 : (a : ℂ) ^ (2 * m + 1) = a * (π * y / 3) ^ m := by rw [pow_succ, pow_mul, ha2]; ring
    have h3 : e ^ (2 * m + 1) = e * I ^ m := by rw [pow_succ, pow_mul, sq, he]; ring
    rw [mul_pow, mul_pow, h1, h2, h3]; ring
  have hfac : ((2 * m)! : ℂ) = 2 ^ m * (m ! : ℂ) * ((2 * m - 1)‼ : ℂ) := by
    exact_mod_cast n75_r_factorial_two_mul m
  have hI : I ^ m * I ^ m = (-1) ^ m := by rw [← mul_pow, I_mul_I]
  have e1 : (3 * I / (2 * π * y)) ^ m = 3 ^ m * I ^ m / (2 ^ m * (π : ℂ) ^ m * (y : ℂ) ^ m) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow]
  have e2 : ((π : ℂ) * y / 3) ^ m = (π : ℂ) ^ m * (y : ℂ) ^ m / 3 ^ m := by rw [div_pow, mul_pow]
  have e3 : (4 : ℂ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hs0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hsp.ne'
  have hI0 : I ^ m ≠ 0 := pow_ne_zero _ I_ne_zero
  have hm0 : (m ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  rw [n75_r_T, n75_r_lamCoef, hpow, e2, e3, hfac, e1, ← hI, ← hab', ← hpp]
  field_simp

/-! ### The remainder -/

lemma n75_r_w_re (y : ℝ) (k : ℕ) :
    (n75_wk y k).re = ((k : ℝ) + 1) * √(π * y / 3) * (√2 / 2) := by
  have he : cexp (π * I / 4) = ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [n75_wk, he, show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]
  ring

/-- `δ_J(k) = erfcx(w_k) − Σ_{m<J} T_m/(k+1)^{2m+1}`. -/
def n75_r_delta (J : ℕ) (y : ℝ) (k : ℕ) : ℂ :=
  erfcx (n75_wk y k) - ∑ m ∈ range J, n75_r_T y m * (1 / ((k : ℂ) + 1) ^ (2 * m + 1))

lemma n75_r_sum_T (J : ℕ) (y : ℝ) (k : ℕ) :
    ∑ m ∈ range J, n75_r_T y m * (1 / ((k : ℂ) + 1) ^ (2 * m + 1)) =
      2 / ((√π : ℝ) : ℂ) * ∑ m ∈ range J,
        (-1) ^ m * ((2 * m)! : ℂ) / ((m ! : ℂ) * (2 * n75_wk y k) ^ (2 * m + 1)) := by
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hw : 2 * n75_wk y k = ((k : ℂ) + 1) * (2 * (((√(π * y / 3) : ℝ) : ℂ) * cexp (π * I / 4))) :=
    by rw [n75_wk]; ring
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  rw [n75_r_T, hw]
  simp only [mul_pow]
  field_simp

lemma n75_r_delta_bound {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 < y) (k : ℕ) :
    ‖n75_sk k * n75_r_delta J y k‖ ≤
      2 / √π * ((2 * J)! / (J ! * (√2 * √(π * y / 3)) ^ (2 * J + 1))) *
        (1 / ((k : ℝ) + 1) ^ 2) := by
  set a := √(π * y / 3)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < √2 := by positivity
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hre : 0 < (n75_wk y k).re := by rw [n75_r_w_re]; positivity
  have h := norm_erfcx_sub_sum_le hre J
  rw [← n75_r_sum_T, ← n75_r_delta] at h
  have h2re : 2 * (n75_wk y k).re = ((k : ℝ) + 1) * (√2 * a) := by
    rw [n75_r_w_re]
    ring
  rw [h2re, mul_pow] at h
  rw [norm_mul]
  have hpow : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ (2 * J + 1) := pow_le_pow_right₀ hk (by lia)
  have hB : 0 ≤ 2 / √π * ((2 * J)! / (J ! * (√2 * a) ^ (2 * J + 1))) := by positivity
  calc ‖n75_sk k‖ * ‖n75_r_delta J y k‖
      ≤ 1 * (2 / √π * ((2 * J)! /
          (J ! * (((k : ℝ) + 1) ^ (2 * J + 1) * (√2 * a) ^ (2 * J + 1))))) :=
        mul_le_mul (n75_norm_s_le k) h (norm_nonneg _) zero_le_one
    _ = 2 / √π * ((2 * J)! / (J ! * (√2 * a) ^ (2 * J + 1))) *
          (1 / ((k : ℝ) + 1) ^ (2 * J + 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hpow) hB

lemma n75_r_summable_delta {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 < y) :
    Summable (fun k ↦ n75_sk k * n75_r_delta J y k) :=
  Summable.of_norm_bounded (n75_summable_inv_sq.mul_left _) (n75_r_delta_bound hJ hy)

/-- `Λ(y) = 2e^{iπ/4}(y/3)^{1/2}·(Σ_{m<J} T_m L_{2m+1} + Σ_k s_kδ_J(k))` for `J ≥ 1`. -/
theorem n75_r_Lam_repr {J : ℕ} (hJ : 1 ≤ J) {y : ℝ} (hy : 0 < y) :
    n75_Lam y = 2 * cexp (π * I / 4) * ((√(y / 3) : ℝ) : ℂ) *
      (∑ m ∈ range J, n75_r_T y m * n75_r_Lc m + ∑' k, n75_sk k * n75_r_delta J y k) := by
  have hlim : Tendsto (fun K ↦ ∑ k ∈ range K, n75_sk k * erfcx (n75_wk y k)) atTop
      (𝓝 (∑ m ∈ range J, n75_r_T y m * n75_r_Lc m + ∑' k, n75_sk k * n75_r_delta J y k)) := by
    refine ((tendsto_finsetSum _ fun m _ ↦ (n75_r_Lc_tendsto m).const_mul (n75_r_T y m)).add
      (n75_r_summable_delta hJ hy).hasSum.tendsto_sum_nat).congr fun K ↦ ?_
    simp only [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [n75_r_delta, mul_sub, mul_sum]
    have : ∑ m ∈ range J, n75_sk k * (n75_r_T y m * (1 / ((k : ℂ) + 1) ^ (2 * m + 1))) =
        ∑ m ∈ range J, n75_r_T y m * (n75_sk k / ((k : ℂ) + 1) ^ (2 * m + 1)) :=
      sum_congr rfl fun m _ ↦ by ring
    rw [this]; ring
  rw [n75_Lam, hlim.limUnder_eq]

/-- **The asymptotic expansion of `Λ`** (`J ≥ 1`, `y > 0`):
`‖Λ(y) − Σ_{m<J}(2/π)(2m − 1)!!L_{2m+1}(3i/(2πy))^m‖ ≤ C·y^{−J}`. -/
theorem n75_r_Lam_expansion_pos {J : ℕ} (hJ : 1 ≤ J) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y → ‖n75_Lam y - ∑ m ∈ range J, n75_r_lamCoef m y‖ ≤ C / y ^ J := by
  set S := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  refine ⟨2 * (2 / √π * ((2 * J)! / J !)) * S / (√2 ^ (2 * J + 1) * √π * (π / 3) ^ J),
    fun y hy ↦ ?_⟩
  set a := √(π * y / 3) with ha_def
  set b := √(y / 3) with hb_def
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hs2 : 0 < √2 := by positivity
  have hab : √π * b = a := by rw [ha_def, hb_def, ← Real.sqrt_mul Real.pi_pos.le]; ring_nf
  have ha2 : a ^ 2 = π * y / 3 := Real.sq_sqrt (by positivity)
  set e := cexp (π * I / 4)
  have hrem : n75_Lam y - ∑ m ∈ range J, n75_r_lamCoef m y =
      2 * e * (b : ℂ) * ∑' k, n75_sk k * n75_r_delta J y k := by
    have hs : ∑ m ∈ range J, n75_r_lamCoef m y =
        2 * e * (b : ℂ) * ∑ m ∈ range J, n75_r_T y m * n75_r_Lc m := by
      rw [mul_sum]
      exact sum_congr rfl fun m _ ↦ by rw [← n75_r_T_coef hy m]; ring
    rw [n75_r_Lam_repr hJ hy, hs]
    ring
  set B := 2 / √π * ((2 * J)! / (J ! * (√2 * a) ^ (2 * J + 1)))
  have htsum : ‖∑' k, n75_sk k * n75_r_delta J y k‖ ≤ B * S := by
    rw [← tsum_mul_left]
    exact tsum_of_norm_bounded ((n75_summable_inv_sq.mul_left _).hasSum) (n75_r_delta_bound hJ hy)
  have he' : e = cexp (((π / 4 : ℝ) : ℂ) * I) := by simp only [e]; congr 1; push_cast; ring
  rw [hrem, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, he', Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  calc 2 * 1 * b * ‖∑' k, n75_sk k * n75_r_delta J y k‖ ≤ 2 * 1 * b * (B * S) := by gcongr
    _ = _ := by
      simp only [B]
      have hpow : (√2 * a) ^ (2 * J + 1) = √2 ^ (2 * J + 1) * (√π * b) * ((π / 3) ^ J * y ^ J) := by
        rw [mul_pow, hab, pow_succ a, pow_mul, ha2]; ring
      rw [hpow]
      have hy0 : 0 < y ^ J := pow_pos hy J
      have hf : (0 : ℝ) < J ! := Nat.cast_pos.2 (Nat.factorial_pos J)
      field_simp

/-- `L₁ = π/3`, so the first coefficient is `(2/π)·L₁ = 2/3`. -/
lemma n75_r_lamCoef_zero (y : ℝ) : n75_r_lamCoef 0 y = 2 / 3 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp [n75_r_lamCoef, n75_r_Lc]
  field_simp

/-- **The asymptotic expansion of `Λ`**: for every `J` there is `C` with
`‖Λ(y) − Σ_{m<J}(2/π)(2m − 1)!!L_{2m+1}(3i/(2πy))^m‖ ≤ C·y^{−J}` for `y ≥ 1`. -/
theorem n75_r_Lam_expansion (J : ℕ) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ‖n75_Lam y - ∑ m ∈ range J, n75_r_lamCoef m y‖ ≤ C / y ^ J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · obtain ⟨C, hC⟩ := n75_r_Lam_expansion_pos (J := 1) le_rfl
    refine ⟨|C| + 2 / 3, fun y hy ↦ ?_⟩
    have h := hC y (by linarith)
    simp only [range_one, sum_singleton, n75_r_lamCoef_zero, pow_one] at h
    simp only [range_zero, sum_empty, sub_zero, pow_zero, div_one]
    have h1 : C / y ≤ |C| := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [le_abs_self C, abs_nonneg C]
    calc ‖n75_Lam y‖ ≤ ‖n75_Lam y - 2 / 3‖ + ‖(2 / 3 : ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ |C| + 2 / 3 := by
        have : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by
          rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, norm_real,
            Real.norm_of_nonneg (by norm_num)]
        linarith
  · obtain ⟨C, hC⟩ := n75_r_Lam_expansion_pos hJ
    exact ⟨C, fun y hy ↦ hC y (by linarith)⟩

end MockTheta.N75
