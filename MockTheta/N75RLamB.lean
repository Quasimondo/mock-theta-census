module

public import MockTheta.N75RLamA
public import MockTheta.N75ACor54
public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic

/-!
# v193 Theorem 203 and Corollary 54 (a): the first three coefficients of `Λ`

`L₃ = 5π³/162`, `L₅ = 17π⁵/5832` (from the Fourier series of the Bernoulli polynomials
`B₃(1/6) = 5/108`, `B₅(1/6) = −170/7776`), so that the coefficients of `Λ` are
`2/3`, `(5πi/54)·y^{−1}`, `−(17π²/432)·y^{−2}`; with the expansion of `Λ` this gives the
expansion `Ψ(e(−1/N))e(−1/(24N)) = lead + 2/3 + (5πi/54)N^{−1} + O(N^{−2})` of Corollary 54 (a).
-/

@[expose] public section

open Filter Topology Finset Complex QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N75

/-! ### `L₃` and `L₅` -/

lemma n75_r_bern3 : (Polynomial.bernoulli 3).eval (1 / 6 : ℚ) = 5 / 108 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three]
  norm_num [Nat.choose]

lemma n75_r_bern5 : (Polynomial.bernoulli 5).eval (1 / 6 : ℚ) = -170 / 7776 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ, Polynomial.eval_add,
    Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add, _root_.bernoulli_one]
  rw [bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 3 ≠ 1), bernoulli'_three,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 5 ≠ 1),
    bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by norm_num)]
  norm_num [Nat.choose]

lemma n75_r_sin_series {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * k + 1) * Real.sin (π * ((n : ℝ) + 1) / 3))
      ((-1 : ℝ) ^ (k + 1) * (2 * π) ^ (2 * k + 1) / 2 / (2 * k + 1)! *
        (((Polynomial.bernoulli (2 * k + 1)).eval (1 / 6 : ℚ) : ℚ) : ℝ)) := by
  have h := hasSum_one_div_nat_pow_mul_sin hk (x := 1 / 6) ⟨by norm_num, by norm_num⟩
  have e : (1 / 6 : ℝ) = (algebraMap ℚ ℝ) (1 / 6 : ℚ) := by simp
  rw [e, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_mul, Real.sin_zero,
    sub_zero] at h1
  convert h1 using 2 with n
  · rw [show (algebraMap ℚ ℝ) (1 / 6) = 1 / 6 by simp]; push_cast; ring_nf
  · simp [eq_ratCast]

/-- `L₃ = 5π³/162`. -/
theorem n75_r_L3 : n75_r_Lc 1 = 5 * (π : ℂ) ^ 3 / 162 := by
  have h := n75_r_sin_series (k := 1) one_ne_zero 
  rw [n75_r_bern3] at h
  simp only [n75_r_Lc, one_ne_zero, ↓reduceIte]
  have hc := (Complex.hasSum_ofReal.2 h).tsum_eq
  convert hc using 1
  · refine tsum_congr fun n ↦ ?_
    rw [n75_sk]; push_cast; ring
  · simp [Nat.factorial]; ring

/-- `L₅ = 17π⁵/5832`. -/
theorem n75_r_L5 : n75_r_Lc 2 = 17 * (π : ℂ) ^ 5 / 5832 := by
  have h := n75_r_sin_series (k := 2) two_ne_zero 
  rw [n75_r_bern5] at h
  simp only [n75_r_Lc, two_ne_zero, ↓reduceIte]
  have hc := (Complex.hasSum_ofReal.2 h).tsum_eq
  convert hc using 1
  · refine tsum_congr fun n ↦ ?_
    rw [n75_sk]; push_cast; ring
  · simp [Nat.factorial]; ring

/-! ### The first three coefficients -/

lemma n75_r_lamCoef_one {y : ℝ} (hy : 0 < y) :
    n75_r_lamCoef 1 y = 5 * π * I / 54 / y := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [n75_r_lamCoef, n75_r_L3]
  simp
  field_simp
  ring

lemma n75_r_lamCoef_two {y : ℝ} (hy : 0 < y) :
    n75_r_lamCoef 2 y = -(17 * π ^ 2 / 432) / y ^ 2 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [n75_r_lamCoef, n75_r_L5]
  have h3 : ((2 * 2 - 1)‼ : ℂ) = 3 := by norm_num [Nat.doubleFactorial]
  rw [h3]
  field_simp
  rw [I_sq]; norm_num

/-- The three-term expansion of `Λ`:
`‖Λ(y) − 2/3 − (5πi/54)y^{−1} + (17π²/432)y^{−2}‖ ≤ C·y^{−3}` for `y ≥ 1`. -/
theorem n75_r_Lam_three :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖n75_Lam y - (2 / 3 + 5 * π * I / 54 / y - 17 * π ^ 2 / 432 / y ^ 2)‖ ≤ C / y ^ 3 := by
  obtain ⟨C, hC⟩ := n75_r_Lam_expansion 3
  refine ⟨C, fun y hy ↦ ?_⟩
  have h := hC y hy
  have hy0 : 0 < y := by linarith
  rw [sum_range_succ, sum_range_succ, sum_range_one, n75_r_lamCoef_zero, n75_r_lamCoef_one hy0,
    n75_r_lamCoef_two hy0] at h
  convert h using 3
  ring

/-- The two-term expansion of `Λ`: `‖Λ(y) − 2/3 − (5πi/54)y^{−1}‖ ≤ C·y^{−2}` for `y ≥ 1`. -/
theorem n75_r_Lam_two :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → ‖n75_Lam y - (2 / 3 + 5 * π * I / 54 / y)‖ ≤ C / y ^ 2 := by
  obtain ⟨C, hC⟩ := n75_r_Lam_expansion 2
  refine ⟨C, fun y hy ↦ ?_⟩
  have h := hC y hy
  have hy0 : 0 < y := by linarith
  rwa [sum_range_succ, sum_range_one, n75_r_lamCoef_zero, n75_r_lamCoef_one hy0] at h

/-! ### Corollary 54 (a) -/

/-- **Corollary 54 (a)**, the expansion: there is `C` with, for every `N ≥ 1` and the radial
limit `X = Ψ(e(−1/N))`,
`‖X·e(−1/(24N)) − (−(1/3)(2 + (−1)^N)e^{iπ/4}N^{1/2}e^{iπN/3}) − 2/3 − (5πi/54)N^{−1}‖ ≤ C/N²`. -/
theorem n75_r_cor54a_expansion :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ X : ℂ,
      Tendsto (fun t : ℝ ↦ n75_Psi (cexp (-(2 * π * I / N)) * cexp (-(t : ℂ)))) (𝓝[>] 0)
        (𝓝 X) →
      ‖X * cexp (-(2 * π * I / (24 * N))) -
          (-(1 / 3) * (2 + (-1) ^ N) * cexp (π * I / 4) * ((√(N : ℝ) : ℝ) : ℂ) *
            cexp (π * I * N / 3)) - 2 / 3 - 5 * π * I / 54 / N‖ ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := n75_r_Lam_two
  refine ⟨C, fun N hN X hX ↦ ?_⟩
  have e := tendsto_nhds_unique hX (n75_cor54a hN).2
  have hE0 := Complex.exp_ne_zero (-(2 * π * I / (24 * N)))
  rw [e, div_mul_cancel₀ _ hE0]
  have h := hC N (by exact_mod_cast hN)
  convert h using 2
  push_cast
  ring

end MockTheta.N75
