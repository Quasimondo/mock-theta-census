module

public import MockTheta.IrrDegree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# v239, Lemma P321 (b) at the point `x = 1/b`: `|log |Φ_n(x)|| ≤ 2` for `|x| ≤ 1/2`

v239 bounds `|log_b Φ_d(b) − φ(d)|`; we need the reversed form at `x = 1/b`, which follows from
the same Möbius inversion: `Σ_{d | n} log |Φ_d(x)| = log (1 − xⁿ)`, so
`|log |Φ_n(x)|| ≤ Σ_{m | n} |log |1 − x^m|| ≤ Σ_{m ≥ 1} 2|x|^m ≤ 2`. Hence
`|log |g_{M,k}(x)|| ≤ 2 Σ_{d ≤ M} ⌊k/d⌋ ≤ 2k (1 + log M)`.
-/

@[expose] public section

open Finset Polynomial Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace MockTheta.V239

variable {x : ℝ} (hx : |x| ≤ 1 / 2)
include hx

omit hx in
lemma abs_log_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) : |log (1 - t)| ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have hneg : log (1 - t) ≤ 0 := log_nonpos h1.le (by linarith)
  rw [abs_of_nonpos hneg]
  have := log_le_sub_one_of_pos (inv_pos.2 h1)
  rw [log_inv] at this
  have e : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  rw [e, le_div_iff₀ h1] at this
  nlinarith

omit hx in
/-- `|log u| ≤ 2t` for `1 − t ≤ u ≤ 1 + t`, `0 ≤ t ≤ 1/2`. -/
lemma abs_log_le_of {u t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (h1 : 1 - t ≤ u) (h2 : u ≤ 1 + t) :
    |log u| ≤ 2 * t := by
  have hu : 0 < u := by linarith
  rcases le_total u 1 with hu1 | hu1
  · have hl := abs_log_one_sub_le ht0 ht
    rw [abs_of_nonpos (log_nonpos hu.le hu1)]
    rw [abs_of_nonpos (log_nonpos (by linarith) (by linarith))] at hl
    have := log_le_log (by linarith) h1
    linarith
  · rw [abs_of_nonneg (log_nonneg hu1)]
    linarith [log_le_sub_one_of_pos hu]

omit hx in
lemma eval_cyc_prod (y : ℝ) {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, (cyclotomic d ℝ).eval y = y ^ n - 1 := by
  rw [← eval_prod, prod_cyclotomic_eq_X_pow_sub_one hn]; simp

lemma eval_cyc_ne_zero {d : ℕ} (hd : 0 < d) : (cyclotomic d ℝ).eval x ≠ 0 := by
  have h := eval_cyc_prod x hd
  have hne : x ^ d - 1 ≠ 0 := by
    have : |x ^ d| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) (by linarith) hd.ne'
    intro h0; rw [sub_eq_zero.1 h0, abs_one] at this; exact lt_irrefl _ this
  rw [← h] at hne
  exact (prod_ne_zero_iff.1 hne) d (Nat.mem_divisors_self d hd.ne')

/-- `|log |Φ_n(x)|| ≤ 2` for `|x| ≤ 1/2`. -/
theorem abs_log_cyc_le {n : ℕ} (hn : 0 < n) : |log (abs ((cyclotomic n ℝ).eval x))| ≤ 2 := by
  set f : ℕ → ℝ := fun d ↦ log |(cyclotomic d ℝ).eval x|
  set g : ℕ → ℝ := fun m ↦ log |x ^ m - 1|
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    simp only [f, g]
    rw [← eval_cyc_prod x hm, abs_prod, log_prod]
    intro d hd
    exact abs_ne_zero.2 (eval_cyc_ne_zero hx (Nat.pos_of_mem_divisors hd))
  have hinv := (sum_eq_iff_sum_smul_moebius_eq.1 hfg) n hn
  set y := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hg : ∀ m, 0 < m → |g m| ≤ 2 * y ^ m := by
    intro m hm
    have hxm : y ^ m ≤ 1 / 2 := (pow_le_of_le_one hy0 (by linarith) hm.ne').trans hx
    have hxa : |x ^ m| = y ^ m := abs_pow x m
    simp only [g]
    rw [abs_sub_comm]
    refine abs_log_le_of (pow_nonneg hy0 m) hxm ?_ ?_
    · have := le_abs_self (x ^ m); rw [hxa] at this
      have := abs_sub_abs_le_abs_sub 1 (x ^ m); rw [abs_one, hxa] at this; linarith
    · have := abs_sub (1 : ℝ) (x ^ m); rw [abs_one, hxa] at this; linarith
  change |f n| ≤ 2
  rw [← hinv]
  calc |∑ y ∈ n.divisorsAntidiagonal, μ y.1 • g y.2|
      ≤ ∑ y ∈ n.divisorsAntidiagonal, |g y.2| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        rw [zsmul_eq_mul, abs_mul]
        have : |((μ y.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        nlinarith [abs_nonneg (g y.2)]
    _ = ∑ i ∈ n.divisors, |g i| := Nat.sum_divisorsAntidiagonal' (fun _ b ↦ |g b|)
    _ ≤ ∑ i ∈ n.divisors, 2 * y ^ i :=
        sum_le_sum fun i hi ↦ hg i (Nat.pos_of_mem_divisors hi)
    _ ≤ ∑ i ∈ Ico 1 (n + 1), 2 * y ^ i := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ by positivity
        rw [Nat.divisors] at hi
        exact (mem_filter.1 hi).1
    _ ≤ 2 := by
        rw [sum_Ico_eq_sum_range, add_tsub_cancel_right, ← mul_sum]
        have hs : (∑ j ∈ range n, y ^ (1 + j)) * (1 - y) ≤ y := by
          have : (∑ j ∈ range n, y ^ (1 + j)) * (1 - y) = y * (1 - y ^ n) := by
            simp_rw [pow_add, pow_one]
            rw [← mul_sum, mul_assoc, ← neg_sub y 1, mul_neg, geom_sum_mul]; ring
          rw [this]; nlinarith [pow_nonneg hy0 n]
        have : ∑ j ∈ range n, y ^ (1 + j) ≤ 1 := by
          by_contra h; push Not at h; nlinarith
        linarith

/-- `|log |g_{M,k}(x)|| ≤ 2k (1 + log M)`. -/
theorem abs_log_gM_le (M k : ℕ) :
    (gM M k).eval₂ (Int.castRingHom ℝ) x ≠ 0 ∧
      |log (abs ((gM M k).eval₂ (Int.castRingHom ℝ) x))| ≤ 2 * k * (1 + log M) := by
  have e : (gM M k).eval₂ (Int.castRingHom ℝ) x =
      ∏ d ∈ Icc 1 M, ((cyclotomic d ℝ).eval x) ^ (k / d) := by
    rw [eval₂_eq_eval_map, gM, Polynomial.map_prod, eval_prod]
    simp [Polynomial.map_pow, map_cyclotomic]
  have hne : ∀ d ∈ Icc 1 M, (cyclotomic d ℝ).eval x ≠ 0 := fun d hd ↦
    eval_cyc_ne_zero hx (by have := (mem_Icc.1 hd).1; omega)
  refine ⟨by rw [e]; exact prod_ne_zero_iff.2 fun d hd ↦ pow_ne_zero _ (hne d hd), ?_⟩
  rw [e, abs_prod, log_prod fun d hd ↦ by
    rw [abs_pow]; exact pow_ne_zero _ (abs_ne_zero.2 (hne d hd))]
  simp_rw [abs_pow, Real.log_pow]
  calc |∑ d ∈ Icc 1 M, ((k / d : ℕ) : ℝ) * log (abs ((cyclotomic d ℝ).eval x))|
      ≤ ∑ d ∈ Icc 1 M, ((k / d : ℕ) : ℝ) * 2 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd ↦ ?_)
        rw [abs_mul, Nat.abs_cast]
        gcongr
        exact abs_log_cyc_le hx (by have := (mem_Icc.1 hd).1; omega)
    _ ≤ ∑ d ∈ Icc 1 M, (k : ℝ) * (d : ℝ)⁻¹ * 2 := by
        refine sum_le_sum fun d hd ↦ ?_
        gcongr
        rw [← div_eq_mul_inv]; exact Nat.cast_div_le
    _ = 2 * k * (harmonic M : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * k * (1 + log M) := by
        gcongr; exact harmonic_le_one_add_log M

end MockTheta.V239
