module

public import MockTheta.IrrLemmas239
import Mathlib.Tactic

/-!
# v243 Lemma P328 (a2): the cyclotomic estimate at negative bases

For every real `b` with `|b| ≥ 2` and every `d ≥ 1`,
`|log |Φ_d(b)| − φ(d) log |b|| ≤ Σ_{m ≥ 1} |log |1 − b^{−m}||`, a constant depending only on `b`.
The proof is that of v239 Lemma P321 (b) (`abs_log_cyc_sub_le`), by Möbius inversion of
`Σ_{d ∣ m} Φ_d(b) = b^m − 1`.
-/

@[expose] public section

open Finset Polynomial Real

namespace MockTheta.V239

/-- `|log |1 − y|| ≤ 2|y|` for `|y| ≤ 1/2`. -/
lemma v243_abs_log_abs_one_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) : |log (abs (1 - y))| ≤ 2 * |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - y)]
    exact abs_log_one_sub_le h hy
  · rw [abs_of_nonpos h] at hy ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 - y)]
    have h1 : 0 ≤ log (1 - y) := log_nonneg (by linarith)
    rw [abs_of_nonneg h1]
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 - y)
    linarith

section P328a2

variable {b : ℝ} (hb : 2 ≤ |b|)
include hb

lemma v243_abs_log_le (m : ℕ) : |log (abs (1 - b⁻¹ ^ m))| ≤ 2 * |b|⁻¹ ^ m := by
  have hb0 : 0 ≤ |b|⁻¹ := inv_nonneg.2 (abs_nonneg b)
  have hb1 : |b|⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hb
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have e : |b⁻¹ ^ m| = |b|⁻¹ ^ m := by rw [abs_pow, abs_inv]
    rw [← e]
    refine v243_abs_log_abs_one_sub_le ?_
    rw [e]
    exact (pow_le_of_le_one hb0 (by linarith) hm.ne').trans hb1

lemma v243_summable : Summable fun m : ℕ ↦ |log (abs (1 - b⁻¹ ^ m))| := by
  have hb0 : 0 ≤ |b|⁻¹ := inv_nonneg.2 (abs_nonneg b)
  have hb1 : |b|⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (v243_abs_log_le hb)
    ((summable_geometric_of_lt_one hb0 hb1).mul_left 2)

/-- `|log |Φ_n(b)| − φ(n) log (abs b)| ≤ Σ_m |log |1 − b^{−m}||` for `|b| ≥ 2`, `n ≥ 1`. -/
lemma v243_abs_log_cyc_sub_le {n : ℕ} (hn : 0 < n) :
    |log (abs ((cyclotomic n ℝ).eval b)) - n.totient * log (abs b)| ≤
      ∑' m : ℕ, |log (abs (1 - b⁻¹ ^ m))| := by
  have hb0 : b ≠ 0 := by intro h; rw [h, abs_zero] at hb; linarith
  have hpow : ∀ m > 0, b ^ m - 1 ≠ 0 := by
    intro m hm h
    have h1 : |b| ^ m = 1 := by rw [← abs_pow, show b ^ m = 1 by linarith, abs_one]
    have : (1 : ℝ) < |b| ^ m := one_lt_pow₀ (by linarith) hm.ne'
    linarith
  have hne : ∀ d, 0 < d → (cyclotomic d ℝ).eval b ≠ 0 := by
    intro d hd h
    have := eval_cyc_prod b hd
    rw [prod_eq_zero (Nat.mem_divisors_self d hd.ne') h] at this
    exact hpow d hd this.symm
  set f : ℕ → ℝ := fun d ↦ log (abs ((cyclotomic d ℝ).eval b)) - d.totient * log (abs b)
  set g : ℕ → ℝ := fun m ↦ log |1 - b⁻¹ ^ m|
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    simp only [f, g]
    rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient, ← log_prod]
    · rw [← abs_prod, eval_cyc_prod b hm, ← log_pow, ← abs_pow,
        ← log_div (abs_ne_zero.2 (hpow m hm)) (by positivity), ← abs_div]
      congr 2
      rw [inv_pow]; field_simp
    · intro d hd
      exact abs_ne_zero.2 (hne d (Nat.pos_of_mem_divisors hd))
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 hfg) n hn
  change |f n| ≤ _
  rw [← hinv]
  calc |∑ y ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius y.1 • g y.2|
      ≤ ∑ y ∈ n.divisorsAntidiagonal, |g y.2| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        rw [zsmul_eq_mul, abs_mul]
        have : |((ArithmeticFunction.moebius y.1 : ℤ) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        nlinarith [abs_nonneg (g y.2)]
    _ = ∑ i ∈ n.divisors, |g i| := Nat.sum_divisorsAntidiagonal' (fun _ b ↦ |g b|)
    _ ≤ ∑' m : ℕ, |log (abs (1 - b⁻¹ ^ m))| :=
        (v243_summable hb).sum_le_tsum _ fun _ _ ↦ abs_nonneg _

end P328a2

/-- **v243 Lemma P328 (a2)** — for every integer `b` with `|b| ≥ 2` there is `C'_b > 0` with
`|log_{|b|} |Φ_d(b)| − φ(d)| ≤ C'_b` for every `d ≥ 1`.
[formalises: v243 Lemma P328 (a2)] -/
theorem lemmaP328a2 {b : ℤ} (hb : 2 ≤ |b|) : ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
    |logb (abs (b : ℝ)) (abs (((cyclotomic d ℤ).eval b : ℤ) : ℝ)) - d.totient| ≤ C := by
  have hbR : (2 : ℝ) ≤ |(b : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hb
  have hl : 0 < log (abs (b : ℝ)) := log_pos (by linarith)
  refine ⟨(∑' m : ℕ, |log (abs (1 - (b : ℝ)⁻¹ ^ m))|) / log (abs (b : ℝ)) + 1, ?_, fun d hd ↦ ?_⟩
  · have : 0 ≤ ∑' m : ℕ, |log (abs (1 - (b : ℝ)⁻¹ ^ m))| := tsum_nonneg fun _ ↦ abs_nonneg _
    positivity
  have hcast : (((cyclotomic d ℤ).eval b : ℤ) : ℝ) = (cyclotomic d ℝ).eval (b : ℝ) := by
    rw [← map_cyclotomic d (Int.castRingHom ℝ), eval_intCast_map]; rfl
  have h := v243_abs_log_cyc_sub_le hbR (n := d) hd
  rw [hcast, logb]
  set L := log (abs (b : ℝ))
  set F := log (abs ((cyclotomic d ℝ).eval (b : ℝ)))
  have e : F / L - d.totient = (F - d.totient * L) / L := by field_simp
  rw [e, abs_div, abs_of_pos hl]
  have : |F - d.totient * L| / L ≤ (∑' m : ℕ, |log (abs (1 - (b : ℝ)⁻¹ ^ m))|) / L := by
    gcongr
  linarith

end MockTheta.V239
