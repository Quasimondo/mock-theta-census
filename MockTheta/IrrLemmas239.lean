module

public import MockTheta.IrrMaass
public import MockTheta.IrrCyclo
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# v239, Lemma P320 (a) and Lemma P321 (b)

* Lemma P320 (a): the first-order `q`-difference equation of
  `G_a(z; Q) = Σ_{n ≥ 0} (Q; Q)_n/(a; Q)_n zⁿ`, as an identity of formal power series over a
  field (where every `(a; Q)_n` is nonzero and `Q ≠ 0`).
* Lemma P321 (b): `|log_b |g(b)| − deg g| ≤ C_b Σ n_d` for `g = ∏ Φ_d^{n_d}` and every integer
  `b ≥ 2`, with `C_b = Σ_{m ≥ 1} |log_b (1 − b^{−m})|`.
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction.Moebius

namespace MockTheta.V239

/-! ### Lemma P320 (a) -/

section P320a

variable {K : Type*} [Field K]

/-- `G_a(z; Q) = Σ_{n ≥ 0} (Q; Q)_n/(a; Q)_n zⁿ` as a formal power series. -/
noncomputable def Gser (a Q : K) : PowerSeries K :=
  PowerSeries.mk fun n ↦ qc Q n / apoch a Q 0 n

/-- **Lemma P320 (a)** of v239: `(1 − z) G_a(z; Q) = (1 − a/Q) + (a/Q − Qz) G_a(Qz; Q)`.

[formalises: v239 Lemma P320 (a)]

Over any field `K`, as formal power series in `z`, for `Q ≠ 0` and `1 − aQ^i ≠ 0` for all `i`
(the paper's setting `ℚ(a, Q)` is the generic case). `G_a(Qz; Q)` is `rescale Q G_a`. -/
theorem Gser_func {a Q : K} (hQ : Q ≠ 0) (ha : ∀ i : ℕ, 1 - a * Q ^ i ≠ 0) :
    (1 - PowerSeries.X) * Gser a Q =
      PowerSeries.C (1 - a / Q) +
        (PowerSeries.C (a / Q) - PowerSeries.C Q * PowerSeries.X) *
          PowerSeries.rescale Q (Gser a Q) := by
  have hA : ∀ n, apoch a Q 0 n ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp [apoch_zero]
    | succ n ih => rw [apoch_succ]; exact mul_ne_zero ih (by simpa using ha n)
  ext n
  simp only [sub_mul, one_mul, map_sub, map_add, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C, PowerSeries.coeff_rescale, Gser, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [PowerSeries.coeff_zero_X_mul, ↓reduceIte, pow_zero,
      qc, poch, range_zero, prod_empty, apoch_zero]
    field_simp; ring
  | succ n =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
      add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
    rw [qc_succ, apoch_succ, zero_add]
    have h1 := hA n
    have h2 := ha n
    field_simp
    ring

end P320a

/-! ### Lemma P321 (b) -/

/-- `C_b = Σ_{m ≥ 1} |log_b (1 − b^{−m})|` (the `m = 0` term is `log_b 0 = 0`). -/
noncomputable def Cb (b : ℝ) : ℝ := ∑' m : ℕ, |logb b (1 - b⁻¹ ^ m)|

section P321b

variable {b : ℝ} (hb : 2 ≤ b)
include hb

lemma abs_log_one_sub_inv_pow_le (m : ℕ) : |log (1 - b⁻¹ ^ m)| ≤ 2 * b⁻¹ ^ m := by
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 (by linarith)
  have hb1 : b⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hb
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · exact abs_log_one_sub_le (pow_nonneg hb0 m)
      ((pow_le_of_le_one hb0 (by linarith) hm.ne').trans hb1)

lemma summable_log_one_sub : Summable fun m : ℕ ↦ |log (1 - b⁻¹ ^ m)| := by
  have hb0 : 0 ≤ b⁻¹ := inv_nonneg.2 (by linarith)
  have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_log_one_sub_inv_pow_le hb)
    ((summable_geometric_of_lt_one hb0 hb1).mul_left 2)

lemma Cb_eq : Cb b = (∑' m : ℕ, |log (1 - b⁻¹ ^ m)|) / log b := by
  have hl : 0 < log b := log_pos (by linarith)
  rw [Cb, ← tsum_div_const]
  congr 1; ext m
  rw [logb, abs_div, abs_of_pos hl]

/-- `|log Φ_n(b) − φ(n) log b| ≤ Σ_{m ≥ 1} |log (1 − b^{−m})|`. -/
lemma abs_log_cyc_sub_le (n : ℕ) :
    |log |(Polynomial.cyclotomic n ℝ).eval b| - n.totient * log b| ≤
      ∑' m : ℕ, |log (1 - b⁻¹ ^ m)| := by
  have hb1 : 1 < b := by linarith
  have hbpos : 0 < b := by linarith
  have hlb : log b ≠ 0 := (log_pos hb1).ne'
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [Polynomial.cyclotomic_zero, Polynomial.eval_one, abs_one, log_one,
      Nat.totient_zero, CharP.cast_eq_zero, zero_mul, sub_zero, abs_zero]
    exact tsum_nonneg fun _ ↦ abs_nonneg _
  set f : ℕ → ℝ := fun d ↦ log |(Polynomial.cyclotomic d ℝ).eval b| - d.totient * log b
  set g : ℕ → ℝ := fun m ↦ log (1 - b⁻¹ ^ m)
  have hfg : ∀ m > 0, ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    simp only [f, g]
    rw [sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, Nat.sum_totient, ← log_prod]
    · rw [← abs_prod, eval_cyc_prod b hm]
      have hbm : 1 < b ^ m := one_lt_pow₀ hb1 hm.ne'
      rw [abs_of_pos (by linarith), ← log_pow, ← log_div (by linarith) (by positivity)]
      congr 1
      rw [inv_pow]; field_simp
    · intro d _
      exact abs_ne_zero.2 (Polynomial.cyclotomic_pos' d hb1).ne'
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.1 hfg) n hn
  change |f n| ≤ _
  rw [← hinv]
  calc |∑ y ∈ n.divisorsAntidiagonal, μ y.1 • g y.2|
      ≤ ∑ y ∈ n.divisorsAntidiagonal, |g y.2| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
        rw [zsmul_eq_mul, abs_mul]
        have : |((μ y.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        nlinarith [abs_nonneg (g y.2)]
    _ = ∑ i ∈ n.divisors, |g i| := Nat.sum_divisorsAntidiagonal' (fun _ b ↦ |g b|)
    _ ≤ ∑' m : ℕ, |log (1 - b⁻¹ ^ m)| :=
        (summable_log_one_sub hb).sum_le_tsum _ fun _ _ ↦ abs_nonneg _

end P321b

/-- **Lemma P321 (b)** of v239: for every integer `b ≥ 2` and every `g = ∏_{d ∈ S} Φ_d^{n_d}`,
`|log_b |g(b)| − deg g| ≤ C_b Σ_{d ∈ S} n_d`, `C_b = Σ_{m ≥ 1} |log_b (1 − b^{−m})| < ∞`.

[formalises: v239 Lemma P321 (b)]

`C_b < ∞` is `summable_log_one_sub`. The proofs of Theorems 252–254 use the reversed form at
`x = 1/b`, `abs_log_cyc_le` (`IrrCyclo.lean`). -/
theorem abs_logb_cyc_prod_le {b : ℕ} (hb : 2 ≤ b) (S : Finset ℕ) (n : ℕ → ℕ) :
    |logb b |(((∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ n d).eval (b : ℤ) : ℤ) : ℝ)| -
        (∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ n d).natDegree| ≤
      Cb b * ∑ d ∈ S, (n d : ℝ) := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hl : 0 < log b := log_pos (by linarith)
  have hcast : ∀ d, (((Polynomial.cyclotomic d ℤ).eval (b : ℤ) : ℤ) : ℝ) =
      (Polynomial.cyclotomic d ℝ).eval (b : ℝ) := fun d ↦ by
    rw [← Polynomial.map_cyclotomic d (Int.castRingHom ℝ),
      show ((b : ℕ) : ℝ) = ((b : ℤ) : ℝ) by norm_cast, Polynomial.eval_intCast_map]
    rfl
  have hpos : ∀ d, 0 < (Polynomial.cyclotomic d ℝ).eval (b : ℝ) :=
    fun d ↦ Polynomial.cyclotomic_pos' d (by linarith)
  rw [Polynomial.natDegree_prod_of_monic _ _ fun d _ ↦ (Polynomial.cyclotomic.monic d ℤ).pow _,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_pow, Polynomial.natDegree_pow, Polynomial.natDegree_cyclotomic]
  push_cast
  simp only [hcast]
  rw [abs_prod, logb, log_prod (fun d _ ↦ abs_ne_zero.2 (pow_ne_zero _ (hpos d).ne')),
    sum_div, ← sum_sub_distrib, Cb_eq hbR, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [abs_pow, log_pow]
  have h := abs_log_cyc_sub_le hbR d
  have hn : (0 : ℝ) ≤ n d := Nat.cast_nonneg _
  rw [show (n d : ℝ) * log |(Polynomial.cyclotomic d ℝ).eval (b : ℝ)| / log b -
      n d * d.totient = n d * (log |(Polynomial.cyclotomic d ℝ).eval (b : ℝ)| -
        d.totient * log b) / log b by field_simp,
    abs_div, abs_mul, abs_of_nonneg hn, abs_of_pos hl, div_mul_eq_mul_div, mul_comm _ (n d : ℝ)]
  gcongr

end MockTheta.V239
