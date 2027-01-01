module

public import QSeries.Analytic.LaurentEvalPoch
import Mathlib.Tactic

/-!
# Evaluating `(c·x^a; x^d)_n` and `1/(c·x^a; x^d)_n` with a bound uniform in `n`

With `x = X` the variable of `𝕜⸨X⸩` (`HahnSeries.single 1 1`), `𝕜` a complete normed field,
`‖c‖ ≤ 1`, `‖Q‖ < 1` and exponents `a, d ≥ 1`:

* `LEv.qPochhammer_C_pow`, `LEv.inv_qPochhammer_C_pow`: `(c·x^a; x^d)_n` and its inverse evaluate
  at `Q` to `(c·Q^a; Q^d)_n` and its inverse, with the exact norm sums
  `Π_{i<n}(1 + ‖c‖‖Q‖^{a+di})` and `Π_{i<n}(1 − ‖Q‖^{a+di})⁻¹`;
* `LEv.qPochhammer_C_pow_le`, `LEv.inv_qPochhammer_C_pow_le`: both with the uniform norm sum
  `1/(‖Q‖; ‖Q‖)_∞` (`prod_inv_one_sub_pow_le`), which makes sums `Σ_n σ_n x^{e_n}·(…)_n` with
  `e_n ≥ n` evaluate termwise (`LEv.hasSum`).
-/

@[expose] public section

open Finset Filter Topology
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- `Π_{i<n}(1 − s^{i+1})⁻¹ ≤ 1/(s; s)_∞` for `0 ≤ s < 1`. -/
lemma prod_inv_one_sub_pow_succ_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (n : ℕ) :
    ∏ i ∈ range n, (1 - s ^ (i + 1))⁻¹ ≤ (qPochhammerInf s s)⁻¹ := by
  have hsn : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
  have hP := qPochhammerInf_norm_pos hsn
  have h := qPochhammerInf_norm_le_norm_qPochhammer hsn n
  rw [Real.norm_of_nonneg hs0] at hP h
  rw [prod_inv_distrib]
  refine inv_anti₀ hP (h.trans (le_of_eq ?_))
  have hf : ∀ i ∈ range n, 0 ≤ 1 - s * s ^ i := fun i _ ↦ by
    rw [← pow_succ']; linarith [pow_le_one₀ (n := i + 1) hs0 hs.le]
  rw [qPochhammer, Real.norm_of_nonneg (prod_nonneg hf)]
  exact prod_congr rfl fun i _ ↦ by rw [pow_succ']

/-- `Π_{i<n}(1 − s^{a+di})⁻¹ ≤ 1/(s; s)_∞` for `0 ≤ s < 1`, `a, d ≥ 1`. -/
lemma prod_inv_one_sub_pow_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {a d : ℕ} (ha : 1 ≤ a)
    (hd : 1 ≤ d) (n : ℕ) :
    ∏ i ∈ range n, (1 - s ^ (a + d * i))⁻¹ ≤ (qPochhammerInf s s)⁻¹ := by
  refine le_trans (prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_)
    (prod_inv_one_sub_pow_succ_le hs0 hs n)
  · have : s ^ (a + d * i) < 1 := pow_lt_one₀ hs0 hs (by omega)
    exact inv_nonneg.2 (by linarith)
  · have h1 : s ^ (a + d * i) ≤ s ^ (i + 1) :=
      pow_le_pow_of_le_one hs0 hs.le (by nlinarith)
    have h2 : s ^ (i + 1) < 1 := pow_lt_one₀ hs0 hs (by omega)
    exact inv_anti₀ (by linarith) (by linarith)

/-- `Π_{i<n}(1 + b·s^{a+di}) ≤ 1/(s; s)_∞` for `0 ≤ b ≤ 1`, `0 ≤ s < 1`, `a, d ≥ 1`. -/
lemma prod_one_add_mul_pow_le {s b : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) (hb0 : 0 ≤ b) (hb : b ≤ 1)
    {a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (n : ℕ) :
    ∏ i ∈ range n, (1 + b * s ^ (a + d * i)) ≤ (qPochhammerInf s s)⁻¹ := by
  refine le_trans (prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_)
    (prod_inv_one_sub_pow_le hs0 hs ha hd n)
  set y := s ^ (a + d * i)
  have hy0 : 0 ≤ y := by positivity
  have hy : y < 1 := pow_lt_one₀ hs0 hs (by omega)
  rw [le_inv_comm₀ (by positivity) (by linarith), ← one_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_of_le_one_left hy0 hb]

omit [CompleteSpace 𝕜] in
lemma C_mul_X_pow_mul_pow (c : 𝕜) (a d n : ℕ) :
    HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a * (HahnSeries.single 1 1 ^ d) ^ n =
      HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (a + d * n) := by
  rw [pow_add, pow_mul]; ring

/-- `(c·x^a; x^d)_n` evaluated at `Q`. -/
theorem LEv.qPochhammer_C_pow (c Q : 𝕜) (a d n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a; HahnSeries.single 1 1 ^ d)_n) Q
      ((c * Q ^ a; Q ^ d)_n) (∏ i ∈ range n, (1 + ‖c‖ * ‖Q‖ ^ (a + d * i))) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', prod_range_succ, C_mul_X_pow_mul_pow,
      show c * Q ^ a * (Q ^ d) ^ n = c * Q ^ (a + d * n) by rw [pow_add, pow_mul]; ring]
    exact ih.mul ((LEv.one Q).sub (lev_C_mul_X_pow c Q (a + d * n)))

/-- `1/(c·x^a; x^d)_n` evaluated at `Q`, for `‖c‖ ≤ 1`, `‖Q‖ < 1`, `a ≥ 1`. -/
theorem LEv.inv_qPochhammer_C_pow {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) {a : ℕ} (ha : 1 ≤ a)
    (d n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a; HahnSeries.single 1 1 ^ d)_n)⁻¹
      Q ((c * Q ^ a; Q ^ d)_n)⁻¹ (∏ i ∈ range n, (1 - ‖Q‖ ^ (a + d * i))⁻¹) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', mul_inv, mul_inv, prod_range_succ,
      C_mul_X_pow_mul_pow,
      show c * Q ^ a * (Q ^ d) ^ n = c * Q ^ (a + d * n) by rw [pow_add, pow_mul]; ring]
    have hr : ‖Q‖ ^ (a + d * n) < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    have hcr : ‖c‖ * ‖Q‖ ^ (a + d * n) ≤ ‖Q‖ ^ (a + d * n) :=
      mul_le_of_le_one_left (by positivity) hc
    refine ih.mul ((LEv.inv_one_sub (lev_C_mul_X_pow c Q (a + d * n)) ?_
      (hcr.trans_lt hr)).mono ?_)
    · rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne (by norm_cast; omega), smul_zero]
    · exact inv_anti₀ (by linarith) (by linarith)

/-- `(c·x^a; x^d)_n` evaluated at `Q`, with the uniform norm sum `1/(‖Q‖; ‖Q‖)_∞`. -/
theorem LEv.qPochhammer_C_pow_le {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a; HahnSeries.single 1 1 ^ d)_n) Q
      ((c * Q ^ a; Q ^ d)_n) (qPochhammerInf ‖Q‖ ‖Q‖)⁻¹ :=
  (LEv.qPochhammer_C_pow c Q a d n).mono
    (prod_one_add_mul_pow_le (norm_nonneg _) hQ (norm_nonneg _) hc ha hd n)

/-- `1/(c·x^a; x^d)_n` evaluated at `Q`, with the uniform norm sum `1/(‖Q‖; ‖Q‖)_∞`. -/
theorem LEv.inv_qPochhammer_C_pow_le {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a; HahnSeries.single 1 1 ^ d)_n)⁻¹
      Q ((c * Q ^ a; Q ^ d)_n)⁻¹ (qPochhammerInf ‖Q‖ ‖Q‖)⁻¹ :=
  (LEv.inv_qPochhammer_C_pow hc hQ ha d n).mono
    (prod_inv_one_sub_pow_le (norm_nonneg _) hQ ha hd n)

end QSeries.Analytic
