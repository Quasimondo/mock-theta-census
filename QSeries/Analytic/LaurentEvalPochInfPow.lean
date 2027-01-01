module

public import QSeries.Analytic.LaurentEvalPochPow
public import QSeries.Analytic.LaurentEvalPoch
import Mathlib.Tactic

/-!
# Evaluating `(c·x^a; x^d)_∞` and finite products

With `x = X` the variable of `𝕜⸨X⸩` (`HahnSeries.single 1 1`), `𝕜` a complete normed field,
`‖c‖ ≤ 1`, `‖Q‖ < 1`, `a, d ≥ 1`:

* `LEv.finset_prod`: `LEv` is closed under finite products;
* `LEv.qPochhammerInf_C_pow`: `(c·x^a; x^d)_∞` evaluates to `(c·Q^a; Q^d)_∞`, by Euler's
  expansion `(z; q)_∞ = Σ_k (−z)^k q^{k(k−1)/2}/(q; q)_k`, formally and analytically
  (the case `a = d = 1` is `LEv.qPochhammerInf_C`).
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Finite products of evaluations. -/
theorem LEv.finset_prod {ι : Type*} (s : Finset ι) {f : ι → 𝕜⸨X⸩} {Q : 𝕜} {v : ι → 𝕜}
    {B : ι → ℝ} (h : ∀ i ∈ s, LEv (f i) Q (v i) (B i)) :
    LEv (∏ i ∈ s, f i) Q (∏ i ∈ s, v i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using LEv.one Q
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- `(c·x^a; x^d)_∞` evaluated at `Q`, for `‖c‖ ≤ 1`, `‖Q‖ < 1`, `a, d ≥ 1`. -/
theorem LEv.qPochhammerInf_C_pow {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) : ∃ B,
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ a; HahnSeries.single 1 1 ^ d)_∞) Q
      (qPochhammerInf (c * Q ^ a) (Q ^ d)) B := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1
  have hvx : Valued.v x ≤ exp (-1) := v_single_one_le
  have hvxd : Valued.v (x ^ d) ≤ exp (-1) := by
    rw [map_pow]
    calc Valued.v x ^ d ≤ exp (-1) ^ d := pow_le_pow_left' hvx d
      _ = exp (d • (-1 : ℤ)) := (exp_nsmul _ _).symm
      _ ≤ exp (-1) := exp_le_exp.2 (by simp; omega)
  have hx : IsTopologicallyNilpotent (x ^ d) := isTopologicallyNilpotent_of_valuation_le hvxd
  have hf := hasSum_qPochhammerInf (HahnSeries.C c * x ^ a) hx
  have hne : ∀ n, (x ^ d; x ^ d)_n ≠ 0 := fun n h0 ↦ by
    have := valuation_qPochhammer (hvxd.trans_lt exp_neg_one_lt_one)
      (hvxd.trans exp_neg_one_lt_one.le) n
    rw [h0, map_zero] at this; exact zero_ne_one this
  have hX : ∀ k, (HahnSeries.C 1 * x ^ d; x ^ d)_k = (x ^ d; x ^ d)_k := fun k ↦ by
    rw [map_one, one_mul]
  have hf' : HasSum (fun k ↦ ((HahnSeries.C 1 * x ^ d; x ^ d)_k)⁻¹ *
      (HahnSeries.C ((-c) ^ k) * x ^ (a * k + d * k.choose 2)))
      (HahnSeries.C c * x ^ a; x ^ d)_∞ := by
    refine hf.congr_fun fun k ↦ ?_
    rw [qPochhammerInfInner, hX, (isUnit_iff_ne_zero.mpr (hne k)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val, map_pow, map_neg, pow_add, pow_mul]
    ring
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set P := qPochhammerInf ‖Q‖ ‖Q‖
  have hl : ∀ k, LEv (((HahnSeries.C 1 * x ^ d; x ^ d)_k)⁻¹ *
      (HahnSeries.C ((-c) ^ k) * x ^ (a * k + d * k.choose 2))) Q
      (((1 * Q ^ d; Q ^ d)_k)⁻¹ * ((-c) ^ k * Q ^ (a * k + d * k.choose 2)))
      (P⁻¹ * (‖(-c) ^ k‖ * r ^ (a * k + d * k.choose 2))) :=
    fun k ↦ (LEv.inv_qPochhammer_C_pow_le (by simp) hQ hd hd k).mul (lev_C_mul_X_pow _ Q _)
  have hP : 0 ≤ P⁻¹ := inv_nonneg.2 (qPochhammerInf_norm_pos hQ).le
  have hB : Summable fun k ↦ P⁻¹ * (‖(-c) ^ k‖ * r ^ (a * k + d * k.choose 2)) := by
    refine ((summable_geometric_of_lt_one hr0 hQ).mul_left P⁻¹).of_nonneg_of_le
      (fun k ↦ mul_nonneg hP (by positivity)) fun k ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ hP
    rw [norm_pow, norm_neg]
    calc ‖c‖ ^ k * r ^ (a * k + d * k.choose 2) ≤ 1 * r ^ k := by
          refine mul_le_mul (pow_le_one₀ (norm_nonneg _) hc) ?_ (by positivity) zero_le_one
          exact pow_le_pow_of_le_one hr0 hQ.le (by nlinarith)
      _ = r ^ k := one_mul _
  obtain ⟨h1, -, -⟩ := LEv.hasSum hf' hl hB
  have hQd : ‖Q ^ d‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hr0 hQ (by omega)
  have hval := hasSum_qPochhammerInf_euler' hQd (c * Q ^ a)
  have : ∑' k, ((1 * Q ^ d; Q ^ d)_k)⁻¹ * ((-c) ^ k * Q ^ (a * k + d * k.choose 2)) =
      qPochhammerInf (c * Q ^ a) (Q ^ d) := by
    rw [← hval.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [eulerCoeff, one_mul, neg_pow, mul_pow, pow_add, pow_mul, pow_mul, ← pow_mul Q a k,
      mul_comm a k, pow_mul]
    ring
  rw [this] at h1
  exact ⟨_, h1⟩

end QSeries.Analytic
