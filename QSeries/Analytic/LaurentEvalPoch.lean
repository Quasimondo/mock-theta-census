module

public import QSeries.Analytic.LaurentEvalInv
import Mathlib.Tactic

/-!
# Evaluating `(cx; x)_n`, `1/(cx; x)_n` and `(cx; x)_∞`

With `x = X` the variable of `𝕜⸨X⸩` (`HahnSeries.single 1 1`), `𝕜` a complete normed field,
`c ∈ 𝕜` with `‖c‖ ≤ 1` and `‖Q‖ < 1`:

* `LEv.qPochhammer_C`: `(cx; x)_n` evaluates to `(cQ; Q)_n` (any `c`, any `Q`);
* `LEv.inv_qPochhammer_C`: `1/(cx; x)_n` evaluates to `1/(cQ; Q)_n`, with the norm sum bounded
  by `Π_{i<n}(1 − ‖Q‖^{i+1})⁻¹` (as for `c = 1`, `LEv.inv_qPochhammer`);
* `LEv.qPochhammerInf_C`: `(cx; x)_∞` evaluates to `(cQ; Q)_∞`, by Euler's expansion
  `(a; q)_∞ = Σ_k (−a)^k q^{k(k−1)/2}/(q; q)_k`, formally and analytically.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

lemma lev_C_mul_X_pow (c Q : 𝕜) (n : ℕ) :
    LEv (HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ n) Q (c * Q ^ n) (‖c‖ * ‖Q‖ ^ n) :=
  (LEv.C c Q).mul (LEv.X_pow Q n)

omit [CompleteSpace 𝕜] in
lemma C_mul_single_mul_pow (c : 𝕜) (n : ℕ) :
    HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) * HahnSeries.single 1 1 ^ n =
      HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ (n + 1) := by
  rw [pow_succ']; ring

/-- `(cx; x)_n` evaluated at `Q`. -/
theorem LEv.qPochhammer_C (c Q : 𝕜) (n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_n) Q
      ((c * Q; Q)_n) (∏ i ∈ range n, (1 + ‖c‖ * ‖Q‖ ^ (i + 1))) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', prod_range_succ, C_mul_single_mul_pow,
      show c * Q * Q ^ n = c * Q ^ (n + 1) by ring]
    exact ih.mul ((LEv.one Q).sub (lev_C_mul_X_pow c Q (n + 1)))

/-- `1/(cx; x)_n` evaluated at `Q`, for `‖c‖ ≤ 1`, `‖Q‖ < 1`. -/
theorem LEv.inv_qPochhammer_C {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_n)⁻¹ Q
      ((c * Q; Q)_n)⁻¹ (∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', mul_inv, mul_inv, prod_range_succ,
      C_mul_single_mul_pow, show c * Q * Q ^ n = c * Q ^ (n + 1) by ring]
    have hr : ‖Q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hQ (by omega)
    have hcr : ‖c‖ * ‖Q‖ ^ (n + 1) ≤ ‖Q‖ ^ (n + 1) :=
      mul_le_of_le_one_left (by positivity) hc
    refine ih.mul ((LEv.inv_one_sub (lev_C_mul_X_pow c Q (n + 1)) ?_ (hcr.trans_lt hr)).mono ?_)
    · rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne (by push_cast; omega), smul_zero]
    · exact inv_anti₀ (by linarith) (by linarith)

omit [CompleteSpace 𝕜] in
lemma v_C_mul_single_le (c : 𝕜) :
    Valued.v (HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩)) ≤ exp (-1) := by
  rw [show (-1 : ℤ) = -((1 : ℤ)) by rfl, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_single_of_ne (by omega),
    smul_zero]

/-- `(cx; x)_∞` evaluated at `Q`, for `‖c‖ ≤ 1`, `‖Q‖ < 1`. -/
theorem LEv.qPochhammerInf_C {c Q : 𝕜} (hc : ‖c‖ ≤ 1) (hQ : ‖Q‖ < 1) : ∃ B,
    LEv ((HahnSeries.C c * (HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_∞) Q
      (qPochhammerInf (c * Q) Q) B := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1
  have hvx : Valued.v x ≤ exp (-1) := v_single_one_le
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le hvx
  have hf := hasSum_qPochhammerInf (HahnSeries.C c * x) hx
  have hne : ∀ n, (x; x)_n ≠ 0 := fun n h0 ↦ by
    have := valuation_qPochhammer (hvx.trans_lt exp_neg_one_lt_one)
      (hvx.trans exp_neg_one_lt_one.le) n
    rw [h0, map_zero] at this; exact zero_ne_one this
  have hf' : HasSum (fun k ↦ ((x; x)_k)⁻¹ *
      (HahnSeries.C ((-c) ^ k) * x ^ k * x ^ k.choose 2)) (HahnSeries.C c * x; x)_∞ := by
    refine hf.congr_fun fun k ↦ ?_
    rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr (hne k)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val, map_pow, map_neg]
    ring
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  set ρ := max r (1 / 2)
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := max_lt hQ (by norm_num)
  have hl : ∀ k, LEv (((x; x)_k)⁻¹ * (HahnSeries.C ((-c) ^ k) * x ^ k * x ^ k.choose 2)) Q
      (((Q; Q)_k)⁻¹ * ((-c) ^ k * Q ^ k * Q ^ k.choose 2))
      ((∏ i ∈ range k, (1 - r ^ (i + 1))⁻¹) * (‖(-c) ^ k‖ * r ^ k * r ^ k.choose 2)) :=
    fun k ↦ (LEv.inv_qPochhammer hQ k).mul
      (((LEv.C _ Q).mul (LEv.X_pow Q k)).mul (LEv.X_pow Q _))
  have hρn : ‖(ρ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg hρ0.le]
  have hP := qPochhammerInf_norm_pos hρn
  have hB : Summable fun k ↦
      (∏ i ∈ range k, (1 - r ^ (i + 1))⁻¹) * (‖(-c) ^ k‖ * r ^ k * r ^ k.choose 2) := by
    refine ((summable_pow_choose_two_mul_pow hρ0 hρ1 1).div_const
      (qPochhammerInf ‖ρ‖ ‖ρ‖)).of_nonneg_of_le (fun k ↦ mul_nonneg (prod_nonneg fun i _ ↦
        inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ hr0 hQ.le))) (by positivity)) fun k ↦ ?_
    have hprod : (∏ i ∈ range k, (1 - r ^ (i + 1))⁻¹) ≤ (qPochhammerInf ‖ρ‖ ‖ρ‖)⁻¹ := by
      rw [prod_inv_distrib]
      refine inv_anti₀ hP ((qPochhammerInf_norm_le_norm_qPochhammer hρn k).trans ?_)
      rw [qPochhammer, Real.norm_of_nonneg (prod_nonneg fun i _ ↦ by
        have : ρ * ρ ^ i ≤ 1 := mul_pow_le_one' hρ1.le hρ0.le hρ1.le i
        linarith)]
      refine prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
      · have : ρ * ρ ^ i ≤ 1 := mul_pow_le_one' hρ1.le hρ0.le hρ1.le i
        linarith
      · rw [← pow_succ']
        have : r ^ (i + 1) ≤ ρ ^ (i + 1) := pow_le_pow_left₀ hr0 (le_max_left _ _) _
        linarith
    have h1 : ‖(-c) ^ k‖ * r ^ k ≤ 1 := by
      rw [norm_pow, norm_neg, ← mul_pow]
      exact pow_le_one₀ (by positivity) (by nlinarith [norm_nonneg c])
    have h2 : r ^ k.choose 2 ≤ ρ ^ k.choose 2 := pow_le_pow_left₀ hr0 (le_max_left _ _) _
    rw [one_pow, mul_one, div_eq_mul_inv, mul_comm (ρ ^ _)]
    exact mul_le_mul hprod (by nlinarith [pow_nonneg hr0 (k.choose 2)]) (by positivity)
      (inv_nonneg.2 hP.le)
  obtain ⟨h1, -, -⟩ := LEv.hasSum hf' hl hB
  have hval := hasSum_qPochhammerInf_euler' hQ (c * Q)
  have : ∑' k, ((Q; Q)_k)⁻¹ * ((-c) ^ k * Q ^ k * Q ^ k.choose 2) =
      qPochhammerInf (c * Q) Q := by
    rw [← hval.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [eulerCoeff, neg_pow, mul_pow]
    ring
  rw [this] at h1
  exact ⟨_, h1⟩

end QSeries.Analytic
