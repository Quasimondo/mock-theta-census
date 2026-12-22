module

public import MockTheta.V113P94
import Mathlib.Tactic

/-!
# v90 Lemma P64: `R_μ` as a bilateral series

Formal setting: `Q = X` (`pp`) in `K⸨X⸩`, X-adic sums.
`j(t) = j(t; Q) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n−1)/2}tⁿ`,
`θ₁(x) = j(−x)`, `(μ; Q)_m = (μ; Q)∞/(μQ^m; Q)∞` for `m ∈ ℤ`,
`Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m Q^{m(m+1)/2} w^m`, and `R_μ(z)` in the form of v89 §1 Remark 1,
`R_μ(z) = −z⁻¹Σ_{n∈ℤ} 1/((μQ^{−n−1}; Q)∞·θ₁(μQ^{−n}z))`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V90

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-- `n(n−1)/2`. -/
def ve_e (n : ℤ) : ℤ := n * (n - 1) / 2

/-- `n(n+1)/2`. -/
def ve_f (n : ℤ) : ℤ := n * (n + 1) / 2

lemma ve_e_two (n : ℤ) : ve_e n * 2 = n * (n - 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

lemma ve_f_two (n : ℤ) : ve_f n * 2 = n * (n + 1) :=
  Int.ediv_mul_cancel (even_iff_two_dvd.mp (Int.even_mul_succ_self n))

lemma ve_f_neg (n : ℤ) : ve_f (-n - 1) = ve_f n := by
  have h1 := ve_f_two (-n - 1); have h2 := ve_f_two n
  have : ve_f (-n - 1) * 2 = ve_f n * 2 := by rw [h1, h2]; ring
  omega

lemma ve_e_shift (k n : ℤ) : ve_e (k + n) + -n * (k + n) = ve_e k + -ve_f n := by
  have h1 := ve_e_two (k + n); have h2 := ve_e_two k; have h3 := ve_f_two n
  have : (ve_e (k + n) + -n * (k + n)) * 2 = (ve_e k + -ve_f n) * 2 := by
    linear_combination h1 - h2 + h3
  omega

/-- `j(t; Q) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n−1)/2}tⁿ`. -/
noncomputable def ve_j (t : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ ve_e n * t ^ n

/-- `θ₁(x) = j(−x)`. -/
noncomputable def ve_θ (x : K⸨X⸩) : K⸨X⸩ := ve_j (-x)

lemma ve_θ_eq (x : K⸨X⸩) : ve_θ x = ∑' n : ℤ, (pp : K⸨X⸩) ^ ve_e n * x ^ n := by
  refine tsum_congr fun n ↦ ?_
  have h1 : ((-1 : K⸨X⸩) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [neg_eq_neg_one_mul x, mul_zpow]
  linear_combination ((pp : K⸨X⸩) ^ ve_e n * x ^ n) * h1

/-- Quasi-periodicity: `θ₁(xQ^{−n}) = xⁿQ^{−n(n+1)/2}θ₁(x)` for `n ∈ ℤ`. -/
lemma ve_θ_shift {x : K⸨X⸩} (hx : x ≠ 0) (n : ℤ) :
    ve_θ (x * pp ^ (-n)) = x ^ n * (pp : K⸨X⸩) ^ (-ve_f n) * ve_θ x := by
  have hp := pp_ne_zero (K := K)
  rw [ve_θ_eq, ve_θ_eq, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [mul_zpow, ← zpow_mul, zpow_add₀ hx]
  calc _ = x ^ k * x ^ n * ((pp : K⸨X⸩) ^ ve_e (k + n) * pp ^ (-n * (k + n))) := by ring
    _ = _ := by rw [← zpow_add₀ hp, ve_e_shift, zpow_add₀ hp]; ring

lemma ve_e_nat (k : ℕ) : ve_e k = (k.choose 2 : ℕ) := by
  have h1 := ve_e_two k
  have h2 : ((2 * k.choose 2 + k : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by rw [V115.ve_two_choose_add]
  push_cast at h2
  have : ve_e k * 2 = ((k.choose 2 : ℕ) : ℤ) * 2 := by linear_combination h1 - h2
  omega

lemma ve_e_neg_nat (k : ℕ) : ve_e (-k) = k + (k.choose 2 : ℕ) := by
  have h1 := ve_e_two (-k)
  have h2 : ((2 * k.choose 2 + k : ℕ) : ℤ) = ((k ^ 2 : ℕ) : ℤ) := by rw [V115.ve_two_choose_add]
  push_cast at h2
  have : ve_e (-k) * 2 = (k + ((k.choose 2 : ℕ) : ℤ)) * 2 := by linear_combination h1 - h2
  omega

/-- The Jacobi triple product: `j(t) = (Q; Q)∞(t; Q)∞(Q/t; Q)∞` for `t ≠ 0`. -/
lemma ve_hasSum_j {t : K⸨X⸩} (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * (pp : K⸨X⸩) ^ ve_e n * t ^ n)
      (((pp : K⸨X⸩); pp)_∞ * (t; (pp : K⸨X⸩))_∞ * ((pp : K⸨X⸩) / t; pp)_∞) := by
  have hp := pp_ne_zero (K := K)
  have h := jacobi_triple_product_hasSum' V115.ve_tn1 (show t * ((pp : K⸨X⸩) / t) = pp by
    field_simp)
  convert h using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simp only [abPow_nat, Int.natAbs_natCast, zpow_natCast, ve_e_nat]
    rw [neg_pow t]; ring
  · simp only [abPow_neg_nat, Int.natAbs_neg, Int.natAbs_natCast, ve_e_neg_nat, zpow_neg,
      zpow_natCast]
    have h1 : ((-1 : K⸨X⸩) ^ k)⁻¹ = (-1) ^ k := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [neg_pow ((pp : K⸨X⸩) / t), div_pow, h1, zpow_add₀ hp, zpow_natCast, zpow_natCast]
    field_simp

lemma ve_v_C_le (a : K) : Valued.v (HahnSeries.C a : K⸨X⸩) ≤ 1 := by
  rw [LaurentSeries.val_le_one_iff_eq_coe]
  exact ⟨PowerSeries.C a, by simp⟩

lemma ve_C_ne {a : K} (ha : a ≠ 0) : (HahnSeries.C a : K⸨X⸩) ≠ 0 := by
  simpa using ha

/-- `θ₁(a) ≠ 0` for a constant `a ≠ 0, −1`. -/
lemma ve_θ_ne {a : K} (ha : a ≠ 0) (ha1 : a ≠ -1) : ve_θ (HahnSeries.C a : K⸨X⸩) ≠ 0 := by
  set x : K⸨X⸩ := HahnSeries.C a with hxd
  have hx : x ≠ 0 := ve_C_ne ha
  have hp := pp_ne_zero (K := K)
  have hxv := ve_v_C_le a
  have hxi : Valued.v x⁻¹ ≤ 1 := by
    rw [hxd, ← map_inv₀ HahnSeries.C]; exact ve_v_C_le _
  rw [ve_θ, ve_j, (ve_hasSum_j (neg_ne_zero.mpr hx)).tsum_eq,
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 V115.ve_tn1 (a := -x)]
  have u1 := isUnit_qPochhammerInf (a := (pp : K⸨X⸩)) V115.ve_tn1 V115.ve_tn1
  have u2 := isUnit_qPochhammerInf (a := -x * (pp : K⸨X⸩) ^ 1)
    (isTopologicallyNilpotent_of_valuation_le (by
      rw [map_mul, Valuation.map_neg, pow_one, v_pp]; exact mul_le_of_le_one_left' hxv))
    V115.ve_tn1
  have u3 := isUnit_qPochhammerInf (a := (pp : K⸨X⸩) / -x)
    (isTopologicallyNilpotent_of_valuation_le (by
      rw [div_eq_mul_inv, map_mul, map_inv₀, Valuation.map_neg, v_pp, ← map_inv₀]
      exact mul_le_of_le_one_right' hxi)) V115.ve_tn1
  have h1 : (1 : K⸨X⸩) + x ≠ 0 := by
    rw [hxd, ← map_one HahnSeries.C, ← map_add]
    exact ve_C_ne (fun h ↦ ha1 (by linear_combination h))
  rw [qPochhammer_one, sub_neg_eq_add]
  exact mul_ne_zero (mul_ne_zero u1.ne_zero (mul_ne_zero h1 u2.ne_zero)) u3.ne_zero

/-- `(μ; Q)_m = (μ; Q)∞/(μQ^m; Q)∞`, `m ∈ ℤ`. -/
noncomputable def ve_pb (μ : K⸨X⸩) (m : ℤ) : K⸨X⸩ :=
  (μ; (pp : K⸨X⸩))_∞ / (μ * (pp : K⸨X⸩) ^ m; (pp : K⸨X⸩))_∞

/-- `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m Q^{m(m+1)/2} w^m`. -/
noncomputable def ve_Ψ (μ w : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℤ, ve_pb μ m * (pp : K⸨X⸩) ^ ve_f m * w ^ m

/-- `R_μ(z) = −z⁻¹Σ_{n∈ℤ} 1/((μQ^{−n−1}; Q)∞·θ₁(μQ^{−n}z))` (v89 §1 Remark 1). -/
noncomputable def ve_R (μ z : K⸨X⸩) : K⸨X⸩ :=
  -z⁻¹ * ∑' n : ℤ, 1 / ((μ * (pp : K⸨X⸩) ^ (-n - 1); (pp : K⸨X⸩))_∞ *
    ve_θ (μ * pp ^ (-n) * z))

/-- The reflection `n ↦ −n − 1` of `ℤ`. -/
def ve_refl : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by ring
  right_inv n := by ring

/-- Lemma P64: `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)`.

Scope: `Q = X` formal (X-adic sums in `K⸨X⸩`); `μ`, `z` constants in `K` with `μ ≠ 0, 1`,
`z ≠ 0` and `μz ≠ −1`, so that `(μ; Q)∞ ≠ 0` and `θ₁(μz) ≠ 0`; `R_μ` in the form of v89 §1
Remark 1. [formalises: v90 Lemma P64 (R_μ in the form of v89 Remark 1)] -/
theorem lemmaP64 {m c : K} (hm : m ≠ 0) (hm1 : m ≠ 1) (hc : c ≠ 0) (hmc : m * c ≠ -1) :
    ve_R (HahnSeries.C m) (HahnSeries.C c) = -(HahnSeries.C m) *
      ve_Ψ (HahnSeries.C m) (HahnSeries.C m * HahnSeries.C c) /
        (ve_θ (HahnSeries.C m * HahnSeries.C c) * (HahnSeries.C m; (pp : K⸨X⸩))_∞) := by
  set μ : K⸨X⸩ := HahnSeries.C m with hμd
  set z : K⸨X⸩ := HahnSeries.C c with hzd
  have hp := pp_ne_zero (K := K)
  have hμ : μ ≠ 0 := ve_C_ne hm
  have hz : z ≠ 0 := ve_C_ne hc
  have hμz : μ * z ≠ 0 := mul_ne_zero hμ hz
  have hθ : ve_θ (μ * z) ≠ 0 := by
    rw [hμd, hzd, ← map_mul]; exact ve_θ_ne (mul_ne_zero hm hc) hmc
  have hA : (μ; (pp : K⸨X⸩))_∞ ≠ 0 := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 V115.ve_tn1 (a := μ), qPochhammer_one]
    refine mul_ne_zero ?_ (isUnit_qPochhammerInf (isTopologicallyNilpotent_of_valuation_le
      (by rw [map_mul, pow_one, v_pp]; exact mul_le_of_le_one_left' (ve_v_C_le m)))
      V115.ve_tn1).ne_zero
    rw [hμd, ← map_one HahnSeries.C, ← map_sub]
    exact ve_C_ne (sub_ne_zero.mpr (Ne.symm hm1))
  have hsum : ∑' n : ℤ, 1 / ((μ * (pp : K⸨X⸩) ^ (-n - 1); (pp : K⸨X⸩))_∞ *
      ve_θ (μ * pp ^ (-n) * z)) = μ * z / (ve_θ (μ * z) * (μ; (pp : K⸨X⸩))_∞) *
      ∑' k : ℤ, ve_pb μ k * (pp : K⸨X⸩) ^ ve_f k * (μ * z) ^ k := by
    rw [← ve_refl.tsum_eq (fun k : ℤ ↦ ve_pb μ k * (pp : K⸨X⸩) ^ ve_f k * (μ * z) ^ k),
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [ve_refl, Equiv.coe_fn_mk]
    rw [show μ * (pp : K⸨X⸩) ^ (-n) * z = μ * z * pp ^ (-n) by ring, ve_θ_shift hμz, ve_f_neg,
      ve_pb, show -n - 1 = -(n + 1) by ring, zpow_neg, zpow_neg, zpow_neg,
      zpow_add_one₀ hμz]
    by_cases hB : (μ * ((pp : K⸨X⸩) ^ (n + 1))⁻¹; (pp : K⸨X⸩))_∞ = 0
    · simp [hB]
    · have := zpow_ne_zero n hμz
      field_simp
  rw [ve_R, hsum, ve_Ψ]
  field_simp

end MockTheta.V90
