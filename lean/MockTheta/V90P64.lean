module

public import MockTheta.V113P94
import Mathlib.Tactic

/-!
# v90 Lemma P64: `R_μ` as a bilateral series

Formal setting: `Q = X` (`pp`) in `K⸨X⸩`, X-adic sums.
`j(t) = j(t; Q) = Σ_{n∈ℤ} (−1)ⁿQ^{n(n−1)/2}tⁿ`,
`θ₁(x) = j(−x)`, `(μ; Q)_m = (μ; Q)∞/(μQ^m; Q)∞` for `m ∈ ℤ`,
`Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m Q^{m(m+1)/2} w^m`. `R_μ = K(z; μ, −1)/J` as in v89 (`ve_RA`), and
its form `−z⁻¹Σ_{n∈ℤ} 1/((μQ^{−n−1}; Q)∞·θ₁(μQ^{−n}z))` of v89 §1 Remark 1 (`ve_R`); the two
agree by Remark 1, proved here by partial fractions (`ve_pf_hasSum`, `ve_remark1`). The theta
functions take the nome `q` as an argument.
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
noncomputable def ve_j (q t : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℤ, (-1 : K⸨X⸩) ^ n * q ^ ve_e n * t ^ n

/-- `θ₁(x) = j(−x)`. -/
noncomputable def ve_θ (q x : K⸨X⸩) : K⸨X⸩ := ve_j q (-x)

lemma ve_θ_eq (q x : K⸨X⸩) : ve_θ q x = ∑' n : ℤ, q ^ ve_e n * x ^ n := by
  refine tsum_congr fun n ↦ ?_
  have h1 : ((-1 : K⸨X⸩) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  rw [neg_eq_neg_one_mul x, mul_zpow]
  linear_combination (q ^ ve_e n * x ^ n) * h1

/-- Quasi-periodicity: `θ₁(xQ^{−n}) = xⁿQ^{−n(n+1)/2}θ₁(x)` for `n ∈ ℤ`. -/
lemma ve_θ_shift {q x : K⸨X⸩} (hq0 : q ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    ve_θ q (x * q ^ (-n)) = x ^ n * q ^ (-ve_f n) * ve_θ q x := by
  have hp := hq0
  rw [ve_θ_eq, ve_θ_eq, ← tsum_mul_left, ← (Equiv.addRight n).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.coe_addRight]
  rw [mul_zpow, ← zpow_mul, zpow_add₀ hx]
  calc _ = x ^ k * x ^ n * (q ^ ve_e (k + n) * q ^ (-n * (k + n))) := by ring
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
lemma ve_hasSum_j {q t : K⸨X⸩} (hq0 : q ≠ 0) (hq : IsTopologicallyNilpotent q) (ht : t ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1 : K⸨X⸩) ^ n * q ^ ve_e n * t ^ n)
      ((q; q)_∞ * (t; q)_∞ * (q / t; q)_∞) := by
  have hp := hq0
  have h := jacobi_triple_product_hasSum' hq (show t * (q / t) = q by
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
    rw [neg_pow (q / t), div_pow, h1, zpow_add₀ hp, zpow_natCast, zpow_natCast]
    field_simp

lemma ve_v_C_le (a : K) : Valued.v (HahnSeries.C a : K⸨X⸩) ≤ 1 := by
  rw [LaurentSeries.val_le_one_iff_eq_coe]
  exact ⟨PowerSeries.C a, by simp⟩

lemma ve_C_ne {a : K} (ha : a ≠ 0) : (HahnSeries.C a : K⸨X⸩) ≠ 0 := by
  simpa using ha

/-- `θ₁(a) ≠ 0` for a constant `a ≠ 0, −1`. -/
lemma ve_θ_ne {a : K} (ha : a ≠ 0) (ha1 : a ≠ -1) : ve_θ pp (HahnSeries.C a : K⸨X⸩) ≠ 0 := by
  set x : K⸨X⸩ := HahnSeries.C a with hxd
  have hx : x ≠ 0 := ve_C_ne ha
  have hp := pp_ne_zero (K := K)
  have hxv := ve_v_C_le a
  have hxi : Valued.v x⁻¹ ≤ 1 := by
    rw [hxd, ← map_inv₀ HahnSeries.C]; exact ve_v_C_le _
  rw [ve_θ, ve_j, (ve_hasSum_j hp V115.ve_tn1 (neg_ne_zero.mpr hx)).tsum_eq,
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
noncomputable def ve_pb (q μ : K⸨X⸩) (m : ℤ) : K⸨X⸩ :=
  (μ; q)_∞ / (μ * q ^ m; q)_∞

/-- `Ψ(μ, w) = Σ_{m∈ℤ} (μ; Q)_m Q^{m(m+1)/2} w^m`. -/
noncomputable def ve_Ψ (q μ w : K⸨X⸩) : K⸨X⸩ :=
  ∑' m : ℤ, ve_pb q μ m * q ^ ve_f m * w ^ m

/-- `R_μ(z) = −z⁻¹Σ_{n∈ℤ} 1/((μQ^{−n−1}; Q)∞·θ₁(μQ^{−n}z))` (v89 §1 Remark 1). -/
noncomputable def ve_R (q μ z : K⸨X⸩) : K⸨X⸩ :=
  -z⁻¹ * ∑' n : ℤ, 1 / ((μ * q ^ (-n - 1); q)_∞ *
    ve_θ q (μ * q ^ (-n) * z))

/-- The reflection `n ↦ −n − 1` of `ℤ`. -/
def ve_refl : ℤ ≃ ℤ where
  toFun n := -n - 1
  invFun n := -n - 1
  left_inv n := by ring
  right_inv n := by ring

/-- `R_μ(z) = −μΨ(μ, μz)/(θ₁(μz)(μ; Q)∞)` for any `μ, z ≠ 0` with `θ₁(μz) ≠ 0` and
`(μ; Q)∞ ≠ 0`. -/
lemma ve_R_eq {q μ z : K⸨X⸩} (hq0 : q ≠ 0) (hμ : μ ≠ 0) (hz : z ≠ 0) (hθ : ve_θ q (μ * z) ≠ 0)
    (hA : (μ; q)_∞ ≠ 0) :
    ve_R q μ z = -μ * ve_Ψ q μ (μ * z) / (ve_θ q (μ * z) * (μ; q)_∞) := by
  have hp := hq0
  have hμz : μ * z ≠ 0 := mul_ne_zero hμ hz
  have hsum : ∑' n : ℤ, 1 / ((μ * q ^ (-n - 1); q)_∞ *
      ve_θ q (μ * q ^ (-n) * z)) = μ * z / (ve_θ q (μ * z) * (μ; q)_∞) *
      ∑' k : ℤ, ve_pb q μ k * q ^ ve_f k * (μ * z) ^ k := by
    rw [← ve_refl.tsum_eq (fun k : ℤ ↦ ve_pb q μ k * q ^ ve_f k * (μ * z) ^ k),
      ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [ve_refl, Equiv.coe_fn_mk]
    rw [show μ * q ^ (-n) * z = μ * z * q ^ (-n) by ring, ve_θ_shift hq0 hμz, ve_f_neg,
      ve_pb, show -n - 1 = -(n + 1) by ring, zpow_neg, zpow_neg, zpow_neg,
      zpow_add_one₀ hμz]
    by_cases hB : (μ * (q ^ (n + 1))⁻¹; q)_∞ = 0
    · simp [hB]
    · have := zpow_ne_zero n hμz
      field_simp
  rw [ve_R, hsum, ve_Ψ]
  field_simp

/-! ### v89 §1 Remark 1: `φ̂₋₁(ξ)/J = −1/(ξ/Q; Q)∞` (partial fractions) -/

section Remark1

variable {q : K⸨X⸩}

lemma ve_v_qq (hqv : Valued.v q ≤ exp (-1)) (j : ℕ) : Valued.v ((q; q)_j) = 1 :=
  valuation_qPochhammer (hqv.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num))
    (hqv.trans (by rw [← exp_zero, exp_le_exp]; norm_num)) j

lemma ve_qq_ne (hqv : Valued.v q ≤ exp (-1)) (j : ℕ) : (q; q)_j ≠ 0 := by
  intro h; have := ve_v_qq hqv j; rw [h, map_zero] at this; exact zero_ne_one this

lemma ve_tri_choose (j : ℕ) : j * (j + 1) / 2 = j.choose 2 + j := by
  have h := V115.ve_two_choose_add j
  rw [show j * (j + 1) = 2 * (j.choose 2 + j) by nlinarith, Nat.mul_div_cancel_left _ two_pos]

/-- The partial-fraction terms `(−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − xqʲ))`. -/
noncomputable def ve_pf (q x : K⸨X⸩) (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * q ^ (j * (j + 1) / 2) / ((q; q)_j * (1 - x * q ^ j))

lemma ve_pf_nil (hqv : Valued.v q ≤ exp (-1)) {x : K⸨X⸩} (hx : Valued.v x ≤ exp (-1)) :
    HasSum (ve_pf q x) ((q; q)_∞ / (x; q)_∞) := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  have hq1 : Valued.v q ≤ 1 := hqv.trans (by rw [← exp_zero, exp_le_exp]; norm_num)
  set g : ℕ × ℕ → K⸨X⸩ := fun y ↦ (-1) ^ y.1 * q ^ (y.1 * (y.1 + 1) / 2) / (q; q)_y.1 *
    (x ^ y.2 * (q ^ y.1) ^ y.2) with hg
  have hs : Summable g := V115.ve_summable_prod fun y ↦ by
    simp only [hg]
    rw [map_mul, map_div₀, ve_v_qq hqv, div_one, map_mul, map_mul, map_pow, map_pow, map_pow,
      map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    calc _ ≤ exp (-1) ^ (y.1 * (y.1 + 1) / 2) * (exp (-1) ^ y.2 * 1) := by
          gcongr
          rw [map_pow]; exact pow_le_one₀ zero_le (pow_le_one₀ zero_le hq1)
      _ ≤ _ := by
        rw [mul_one, ← pow_add, ← exp_nsmul, exp_le_exp, nsmul_eq_mul, ve_tri_choose]
        push_cast; omega
  have hrow := hs.hasSum.prod_fiberwise fun j ↦ by
    have hv : Valued.v (x * q ^ j) ≤ exp (-1) := by
      rw [map_mul, map_pow]; exact mul_le_of_le_one_right' (pow_le_one₀ zero_le hq1) |>.trans hx
    exact ((V115.ve_geom hv).mul_left ((-1) ^ j * q ^ (j * (j + 1) / 2) / (q; q)_j)).congr_fun
      fun k ↦ by simp only [hg]; ring
  have hsw := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum
  have hcol := hsw.prod_fiberwise fun k ↦ by
    have h := (hasSum_qPochhammerInf (q ^ (k + 1)) hqn).mul_left (x ^ k)
    refine h.congr_fun fun j ↦ ?_
    simp only [hg, Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      qPochhammerInfInner]
    rw [(isUnit_iff_ne_zero.mpr (ve_qq_ne hqv j)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    rw [ve_tri_choose, neg_pow (q ^ (k + 1)), ← pow_mul]
    ring
  have hE : ∀ k : ℕ, (q ^ (k + 1); q)_∞ = (q; q)_∞ / (q; q)_k := fun k ↦ by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k hqn (a := q),
      show q * q ^ k = q ^ (k + 1) by ring]
    field_simp [ve_qq_ne hqv k]
  have hxn := isTopologicallyNilpotent_of_valuation_le hx
  have hI := hasSum_bInv_qPochhammerInf x q hxn hqn
  rw [(isUnit_qPochhammerInf hxn hqn).bInv_eq_inv_unit] at hI
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at hI
  have hK := hI.mul_left (q; q)_∞
  have hK' : HasSum (fun k ↦ x ^ k * (q ^ (k + 1); q)_∞) ((q; q)_∞ / (x; q)_∞) := by
    rw [div_eq_mul_inv]
    refine hK.congr_fun fun k ↦ ?_
    rw [hE, (isUnit_iff_ne_zero.mpr (ve_qq_ne hqv k)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    ring
  rw [← hK'.unique hcol] at hrow
  exact hrow.congr_fun fun j ↦ by rw [ve_pf, div_eq_mul_inv, mul_inv]; ring

lemma ve_pf_summable (hqv : Valued.v q ≤ exp (-1)) (x : K⸨X⸩) : Summable (ve_pf q x) := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  have hc : Tendsto (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * q ^ (j * (j + 1) / 2) / (q; q)_j) atTop
      (nhds 0) := by
    refine tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [eventually_ge_atTop D.toNat] with j hj
    rw [map_div₀, ve_v_qq hqv, div_one, map_mul, map_pow, map_pow, Valuation.map_neg, map_one,
      one_pow, one_mul]
    calc _ ≤ exp (-1) ^ (j * (j + 1) / 2) := pow_le_pow_left₀ zero_le hqv _
      _ ≤ _ := by
        rw [← exp_nsmul, exp_le_exp, nsmul_eq_mul, ve_tri_choose]; push_cast; omega
  have hd : Tendsto (fun j : ℕ ↦ (1 - x * q ^ j)⁻¹) atTop (nhds 1) := by
    have h : Tendsto (fun j : ℕ ↦ 1 - x * q ^ j) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : K⸨X⸩))).sub (hqn.const_mul x)
    simpa using h.inv₀ one_ne_zero
  have h := hc.mul hd
  rw [zero_mul] at h
  refine h.congr fun j ↦ ?_
  rw [ve_pf, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- `(1 − x)·F(x) = F(xq)` for the partial-fraction sum `F`. -/
lemma ve_pf_rec (hqv : Valued.v q ≤ exp (-1)) {x : K⸨X⸩} (hx : ∀ j : ℕ, 1 - x * q ^ j ≠ 0) :
    (1 - x) * ∑' j, ve_pf q x j = ∑' j, ve_pf q (x * q) j := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  have he := hasSum_qPochhammerInf (1 : K⸨X⸩) hqn
  have he0 : ((1 : K⸨X⸩); q)_∞ = 0 := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 hqn (a := 1), qPochhammer_one,
      sub_self, zero_mul]
  rw [he0] at he
  rw [← hasSum_nat_add_iff' 1] at he
  have h1 := (ve_pf_summable hqv (x * q)).hasSum
  have hsum := he.add h1
  have hS := (ve_pf_summable hqv x).hasSum.mul_left (1 - x)
  rw [← hasSum_nat_add_iff' 1] at hS
  have key : ∀ j : ℕ, (1 - x) * ve_pf q x (j + 1) =
      qPochhammerInfInner (-1) q (j + 1) + ve_pf q (x * q) j := fun j ↦ by
    have hc := ve_qq_ne hqv j
    have h1q : (1 : K⸨X⸩) - q * q ^ j ≠ 0 := by
      have := ve_qq_ne hqv (j + 1); rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have hx1 := hx (j + 1)
    have hx0 := hx j
    rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr (ve_qq_ne hqv (j + 1))).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    rw [ve_pf, ve_pf, qPochhammer_succ', ve_tri_choose, ve_tri_choose, Nat.choose_succ_succ',
      Nat.choose_one_right]
    rw [show x * q * q ^ j = x * q ^ (j + 1) by ring] at *
    field_simp
    ring
  have hS' := hS.unique (hsum.congr_fun fun j ↦ by rw [key])
  have h0 : ∑ i ∈ range 1, (1 - x) * ve_pf q x i = 1 := by
    have hx0 : (1 : K⸨X⸩) - x ≠ 0 := by simpa using hx 0
    simp [ve_pf, mul_inv_cancel₀ hx0]
  have h0' : ∑ i ∈ range 1, qPochhammerInfInner (-1) q i = 1 := by
    simp [qPochhammerInfInner]
  rw [h0, h0'] at hS'
  linear_combination hS'

/-- Partial fractions: `Σ_j (−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − xqʲ)) = (q; q)∞/(x; q)∞` whenever
no `1 − xqʲ` vanishes. -/
lemma ve_pf_hasSum (hqv : Valued.v q ≤ exp (-1)) {x : K⸨X⸩} (hx : ∀ j : ℕ, 1 - x * q ^ j ≠ 0) :
    HasSum (ve_pf q x) ((q; q)_∞ / (x; q)_∞) := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  suffices h : ∀ N : ℕ, ∀ y : K⸨X⸩, Valued.v (y * q ^ N) ≤ exp (-1) →
      (∀ j : ℕ, 1 - y * q ^ j ≠ 0) → ∑' j, ve_pf q y j = (q; q)_∞ / (y; q)_∞ by
    obtain ⟨m, hm⟩ := V113.ve_exists_bound x
    refine (h (m + 1) x ?_ hx) ▸ (ve_pf_summable hqv x).hasSum
    rw [map_mul, map_pow]
    calc _ ≤ exp (m : ℤ) * exp (-1) ^ (m + 1) := by gcongr
      _ = _ := by rw [← exp_nsmul, ← exp_add, nsmul_eq_mul]; push_cast; ring_nf
  intro N
  induction N with
  | zero => intro y hy _; simpa using (ve_pf_nil hqv hy).tsum_eq
  | succ N ih =>
    intro y hy hyj
    have h1 := ih (y * q) (by rw [mul_assoc, ← pow_succ']; exact hy)
      (fun j ↦ by rw [mul_assoc, ← pow_succ']; exact hyj (j + 1))
    have hy0 : (1 : K⸨X⸩) - y ≠ 0 := by simpa using hyj 0
    have hr := ve_pf_rec hqv hyj
    rw [h1] at hr
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 hqn (a := y), qPochhammer_one,
      pow_one]
    rw [mul_comm (1 - y), ← div_div, ← hr]
    field_simp

end Remark1

/-- `φ̂_E(ξ) = −Σ_j Q^{j(j+1)/2}Eʲ/((Q; Q)_j(1 − ξQ^{j−1}))` (v89). -/
noncomputable def ve_φ (q E ξ : K⸨X⸩) : K⸨X⸩ :=
  -∑' j : ℕ, q ^ (j * (j + 1) / 2) * E ^ j / ((q; q)_j * (1 - ξ * q ^ ((j : ℤ) - 1)))

/-- `K(z; μ, E) = z⁻¹Σ_{n∈ℤ} φ̂_E(μQ^{−n})/θ₁(μQ^{−n}z)` (v89). -/
noncomputable def ve_K (q μ E z : K⸨X⸩) : K⸨X⸩ :=
  z⁻¹ * ∑' n : ℤ, ve_φ q E (μ * q ^ (-n)) / ve_θ q (μ * q ^ (-n) * z)

/-- `R_μ = K(z; μ, −1)/J` (v89). -/
noncomputable def ve_RA (q μ z : K⸨X⸩) : K⸨X⸩ := ve_K q μ (-1) z / (q; q)_∞

/-- v89 §1 Remark 1: `φ̂₋₁(ξ)/J = −1/(ξ/Q; Q)∞`, whenever no `1 − ξQ^{j−1}` vanishes. -/
lemma ve_remark1 {q : K⸨X⸩} (hqv : Valued.v q ≤ exp (-1)) (hq0 : q ≠ 0) {ξ : K⸨X⸩}
    (hξ : ∀ j : ℕ, 1 - ξ / q * q ^ j ≠ 0) :
    ve_φ q (-1) ξ / (q; q)_∞ = -1 / (ξ / q; q)_∞ := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  have hJ := (isUnit_qPochhammerInf (a := q) hqn hqn).ne_zero
  have h := (ve_pf_hasSum hqv hξ).tsum_eq
  have e : ve_φ q (-1) ξ = -∑' j, ve_pf q (ξ / q) j := by
    rw [ve_φ]; congr 1
    refine tsum_congr fun j ↦ ?_
    rw [ve_pf, zpow_sub_one₀ hq0, zpow_natCast]; ring
  rw [e, h]
  field_simp

lemma ve_v_C {a : K} (ha : a ≠ 0) : Valued.v (HahnSeries.C a : K⸨X⸩) = 1 := by
  refine le_antisymm (ve_v_C_le a) ?_
  have h : (HahnSeries.C a : K⸨X⸩) * HahnSeries.C a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  calc (1 : WithZero (Multiplicative ℤ)) = Valued.v (HahnSeries.C a : K⸨X⸩) *
        Valued.v (HahnSeries.C a⁻¹ : K⸨X⸩) := by rw [← map_mul, h, map_one]
    _ ≤ Valued.v (HahnSeries.C a : K⸨X⸩) * 1 := by gcongr; exact ve_v_C_le _
    _ = _ := mul_one _

lemma ve_one_sub_C {m : K} (hm : m ≠ 0) (hm1 : m ≠ 1) (k : ℤ) :
    1 - (HahnSeries.C m : K⸨X⸩) * (pp : K⸨X⸩) ^ k ≠ 0 := by
  intro h
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zpow_zero, mul_one, ← map_one HahnSeries.C, ← map_sub] at h
    exact ve_C_ne (sub_ne_zero.mpr (Ne.symm hm1)) h
  · have h' : (HahnSeries.C m : K⸨X⸩) * (pp : K⸨X⸩) ^ k = 1 := by linear_combination -h
    have := congrArg Valued.v h'
    rw [map_mul, ve_v_C hm, one_mul, map_zpow₀, v_pp, ← exp_zsmul, map_one, ← exp_zero,
      exp_inj, smul_eq_mul, mul_neg, mul_one, neg_eq_zero] at this
    exact hk this

/-- `R_μ` of v89 agrees with the form of Remark 1. -/
lemma ve_RA_eq {q μ z : K⸨X⸩} (hqv : Valued.v q ≤ exp (-1)) (hq0 : q ≠ 0)
    (hμ : ∀ n : ℤ, ∀ j : ℕ, 1 - μ * q ^ (-n - 1) * q ^ j ≠ 0) :
    ve_RA q μ z = ve_R q μ z := by
  have hqn := isTopologicallyNilpotent_of_valuation_le hqv
  have hJ := (isUnit_qPochhammerInf (a := q) hqn hqn).ne_zero
  rw [ve_RA, ve_K, ve_R, mul_div_assoc, ← tsum_div_const]
  have e : ∀ n : ℤ, ve_φ q (-1) (μ * q ^ (-n)) / ve_θ q (μ * q ^ (-n) * z) / (q; q)_∞ =
      -(1 / ((μ * q ^ (-n - 1); q)_∞ * ve_θ q (μ * q ^ (-n) * z))) := fun n ↦ by
    have hm : μ * q ^ (-n) / q = μ * q ^ (-n - 1) := by
      rw [zpow_sub_one₀ hq0]; ring
    have h := ve_remark1 hqv hq0 (ξ := μ * q ^ (-n)) (fun j ↦ by rw [hm]; exact hμ n j)
    rw [hm] at h
    rw [div_right_comm, h]
    ring
  rw [tsum_congr e, tsum_neg]
  ring

/-- Lemma P64 for the Remark 1 form of `R_μ`: `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)`.

Scope: `Q = X` formal (X-adic sums in `K⸨X⸩`); `μ`, `z` constants in `K` with `μ ≠ 0, 1`,
`z ≠ 0` and `μz ≠ −1`, so that `(μ; Q)∞ ≠ 0` and `θ₁(μz) ≠ 0`; `R_μ` in the form of v89 §1
Remark 1. (R_μ in the form of v89 Remark 1.) -/
theorem lemmaP64_remark1 {m c : K} (hm : m ≠ 0) (hm1 : m ≠ 1) (hc : c ≠ 0) (hmc : m * c ≠ -1) :
    ve_R pp (HahnSeries.C m) (HahnSeries.C c) = -(HahnSeries.C m) *
      ve_Ψ pp (HahnSeries.C m) (HahnSeries.C m * HahnSeries.C c) /
        (ve_θ pp (HahnSeries.C m * HahnSeries.C c) * (HahnSeries.C m; (pp : K⸨X⸩))_∞) := by
  set μ : K⸨X⸩ := HahnSeries.C m with hμd
  set z : K⸨X⸩ := HahnSeries.C c with hzd
  have hμ : μ ≠ 0 := ve_C_ne hm
  have hz : z ≠ 0 := ve_C_ne hc
  have hθ : ve_θ pp (μ * z) ≠ 0 := by
    rw [hμd, hzd, ← map_mul]; exact ve_θ_ne (mul_ne_zero hm hc) hmc
  have hA : (μ; (pp : K⸨X⸩))_∞ ≠ 0 := by
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf 1 V115.ve_tn1 (a := μ), qPochhammer_one]
    refine mul_ne_zero ?_ (isUnit_qPochhammerInf (isTopologicallyNilpotent_of_valuation_le
      (by rw [map_mul, pow_one, v_pp]; exact mul_le_of_le_one_left' (ve_v_C_le m)))
      V115.ve_tn1).ne_zero
    rw [hμd, ← map_one HahnSeries.C, ← map_sub]
    exact ve_C_ne (sub_ne_zero.mpr (Ne.symm hm1))
  exact ve_R_eq (pp_ne_zero (K := K)) hμ hz hθ hA

/-- Lemma P64: `R_μ(z) = −μ·Ψ(μ, μz)/(θ₁(μz)·(μ; Q)∞)`, with `R_μ = K(z; μ, −1)/J` and
`K(z; μ, E) = z⁻¹Σ_n φ̂_E(μQ^{−n})/θ₁(μQ^{−n}z)` as defined in v89.

Scope: `Q = X` formal (X-adic sums in `K⸨X⸩`); `μ`, `z` constants in `K` with `μ ≠ 0, 1`,
`z ≠ 0` and `μz ≠ −1`, so that every `1 − μQ^k` (`k ∈ ℤ`), `(μ; Q)∞` and `θ₁(μz)` are nonzero
(proved). v89 §1 Remark 1 (`φ̂₋₁(ξ)/J = −1/(ξ/Q; Q)∞`) is proved here (`ve_remark1`).
[formalises: v90 Lemma P64] -/
theorem lemmaP64 {m c : K} (hm : m ≠ 0) (hm1 : m ≠ 1) (hc : c ≠ 0) (hmc : m * c ≠ -1) :
    ve_RA pp (HahnSeries.C m) (HahnSeries.C c) = -(HahnSeries.C m) *
      ve_Ψ pp (HahnSeries.C m) (HahnSeries.C m * HahnSeries.C c) /
        (ve_θ pp (HahnSeries.C m * HahnSeries.C c) * (HahnSeries.C m; (pp : K⸨X⸩))_∞) := by
  have hp := pp_ne_zero (K := K)
  rw [ve_RA_eq (by rw [v_pp]) hp fun n j ↦ by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hp]; exact ve_one_sub_C hm hm1 _]
  exact lemmaP64_remark1 hm hm1 hc hmc

end MockTheta.V90
