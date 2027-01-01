module

public import MockTheta.N77AD1P408
public import QSeries.AppellLerch.InvJTheta
import Mathlib.Tactic

/-!
# v288 Lemma P409 (1), (2): the Appell–Lerch form of `g₂` and the modular sum `H(x) + H(−x)`

For `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`:

* (1) `g₂(x; q) = (−q; q)_∞/(q; q)_∞ · Σ_{n∈ℤ} (−1)ⁿq^{n²+n}/(1 − xqⁿ)` (`n77_ad1_lemmaP409_one`);
* (2) `H(x; q) + H(−x; q) = 2 + 2(−q; q)_∞/(q; q)_∞ · (q²; q²)_∞²/((x²q²; q²)_∞(q²/x²; q²)_∞)` for
  `x ∉ ±q^ℤ`, and at `x = ω`: `𝒞₁(q) + 𝒞₂(q) = 2 + 2(−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`
  (`n77_ad1_lemmaP409_two`).

Proof of (1): both sides satisfy `f(qx) + x²f(x) = −x` (for `g₂` from the symmetries of `H`,
`g₂` and the telescoping identity `n77_ad1_H_eq_in`; for the Appell–Lerch side by a shift of the
summation index and `Σ(−1)ⁿq^{n²−n} = 0`, `Σ(−1)ⁿq^{n²} = (q; q)_∞/(−q; q)_∞`), so `h` = their
difference has `h(qx) = −x²h(x)`. The text then computes the residue at `x = 1` and uses Laurent
expansions; here, instead, `F = h·j(x; q)²` is holomorphic on `ℂ ∖ {0}` (both `g₂·j` and the
Appell–Lerch sum times `j` are series of entire functions) with `F(qx) = −F(x)`, so `F` is
`q²`-periodic, hence constant (`QSeries.AppellLerch.eq_of_mul_periodic`), hence `0`. No residue is
needed. (2) is the text's proof, with the partial fractions of `1/j` from
`QSeries.AppellLerch.hasSum_inv_jTheta`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.AppellLerch QSeries.Analytic QSeries.Identities

/-! ### Definitions -/

/-- The terms `(−1)ⁿq^{n²+n}/(1 − xqⁿ)` of McIntosh's Appell–Lerch sum. -/
def n77_ad1_ALt (x q : ℂ) (n : ℤ) : ℂ := (-1) ^ n * q ^ (n ^ 2 + n) / (1 - x * q ^ n)

/-- `Σ_{n∈ℤ} (−1)ⁿq^{n²+n}/(1 − xqⁿ)`. -/
def n77_ad1_AL (x q : ℂ) : ℂ := ∑' n : ℤ, n77_ad1_ALt x q n

/-- The Appell–Lerch sum times `j(x; q)`, as a series of entire functions. -/
def n77_ad1_ALJ (x q : ℂ) : ℂ := ∑' n : ℤ, (-1) ^ n * q ^ (n ^ 2 + n) * jDiv q n x

/-- The terms of `g₂(x; q)·j(x; q)`. -/
def n77_ad1_GJt (x q : ℂ) (n : ℕ) : ℂ :=
  (-q; q)_n * q ^ (n + 1).choose 2 *
    ((x * q ^ (n + 1); q)_∞ * (q ^ (n + 2) / x; q)_∞ * (q; q)_∞)

/-- `g₂(x; q)·j(x; q)`, as a series of entire functions. -/
def n77_ad1_GJ (x q : ℂ) : ℂ := ∑' n : ℕ, n77_ad1_GJt x q n

/-! ### Exponents and summability -/

lemma n77_ad1_zpow_tri {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n : ℤ) :
    q ^ (n ^ 2 + n) = (q ^ 2) ^ zChoose2 n * (q ^ 2) ^ n := by
  have h1 := zTri_mul_two n
  have h2 : zTri n = zChoose2 n + n := by rw [zTri_eq_zChoose2, zChoose2_add_one]
  rw [← zpow_add₀ (pow_ne_zero 2 hq), ← zpow_natCast q 2, ← zpow_mul]
  congr 1; push_cast; linear_combination -h1 + 2 * h2

lemma n77_ad1_summable_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable fun n : ℤ ↦ ‖q‖ ^ (n ^ 2 + n) := by
  have h := summable_norm_theta (q := q ^ 2) (z := q ^ 2) (pow_ne_zero 2 hq0)
    (QSeries.Analytic.norm_sq_lt_one hq) (pow_ne_zero 2 hq0)
  refine h.congr fun n ↦ ?_
  rw [n77_ad1_zpow_tri (norm_ne_zero_iff.mpr hq0), norm_pow]

lemma n77_ad1_norm_sign_pow (q : ℂ) (n : ℤ) :
    ‖(-1 : ℂ) ^ n * q ^ (n ^ 2 + n)‖ = ‖q‖ ^ (n ^ 2 + n) := by
  rw [norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-! ### Holomorphy of the two numerators -/

lemma n77_ad1_differentiableOn_ALJ {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun x ↦ n77_ad1_ALJ x q) {0}ᶜ := by
  intro u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set U : Set ℂ := {u | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUsub : U ⊆ {0}ᶜ := fun u hu h0 ↦ by
    rw [Set.mem_singleton_iff] at h0
    subst h0
    have := hu.1
    rw [norm_zero] at this
    linarith
  set C := (1 + ‖q‖ / (‖u0‖ / 2)) * Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) ^ 2 *
    Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) ^ 2 * ‖qPochhammerInf q q‖ with hC
  have hsum : Summable fun n : ℤ ↦ ‖q‖ ^ (n ^ 2 + n) * C :=
    (n77_ad1_summable_sq hq0 hq).mul_right C
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (n : ℤ) (u : ℂ) ↦ (-1) ^ n * q ^ (n ^ 2 + n) * jDiv q n u) hsum
    (fun n ↦ (differentiableOn_const _).mul ((differentiableOn_jDiv hq n).mono hUsub)) hUo
    (fun n u hu ↦ by
      rw [norm_mul, n77_ad1_norm_sign_pow]
      exact mul_le_mul_of_nonneg_left
        (norm_jDiv_le hq (by positivity) hu.1.le hu.2.le n) (by positivity))
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

lemma n77_ad1_differentiableOn_GJ {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (fun x ↦ n77_ad1_GJ x q) {0}ᶜ := by
  intro u0 hu0
  have hu0' : 0 < ‖u0‖ := norm_pos_iff.mpr hu0
  set U : Set ℂ := {u | ‖u0‖ / 2 < ‖u‖ ∧ ‖u‖ < 2 * ‖u0‖} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUsub : U ⊆ {0}ᶜ := fun u hu h0 ↦ by
    rw [Set.mem_singleton_iff] at h0
    subst h0
    have := hu.1
    rw [norm_zero] at this
    linarith
  have h1q : 0 < 1 - ‖q‖ := by linarith
  have hpow : ∀ n : ℕ, ‖q‖ ^ n ≤ 1 := fun n ↦ pow_le_one₀ (norm_nonneg _) hq.le
  set E := Real.exp (‖-q‖ / (1 - ‖q‖))
  set C := E * (Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) * Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) *
    ‖qPochhammerInf q q‖) with hC
  have hsum : Summable fun n : ℕ ↦ ‖q‖ ^ n.choose 2 * C := by
    have := (summable_pow_choose_two_mul_pow_of_nonneg (norm_nonneg q) hq 1).mul_right C
    simpa using this
  have hdP := differentiable_qPochhammerInf hq
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun (n : ℕ) (u : ℂ) ↦ n77_ad1_GJt u q n) hsum
    (fun n ↦ by
      refine (differentiableOn_const _).mul (DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_)
        (differentiableOn_const _))
      · exact (hdP.comp (differentiable_id.mul_const _)).differentiableOn
      · exact hdP.comp_differentiableOn
          ((differentiableOn_const _).div differentiableOn_id fun x hx ↦ hUsub hx)) hUo
    (fun n u hu ↦ by
      have hu1 : ‖u0‖ / 2 < ‖u‖ := hu.1
      have hu2 : ‖u‖ < 2 * ‖u0‖ := hu.2
      have hupos : 0 < ‖u‖ := by linarith
      rw [n77_ad1_GJt, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
      have b1 : ‖(-q; q)_n‖ ≤ E := norm_qPochhammer_le (-q) hq n
      have b2 : ‖(u * q ^ (n + 1); q)_∞‖ ≤ Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) := by
        refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
        refine div_le_div_of_nonneg_right ?_ h1q.le
        rw [norm_mul, norm_pow]
        nlinarith [hpow (n + 1), norm_nonneg u]
      have b3 : ‖(q ^ (n + 2) / u; q)_∞‖ ≤ Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) := by
        refine (norm_qPochhammerInf_le _ hq).trans (Real.exp_le_exp.mpr ?_)
        refine div_le_div_of_nonneg_right ?_ h1q.le
        rw [norm_div, norm_pow, pow_succ]
        calc ‖q‖ ^ (n + 1) * ‖q‖ / ‖u‖ ≤ 1 * ‖q‖ / ‖u‖ := by
              gcongr; exact hpow _
          _ ≤ ‖q‖ / (‖u0‖ / 2) := by
              rw [one_mul]; exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hu1.le
      have b4 : ‖q‖ ^ (n + 1).choose 2 ≤ ‖q‖ ^ n.choose 2 := n77_ad1_pow_choose_le hq n
      calc ‖(-q; q)_n‖ * ‖q‖ ^ (n + 1).choose 2 * (‖(u * q ^ (n + 1); q)_∞‖ *
            ‖(q ^ (n + 2) / u; q)_∞‖ * ‖(q; q)_∞‖)
          ≤ E * ‖q‖ ^ n.choose 2 * (Real.exp (2 * ‖u0‖ / (1 - ‖q‖)) *
            Real.exp (‖q‖ / (‖u0‖ / 2) / (1 - ‖q‖)) * ‖(q; q)_∞‖) := by gcongr
        _ = _ := by rw [hC]; ring)
  have hmem : u0 ∈ U := ⟨by linarith, by linarith⟩
  exact ((hd.differentiableAt (hUo.mem_nhds hmem)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ rfl)).differentiableWithinAt

/-! ### The numerators are the products with `j(x; q)` -/

lemma n77_ad1_hasSum_AL {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) : HasSum (n77_ad1_ALt x q) (n77_ad1_AL x q) := by
  obtain ⟨c, hc, hcle⟩ := exists_le_norm_one_sub_zpow_mul hq0 hq hx0 hx
  refine (Summable.of_norm_bounded ((n77_ad1_summable_sq hq0 hq).mul_right c⁻¹)
    fun n ↦ ?_).hasSum
  rw [n77_ad1_ALt, norm_div, n77_ad1_norm_sign_pow, div_eq_mul_inv, mul_comm x]
  gcongr
  exact hcle n

lemma n77_ad1_ALJ_eq {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) : n77_ad1_ALJ x q = n77_ad1_AL x q * jTheta q x := by
  rw [n77_ad1_ALJ, n77_ad1_AL, ← (n77_ad1_hasSum_AL hq0 hq hx0 hx).summable.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hne : 1 - q ^ n * x ≠ 0 := fun h ↦ hx (-n) (by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; linear_combination -h))
  have h := one_sub_mul_jDiv hq0 hq n hx0
  rw [n77_ad1_ALt, ← h, mul_comm x]
  field_simp

lemma n77_ad1_GJ_eq {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) : n77_ad1_GJ x q = n77_ad1_g21 x q * jTheta q x := by
  obtain ⟨-, h2, h3, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hx0 hx
  obtain ⟨-, -, sg, -, -⟩ := n77_ad1_conv_in hq0 hq hx0 hx
  rw [n77_ad1_GJ, n77_ad1_g21, ← sg.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have := h2 (n + 1); have := h3 (n + 1)
  rw [n77_ad1_gt, n77_ad1_GJt, jTheta, qPochhammerInf_eq_qPochhammer_mul x hq (n + 1),
    qPochhammerInf_eq_qPochhammer_mul (q / x) hq (n + 1),
    show q / x * q ^ (n + 1) = q ^ (n + 2) / x by ring]
  field_simp

/-! ### The functional equations -/

lemma n77_ad1_H_inv (x q : ℂ) (hq0 : q ≠ 0) (hx0 : x ≠ 0) :
    n77_ad1_H x⁻¹ q = n77_ad1_H x q := by
  rw [n77_ad1_H, n77_ad1_H]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ad1_Ht, n77_ad1_Ht, show x⁻¹ * q = q / x by ring, show q / x⁻¹ = x * q by
    field_simp, mul_comm ((q / x; q)_n)]

lemma n77_ad1_g21_symm (w q : ℂ) (hq0 : q ≠ 0) (hw0 : w ≠ 0) :
    n77_ad1_g21 (q / w) q = n77_ad1_g21 w q := by
  rw [n77_ad1_g21, n77_ad1_g21]
  refine tsum_congr fun n ↦ ?_
  rw [n77_ad1_gt, n77_ad1_gt, show q / (q / w) = w by field_simp, mul_comm ((q / w; q)_(n + 1))]

/-- `g₂(qx) + x²g₂(x) = −x` for `x ∉ q^ℤ`, `x² ≠ 1`. -/
lemma n77_ad1_g21_fe {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (hx2 : x ^ 2 ≠ 1) :
    n77_ad1_g21 (q * x) q + x ^ 2 * n77_ad1_g21 x q = -x := by
  have hxi : ∀ k : ℤ, x⁻¹ ≠ q ^ k := fun k h ↦ hx (-k) (by rw [zpow_neg, ← h, inv_inv])
  have e1 := n77_ad1_H_eq_in hq0 hq hx0 hx
  have e2 := n77_ad1_H_eq_in hq0 hq (inv_ne_zero hx0) hxi
  rw [n77_ad1_H_inv x q hq0 hx0, show x⁻¹ = q / (q * x) by field_simp,
    n77_ad1_g21_symm _ q hq0 (mul_ne_zero hq0 hx0), show q / (q * x) = x⁻¹ by field_simp] at e2
  have hx21 : x ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hx2
  apply mul_left_cancel₀ hx21
  linear_combination (norm := (field_simp; ring)) x ^ 2 * (e1 - e2)

lemma n77_ad1_zpow_sub_one (q : ℂ) (m : ℤ) :
    q ^ ((m - 1) ^ 2 + (m - 1)) = (q ^ 2) ^ zChoose2 m := by
  have h1 := zTri_mul_two (m - 1)
  have h2 : zTri (m - 1) = zChoose2 m := by rw [zTri_eq_zChoose2, sub_add_cancel]
  rw [← zpow_natCast q 2, ← zpow_mul]
  congr 1; push_cast; linear_combination -h1 + 2 * h2

lemma n77_ad1_zpow_sq {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    (q ^ 2) ^ zChoose2 m * q ^ m = q ^ (m ^ 2) := by
  have h1 := zTri_mul_two (m - 1)
  have h2 : zTri (m - 1) = zChoose2 m := by rw [zTri_eq_zChoose2, sub_add_cancel]
  rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
  congr 1; push_cast; linear_combination h1 - 2 * h2

/-- `(−q; q)_∞/(q; q)_∞ · j(q; q²) = 1`, i.e. `Σ(−1)ⁿq^{n²}·(−q; q)_∞/(q; q)_∞ = 1`. -/
lemma n77_ad1_c_mul_theta4 {q : ℂ} (hq : ‖q‖ < 1) :
    (-q; q)_∞ / (q; q)_∞ * jTheta (q ^ 2) q = 1 := by
  have h1 := QSeries.AppellLerch.qPochhammerInf_neg_mul_odd hq
  have h2 := QSeries.AppellLerch.qPochhammerInf_even_mul_odd hq q
  have hq1 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq
  rw [jTheta, show q ^ 2 / q = q by
    rcases eq_or_ne q 0 with h | h
    · subst h; simp
    · field_simp]
  rw [h2] at hq1 ⊢
  rw [show q * q = q ^ 2 by ring] at hq1 ⊢
  rw [div_mul_eq_mul_div, div_eq_one_iff_eq hq1]
  linear_combination ((q; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞) * h1

/-- `A(qx) + x²A(x) = −x·j(q; q²)` for the Appell–Lerch sum `A = n77_ad1_AL`. -/
lemma n77_ad1_AL_fe {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    n77_ad1_AL (q * x) q + x ^ 2 * n77_ad1_AL x q = -x * jTheta (q ^ 2) q := by
  have hqx : ∀ k : ℤ, q * x ≠ q ^ k := fun k h ↦ hx (k - 1) (by
    rw [zpow_sub_one₀ hq0, ← h]; field_simp)
  have hA1 := n77_ad1_hasSum_AL hq0 hq (mul_ne_zero hq0 hx0) hqx
  have hA2 := n77_ad1_hasSum_AL hq0 hq hx0 hx
  have hA1' := (Equiv.addRight (-1 : ℤ)).hasSum_iff.mpr hA1
  have hq2 := QSeries.Analytic.norm_sq_lt_one hq
  have hJ0 := hasSum_jTheta (q := q ^ 2) (z := 1) (pow_ne_zero 2 hq0) hq2 one_ne_zero
  have hJ1 := hasSum_jTheta (q := q ^ 2) (z := q) (pow_ne_zero 2 hq0) hq2 hq0
  rw [jTheta_one hq2] at hJ0
  have hS := (hA1'.add (hA2.mul_left (x ^ 2))).add ((hJ0.add (hJ1.mul_left x)))
  rw [zero_add] at hS
  have key : ∀ m : ℤ, n77_ad1_ALt (q * x) q (m + -1) + x ^ 2 * n77_ad1_ALt x q m +
      ((-1) ^ m * (q ^ 2) ^ zChoose2 m * 1 ^ m + x * ((-1) ^ m * (q ^ 2) ^ zChoose2 m * q ^ m))
      = 0 := fun m ↦ by
    have hne : 1 - x * q ^ m ≠ 0 := fun h ↦ hx (-m) (by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h))
    have e1 : q * x * q ^ (m - 1) = x * q ^ m := by
      rw [zpow_sub_one₀ hq0]; field_simp
    have e2 := n77_ad1_zpow_sub_one q m
    have e3 : q ^ (m ^ 2 + m) = (q ^ 2) ^ zChoose2 m * q ^ m * q ^ m := by
      rw [n77_ad1_zpow_tri hq0, show (q ^ 2) ^ m = q ^ m * q ^ m by rw [sq, mul_zpow]]; ring
    have e4 : ((-1 : ℂ)) ^ (m - 1) = -(-1) ^ m := by
      rw [zpow_sub_one₀ (by norm_num)]; ring
    rw [n77_ad1_ALt, n77_ad1_ALt, show m + -1 = m - 1 by ring, e1, e4, e2, e3, one_zpow]
    field_simp
    ring
  have hS' : HasSum (fun _ : ℤ ↦ (0 : ℂ))
      (n77_ad1_AL (q * x) q + x ^ 2 * n77_ad1_AL x q + x * jTheta (q ^ 2) q) :=
    hS.congr_fun fun m ↦ (key m).symm
  have := hS'.unique hasSum_zero
  linear_combination this

/-! ### Lemma P409 (1) -/

/-- **v288 Lemma P409 (1)** (McIntosh's Appell–Lerch representation of `g₂`):
`g₂(x; q) = (−q; q)_∞/(q; q)_∞ · Σ_{n∈ℤ} (−1)ⁿq^{n²+n}/(1 − xqⁿ)`, the series converging.
Scope: `0 < |q| < 1`, `x ≠ 0`, `x ∉ q^ℤ`, as in the text. The uniqueness step is done with
`F = (g₂ − A)·j(x; q)²` (holomorphic, `F(qx) = −F(x)`) instead of residues and Laurent series.
[formalises: v288 Lemma P409 (1)] -/
theorem n77_ad1_lemmaP409_one {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) :
    HasSum (n77_ad1_ALt x q) (n77_ad1_AL x q) ∧
      n77_ad1_g21 x q = (-q; q)_∞ / (q; q)_∞ * n77_ad1_AL x q := by
  refine ⟨n77_ad1_hasSum_AL hq0 hq hx0 hx, ?_⟩
  set c := (-q; q)_∞ / (q; q)_∞ with hc
  set F : ℂ → ℂ := fun y ↦ (n77_ad1_GJ y q - c * n77_ad1_ALJ y q) * jTheta q y with hFdef
  have hF : DifferentiableOn ℂ F {0}ᶜ :=
    ((n77_ad1_differentiableOn_GJ hq).sub ((differentiableOn_const c).mul
      (n77_ad1_differentiableOn_ALJ hq0 hq))).mul (differentiableOn_jTheta hq)
  have hFc := hF.continuousOn
  have hmaps : Set.MapsTo (fun y : ℂ ↦ q * y) {0}ᶜ {0}ᶜ := fun y hy ↦ mul_ne_zero hq0 hy
  have hFq : ContinuousOn (fun y ↦ F (q * y)) {0}ᶜ :=
    hFc.comp (continuous_const.mul continuous_id).continuousOn hmaps
  -- the functional equation off a countable set
  set S : Set ℂ := {u | ∃ k : ℤ, u = q ^ k} ∪ {-1} with hS
  have hSc : S.Countable := (countable_zpow q).union (Set.countable_singleton _)
  have hfe : ∀ y : ℂ, y ≠ 0 → y ∉ S → F (q * y) = -F y := by
    intro y hy hyS
    have hyq : ∀ k : ℤ, y ≠ q ^ k := fun k h ↦ hyS (Or.inl ⟨k, h⟩)
    have hym : y ≠ -1 := fun h ↦ hyS (Or.inr h)
    have hy2 : y ^ 2 ≠ 1 := by
      intro h
      have : (y - 1) * (y + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hyq 0 (by rw [zpow_zero]; linear_combination h1)
      · exact hym (by linear_combination h1)
    have hqy : ∀ k : ℤ, q * y ≠ q ^ k := fun k h ↦ hyq (k - 1) (by
      rw [zpow_sub_one₀ hq0, ← h]; field_simp)
    have hqy0 : q * y ≠ 0 := mul_ne_zero hq0 hy
    simp only [hFdef]
    rw [n77_ad1_GJ_eq hq0 hq hqy0 hqy, n77_ad1_ALJ_eq hq0 hq hqy0 hqy, n77_ad1_GJ_eq hq0 hq hy hyq,
      n77_ad1_ALJ_eq hq0 hq hy hyq, jTheta_mul_q hq0 hq hy]
    have g1 := n77_ad1_g21_fe hq0 hq hy hyq hy2
    have a1 := n77_ad1_AL_fe hq0 hq hy hyq
    have c1 : c * jTheta (q ^ 2) q = 1 := n77_ad1_c_mul_theta4 hq
    have eg : n77_ad1_g21 (q * y) q = -y - y ^ 2 * n77_ad1_g21 y q := by linear_combination g1
    have ea : c * n77_ad1_AL (q * y) q = -y - y ^ 2 * (c * n77_ad1_AL y q) := by
      linear_combination c * a1 - y * c1
    rw [show n77_ad1_g21 (q * y) q * -(jTheta q y / y) - c * (n77_ad1_AL (q * y) q *
      -(jTheta q y / y)) = -(n77_ad1_g21 (q * y) q - c * n77_ad1_AL (q * y) q) *
      (jTheta q y / y) by ring, eg, ea]
    field_simp
    ring
  have hfe' : ∀ y : ℂ, y ≠ 0 → F (q * y) = -F y := fun y hy ↦
    eq_of_eq_off_countable hSc hFq hFc.neg (fun z hz hzS ↦ hfe z hz hzS) hy
  have hper : ∀ y : ℂ, y ≠ 0 → F (q ^ 2 * y) = F y := fun y hy ↦ by
    rw [show q ^ 2 * y = q * (q * y) by ring, hfe' _ (mul_ne_zero hq0 hy), hfe' y hy, neg_neg]
  have hconst : ∀ y : ℂ, y ≠ 0 → F y = F 1 := fun y hy ↦
    eq_of_mul_periodic (pow_ne_zero 2 hq0) (QSeries.Analytic.norm_sq_lt_one hq) hF hper hy
  have hF1 : F 1 = 0 := by
    have h1 := hfe' 1 one_ne_zero
    rw [hconst (q * 1) (by simpa using hq0)] at h1
    linear_combination h1 / 2
  have hFx := (hconst x hx0).trans hF1
  simp only [hFdef] at hFx
  rw [n77_ad1_GJ_eq hq0 hq hx0 hx, n77_ad1_ALJ_eq hq0 hq hx0 hx] at hFx
  have hj := jTheta_ne_zero hq0 hq hx0 hx
  have : (n77_ad1_g21 x q - c * n77_ad1_AL x q) * (jTheta q x * jTheta q x) = 0 := by
    linear_combination hFx
  rcases mul_eq_zero.mp this with h | h
  · linear_combination h
  · exact absurd h (mul_ne_zero hj hj)

/-! ### Lemma P409 (2) -/

/-- The census hit `𝒞₁(q) = Σ_n q^{n(n−1)/2}(−q; q)_n²/(−q³; q³)_n`. -/
def n77_ad1_C1 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ n.choose 2 * (-q; q)_n ^ 2 / (-q ^ 3; q ^ 3)_n

/-- The census hit `𝒞₂(q) = Σ_n q^{n(n−1)/2}(q²; q²)_n/(q³; q³)_n`. -/
def n77_ad1_C2 (q : ℂ) : ℂ := ∑' n : ℕ, q ^ n.choose 2 * (q ^ 2; q ^ 2)_n / (q ^ 3; q ^ 3)_n

lemma n77_ad1_omega_facts {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) :
    ω ≠ 0 ∧ ω ^ 3 = 1 ∧ ω⁻¹ = ω ^ 2 ∧ ‖ω‖ = 1 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have h0 : ω ≠ 0 := fun h ↦ by simp [h] at h3
  refine ⟨h0, h3, ?_, ?_⟩
  · exact (eq_inv_of_mul_eq_one_right (by linear_combination h3 : ω * ω ^ 2 = 1)).symm
  · have := congrArg norm h3
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this

/-- `±ω ∉ q^ℤ` for `0 < |q| < 1`. -/
lemma n77_ad1_omega_notin {ω q : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (s : ℂ) (hs : s = 1 ∨ s = -1) : ∀ k : ℤ, s * ω ≠ q ^ k := by
  obtain ⟨-, -, -, hn⟩ := n77_ad1_omega_facts hω
  intro k h
  have hn' : ‖q ^ k‖ = 1 := by
    rw [← h, norm_mul, hn]; rcases hs with rfl | rfl <;> simp
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [norm_zpow] at hn'
    have : 1 < ‖q‖ ^ k := one_lt_zpow_of_neg₀ (norm_pos_iff.mpr hq0) hq hk
    linarith
  · rw [zpow_zero] at h
    rcases hs with rfl | rfl
    · rw [one_mul] at h; rw [h] at hω; norm_num at hω
    · have : ω = -1 := by linear_combination -h
      rw [this] at hω; norm_num at hω
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [zpow_natCast, norm_pow] at hn'
    have : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

lemma n77_ad1_prod_cube {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (y : ℂ) :
    (1 - ω * y) * (1 - ω ^ 2 * y) = (1 - y ^ 3) / (1 - y) ∨ y = 1 := by
  rcases eq_or_ne y 1 with h | h
  · exact Or.inr h
  · left
    have h1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    rw [eq_div_iff h1]
    linear_combination (1 - y) * (-y) * hω + (1 - y) * y ^ 2 * h3

/-- `(ωa; Q)_n(ω²a; Q)_n(a; Q)_n = (a³; Q³)_n`. -/
lemma n77_ad1_poch_cube {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (a Q : ℂ) (n : ℕ) :
    (ω * a; Q)_n * (ω ^ 2 * a; Q)_n * (a; Q)_n = (a ^ 3; Q ^ 3)_n := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ← ih]
    have e : (1 - ω * a * Q ^ n) * (1 - ω ^ 2 * a * Q ^ n) * (1 - a * Q ^ n) =
        1 - a ^ 3 * (Q ^ 3) ^ n := by
      rw [← pow_mul, mul_comm 3 n, pow_mul]
      linear_combination (1 - a * Q ^ n) * (-(a * Q ^ n)) * hω +
        (1 - a * Q ^ n) * (a * Q ^ n) ^ 2 * h3
    linear_combination ((ω * a; Q)_n * (ω ^ 2 * a; Q)_n * (a; Q)_n) * e

/-- `(−ωa; Q)_n(−ω²a; Q)_n(−a; Q)_n = (−a³; Q³)_n`. -/
lemma n77_ad1_poch_cube_neg {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (a Q : ℂ) (n : ℕ) :
    (-ω * a; Q)_n * (-ω ^ 2 * a; Q)_n * (-a; Q)_n = (-a ^ 3; Q ^ 3)_n := by
  have h := n77_ad1_poch_cube hω (-a) Q n
  rw [show ω * -a = -ω * a by ring, show ω ^ 2 * -a = -ω ^ 2 * a by ring,
    show (-a) ^ 3 = -a ^ 3 by ring] at h
  exact h

lemma n77_ad1_poch_cube_inf {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (a : ℂ) {Q : ℂ} (hQ : ‖Q‖ < 1) :
    (ω * a; Q)_∞ * (ω ^ 2 * a; Q)_∞ * (a; Q)_∞ = (a ^ 3; Q ^ 3)_∞ := by
  have hQ3 : ‖Q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hQ (by norm_num)
  have h1 := ((tendsto_qPochhammer_qPochhammerInf (ω * a) hQ).mul
    (tendsto_qPochhammer_qPochhammerInf (ω ^ 2 * a) hQ)).mul
    (tendsto_qPochhammer_qPochhammerInf a hQ)
  exact tendsto_nhds_unique (h1.congr fun n ↦ n77_ad1_poch_cube hω a Q n)
    (tendsto_qPochhammer_qPochhammerInf _ hQ3)

lemma n77_ad1_zpow_tri2 (q : ℂ) (n : ℤ) : q ^ (n ^ 2 + n) = (q ^ 2) ^ zTri n := by
  have h1 := zTri_mul_two n
  rw [← zpow_natCast q 2, ← zpow_mul]
  congr 1; push_cast; linear_combination -h1

/-- `H(x; q) + H(−x; q) = 2 + 2(−q; q)_∞/(q; q)_∞ · (q²; q²)_∞²/((x²q²; q²)_∞(q²/x²; q²)_∞)`. -/
theorem n77_ad1_H_add_neg {x q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hx0 : x ≠ 0)
    (hx : ∀ k : ℤ, x ≠ q ^ k) (hxm : ∀ k : ℤ, -x ≠ q ^ k) :
    n77_ad1_H x q + n77_ad1_H (-x) q = 2 + 2 * ((-q; q)_∞ / (q; q)_∞) *
      ((q ^ 2; q ^ 2)_∞ ^ 2 / ((x ^ 2 * q ^ 2; q ^ 2)_∞ * (q ^ 2 / x ^ 2; q ^ 2)_∞)) := by
  have hq2 := QSeries.Analytic.norm_sq_lt_one hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hx2 : ∀ k : ℤ, x ^ 2 ≠ (q ^ 2) ^ k := fun k h ↦ by
    have e : (q ^ 2) ^ k = (q ^ k) ^ 2 := by
      rw [← zpow_natCast q 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have : (x - q ^ k) * (x + q ^ k) = 0 := by
      rw [e] at h
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hx k (by linear_combination h1)
    · exact hxm k (by linear_combination -h1)
  have hK := hasSum_inv_jTheta hq20 hq2 (pow_ne_zero 2 hx0) hx2
  have e1 := n77_ad1_H_eq_in hq0 hq hx0 hx
  have e2 := n77_ad1_H_eq_in hq0 hq (neg_ne_zero.mpr hx0) hxm
  obtain ⟨a1, p1⟩ := n77_ad1_lemmaP409_one hq0 hq hx0 hx
  obtain ⟨a2, p2⟩ := n77_ad1_lemmaP409_one hq0 hq (neg_ne_zero.mpr hx0) hxm
  have hsum : HasSum (fun n ↦ n77_ad1_ALt x q n + n77_ad1_ALt (-x) q n)
      (2 * ((q ^ 2; q ^ 2)_∞ ^ 3 / jTheta (q ^ 2) (x ^ 2))) := by
    refine (hK.mul_left 2).congr_fun fun n ↦ ?_
    have h1 : 1 - x * q ^ n ≠ 0 := fun h ↦ hx (-n) (by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h))
    have h2 : 1 - -x * q ^ n ≠ 0 := fun h ↦ hxm (-n) (by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (by linear_combination -h))
    have e' : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
      rw [← zpow_natCast q 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    have e : x ^ 2 * (q ^ 2) ^ n = (x * q ^ n) ^ 2 := by rw [e', mul_pow]
    have h2' : 1 + x * q ^ n ≠ 0 := fun h ↦ h2 (by linear_combination h)
    rw [n77_ad1_ALt, n77_ad1_ALt, e, n77_ad1_zpow_tri2 q,
      show -x * q ^ n = -(x * q ^ n) by ring]
    generalize x * q ^ n = a at h1 h2' ⊢
    have h3 : 1 - a ^ 2 ≠ 0 := by
      rw [show 1 - a ^ 2 = (1 - a) * (1 + a) by ring]
      exact mul_ne_zero h1 h2'
    rw [show (1 : ℂ) - -a = 1 + a by ring, div_add_div _ _ h1 h2', mul_div_assoc',
      div_eq_div_iff (mul_ne_zero h1 h2') h3]
    ring
  have hAL : n77_ad1_AL x q + n77_ad1_AL (-x) q =
      2 * ((q ^ 2; q ^ 2)_∞ ^ 3 / jTheta (q ^ 2) (x ^ 2)) := (a1.add a2).unique hsum
  have hx1 : 1 - x ^ 2 ≠ 0 := fun h ↦ hx2 0 (by rw [zpow_zero]; linear_combination -h)
  have hJ : (q ^ 2; q ^ 2)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq2
  have hj := jTheta_ne_zero hq20 hq2 (pow_ne_zero 2 hx0) hx2
  have hjs : jTheta (q ^ 2) (x ^ 2) = (1 - x ^ 2) *
      ((x ^ 2 * q ^ 2; q ^ 2)_∞ * (q ^ 2 / x ^ 2; q ^ 2)_∞ * (q ^ 2; q ^ 2)_∞) := by
    rw [jTheta, qPochhammerInf_eq_one_sub_mul _ hq2]; ring
  have hD : (x ^ 2 * q ^ 2; q ^ 2)_∞ * (q ^ 2 / x ^ 2; q ^ 2)_∞ ≠ 0 := by
    intro h; apply hj; rw [hjs, h]; ring
  rw [e1, e2, p1, p2]
  rw [hjs] at hAL
  have key : (1 - x ^ 2) * (n77_ad1_AL x q + n77_ad1_AL (-x) q) =
      2 * ((q ^ 2; q ^ 2)_∞ ^ 2 / ((x ^ 2 * q ^ 2; q ^ 2)_∞ * (q ^ 2 / x ^ 2; q ^ 2)_∞)) := by
    rw [hAL]; field_simp
  linear_combination ((-q; q)_∞ / (q; q)_∞) * key

/-- **v288 Lemma P409 (2)**: for `x ≠ 0`, `x ∉ ±q^ℤ`,
`H(x; q) + H(−x; q) = 2 + 2(−q; q)_∞/(q; q)_∞ · (q²; q²)_∞²/((x²q²; q²)_∞(q²/x²; q²)_∞)`, and for a
primitive cube root of unity `ω`, `𝒞₁(q) + 𝒞₂(q) = 2 + 2(−q; q)_∞(q²; q²)_∞³/((q; q)_∞(q⁶; q⁶)_∞)`,
where `𝒞₁ = H(−ω; ·)`, `𝒞₂ = H(ω; ·)` are given by their series of `formulas.md` §7.
Scope: `0 < |q| < 1`; `ω` is any root of `ω² + ω + 1 = 0`.
[formalises: v288 Lemma P409 (2)] -/
theorem n77_ad1_lemmaP409_two {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∀ x : ℂ, x ≠ 0 → (∀ k : ℤ, x ≠ q ^ k) → (∀ k : ℤ, -x ≠ q ^ k) →
      n77_ad1_H x q + n77_ad1_H (-x) q = 2 + 2 * ((-q; q)_∞ / (q; q)_∞) *
        ((q ^ 2; q ^ 2)_∞ ^ 2 / ((x ^ 2 * q ^ 2; q ^ 2)_∞ * (q ^ 2 / x ^ 2; q ^ 2)_∞))) ∧
    ∀ ω : ℂ, ω ^ 2 + ω + 1 = 0 →
      n77_ad1_H (-ω) q = n77_ad1_C1 q ∧ n77_ad1_H ω q = n77_ad1_C2 q ∧
      n77_ad1_C1 q + n77_ad1_C2 q =
        2 + 2 * ((-q; q)_∞ * (q ^ 2; q ^ 2)_∞ ^ 3 / ((q; q)_∞ * (q ^ 6; q ^ 6)_∞)) := by
  refine ⟨fun x hx0 hx hxm ↦ n77_ad1_H_add_neg hq0 hq hx0 hx hxm, fun ω hω ↦ ?_⟩
  obtain ⟨hω0, hω3, hωi, -⟩ := n77_ad1_omega_facts hω
  have hq2 := QSeries.Analytic.norm_sq_lt_one hq
  have hpos : ∀ k : ℤ, ω ≠ q ^ k := fun k h ↦
    n77_ad1_omega_notin hω hq0 hq 1 (Or.inl rfl) k (by rw [one_mul]; exact h)
  have hneg : ∀ k : ℤ, -ω ≠ q ^ k := fun k h ↦
    n77_ad1_omega_notin hω hq0 hq (-1) (Or.inr rfl) k (by rw [neg_one_mul]; exact h)
  have hqn : ∀ n, (q; q)_n ≠ 0 := QSeries.Analytic.qPochhammer_self_ne_zero hq
  have hqm : ∀ n, (-q; q)_n ≠ 0 := QSeries.Analytic.RogersFineZero.poch_tau_ne hq
    (by rwa [norm_neg])
  obtain ⟨h1p, h2p, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 hω0 hpos
  obtain ⟨h1n, h2n, -, -, -, -, -⟩ := n77_ad1_poch_nes hq0 (neg_ne_zero.mpr hω0) hneg
  have ep : q / ω = ω ^ 2 * q := by rw [div_eq_mul_inv, hωi]; ring
  have en : q / -ω = -ω ^ 2 * q := by rw [div_neg, ep]; ring
  rw [ep] at h2p
  rw [en] at h2n
  have eC1 : n77_ad1_H (-ω) q = n77_ad1_C1 q := by
    refine tsum_congr fun n ↦ ?_
    have hc := n77_ad1_poch_cube_neg hω q q n
    have := h1n n; have := h2n n; have := hqm n
    rw [n77_ad1_Ht, en, ← hc]
    field_simp
  have eC2 : n77_ad1_H ω q = n77_ad1_C2 q := by
    refine tsum_congr fun n ↦ ?_
    have hc := n77_ad1_poch_cube hω q q n
    have hm := qPochhammer_mul_neg q q n
    have := h1p n; have := h2p n; have := hqn n
    rw [n77_ad1_Ht, ep, ← hc, ← hm]
    field_simp
  refine ⟨eC1, eC2, ?_⟩
  have h := n77_ad1_H_add_neg hq0 hq hω0 hpos hneg
  have hc := n77_ad1_poch_cube_inf hω (q ^ 2) hq2
  have hJ1 : (q; q)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hJ6 : (q ^ 6; q ^ 6)_∞ ≠ 0 := QSeries.Analytic.qPochhammerInf_self_ne_zero hq6
  have e1 : q ^ 2 / ω ^ 2 = ω * q ^ 2 := by
    rw [div_eq_mul_inv, ← inv_pow, hωi]; linear_combination q ^ 2 * ω * hω3
  rw [e1] at h
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at hc
  rw [← hc] at hJ6 ⊢
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.mp hJ6
  obtain ⟨hA1, hA2⟩ := mul_ne_zero_iff.mp hA
  rw [← eC1, ← eC2, add_comm, h]
  field_simp

end MockTheta.N77
