module

public import MockTheta.N74AT160B
import Mathlib.Tactic

/-!
# v166 Lemma P159 (ii), analytic form: `π_k` for `k ≤ 0`

For complex `q` with `|q| < 1`, `G(z) = Σ_m z^m q^{m(m−1)/2}/(−q)_m` (`n55d_G`) and
`L(y) = 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}y^j` (`n74_a_L`):

* `n74_a_L_feq`: `(1 + 1/y)L(y) + L(yq) = 2`;
* `n74_a_pi_one`: `π = G(−q) = 1 − Σ_{n≥0}(−1)^n q^{n+1}(−q)_n`;
* `n74_a_P159ii`: `π_{−m} = G(−q^{−m}) = L(q^{m+1})` for all `m ≥ 0`.

These are the analytic counterparts of `MockTheta.RK.rk_P159_ii_a`, `rk_P159_ii_b` (which are
identities of formal Laurent series), used in the class `(1, −1, 2)` of v168 Theorem 160.
-/

@[expose] public section

open Finset Complex QSeries.Analytic Filter Topology

noncomputable section

namespace MockTheta.N74

open MockTheta.N55

variable {q : ℂ}

/-- `L(y) = 2Σ_{j≥0}(−1)^j(−q)_j y^{j+1}`. -/
def n74_a_L (q y : ℂ) : ℂ :=
  2 * ∑' j : ℕ, (-1) ^ j * qPochhammer (-q) q j * y ^ (j + 1)

lemma n74_a_norm_negPoch_le (hq : ‖q‖ < 1) (j : ℕ) :
    ‖qPochhammer (-q) q j‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) := by
  simpa using norm_qPochhammer_le (-q) hq j

lemma n74_a_summable_L (hq : ‖q‖ < 1) {y : ℂ} (hy : ‖y‖ < 1) :
    Summable (fun j : ℕ ↦ (-1) ^ j * qPochhammer (-q) q j * y ^ (j + 1)) := by
  refine Summable.of_norm_bounded
    (((summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left ‖y‖).mul_left
      (Real.exp (‖q‖ / (1 - ‖q‖)))) fun j ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, pow_succ']
  exact mul_le_mul_of_nonneg_right (n74_a_norm_negPoch_le hq j) (by positivity)

/-- `(1 + 1/y)L(y) + L(yq) = 2` for `0 < |y| < 1`. -/
lemma n74_a_L_feq (hq : ‖q‖ < 1) {y : ℂ} (hy0 : y ≠ 0) (hy : ‖y‖ < 1) :
    (1 + y⁻¹) * n74_a_L q y + n74_a_L q (y * q) = 2 := by
  have hyq : ‖y * q‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg y, norm_nonneg q]
  have s1 := n74_a_summable_L hq hy
  have s2 := n74_a_summable_L hq hyq
  -- `y⁻¹ L(y) = 2(1 + Σ_j (−1)^{j+1}(−q)_{j+1}y^{j+1})`
  have s3 : Summable (fun j : ℕ ↦ (-1) ^ (j + 1) * qPochhammer (-q) q (j + 1) * y ^ (j + 1)) := by
    have := ((summable_nat_add_iff 1).2 s1).mul_left y⁻¹
    refine this.congr fun j ↦ ?_
    field_simp; ring
  have h1 : y⁻¹ * n74_a_L q y =
      2 * (1 + ∑' j : ℕ, (-1) ^ (j + 1) * qPochhammer (-q) q (j + 1) * y ^ (j + 1)) := by
    rw [n74_a_L, s1.tsum_eq_zero_add]
    simp only [pow_zero, qPochhammer_zero, one_mul, zero_add, pow_one]
    rw [mul_left_comm, mul_add, inv_mul_cancel₀ hy0, ← tsum_mul_left]
    congr 2
    refine tsum_congr fun j ↦ ?_
    field_simp; ring
  -- `L(y) + L(yq) = 2Σ_j (−1)^j (−q)_{j+1} y^{j+1}`
  have h2 : n74_a_L q y + n74_a_L q (y * q) =
      2 * ∑' j : ℕ, (-1) ^ j * qPochhammer (-q) q (j + 1) * y ^ (j + 1) := by
    rw [n74_a_L, n74_a_L, ← mul_add, ← s1.tsum_add s2]
    congr 1
    refine tsum_congr fun j ↦ ?_
    rw [n74_a_negPoch_succ, mul_pow]; ring
  have s4 : Summable (fun j : ℕ ↦ (-1) ^ j * qPochhammer (-q) q (j + 1) * y ^ (j + 1)) := by
    have := s3.neg
    refine this.congr fun j ↦ ?_
    rw [pow_succ]; ring
  have h3 : ∑' j : ℕ, (-1) ^ (j + 1) * qPochhammer (-q) q (j + 1) * y ^ (j + 1) +
      ∑' j : ℕ, (-1) ^ j * qPochhammer (-q) q (j + 1) * y ^ (j + 1) = 0 := by
    rw [← s3.tsum_add s4]
    have : ∀ j : ℕ, (-1 : ℂ) ^ (j + 1) * qPochhammer (-q) q (j + 1) * y ^ (j + 1) +
        (-1) ^ j * qPochhammer (-q) q (j + 1) * y ^ (j + 1) = 0 := fun j ↦ by
      rw [pow_succ]; ring
    rw [tsum_congr this, tsum_zero]
  linear_combination h1 + h2 + 2 * h3

/-- `|G(z) − 1| ≤ |z|·e^{1/(1−|q|)}/(1 − |q|)` for `|z| ≤ 1`. -/
lemma n74_a_norm_G_sub_one (hq : ‖q‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖n55d_G q z - 1‖ ≤ ‖z‖ * (Real.exp (1 / (1 - ‖q‖)) / (1 - ‖q‖)) := by
  rw [n55d_G_eq hq, add_sub_cancel_left, norm_mul]
  refine mul_le_mul_of_nonneg_left ((n55d_norm_H_le hq z).trans ?_) (norm_nonneg _)
  have h1 : 0 < 1 - ‖q‖ := by linarith
  gcongr

/-- The partial sums: `π_1 = 2Σ_{n<K}(−1)^n(−q)_n + (−1)^K(−q)_K π_{K+1}`. -/
lemma n74_a_pi_iter (hq : ‖q‖ < 1) (K : ℕ) :
    n55d_G q (-q) = 2 * ∑ n ∈ range K, (-1) ^ n * qPochhammer (-q) q n +
      (-1) ^ K * qPochhammer (-q) q K * n55d_G q (-q ^ (K + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hf := n55d_G_feq hq (-q ^ (K + 1))
    rw [ih, sum_range_succ, n74_a_negPoch_succ]
    have e : -q ^ (K + 1) * q = -q ^ (K + 1 + 1) := by ring
    rw [e] at hf
    linear_combination (-1) ^ K * qPochhammer (-q) q K * hf

/-- The telescoping identity
`1 − Σ_{n<K}(−1)^n q^{n+1}(−q)_n = 2Σ_{n<K}(−1)^n(−q)_n + (−1)^K(−q)_K`. -/
lemma n74_a_S_iter (q : ℂ) (K : ℕ) :
    1 - ∑ n ∈ range K, (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n =
      2 * ∑ n ∈ range K, (-1) ^ n * qPochhammer (-q) q n + (-1) ^ K * qPochhammer (-q) q K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, n74_a_negPoch_succ, pow_succ (-1 : ℂ) K]
    linear_combination ih

/-- `π = G(−q) = 1 − Σ_{n≥0}(−1)^n q^{n+1}(−q)_n` (Lemma P159 (ii), first claim). -/
lemma n74_a_pi_one (hq : ‖q‖ < 1) :
    n55d_G q (-q) = 1 - ∑' n : ℕ, (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n := by
  have hs : Summable (fun n : ℕ ↦ (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n) := by
    refine (n74_a_summable_L hq hq).congr fun n ↦ ?_
    ring
  set S : ℕ → ℂ := fun K ↦ 1 - ∑ n ∈ range K, (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n
  have hS : Tendsto S atTop (𝓝 (1 - ∑' n : ℕ, (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n)) :=
    tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  have hdiff : ∀ K, n55d_G q (-q) - S K =
      (-1) ^ K * qPochhammer (-q) q K * (n55d_G q (-q ^ (K + 1)) - 1) := by
    intro K
    simp only [S]
    rw [n74_a_S_iter q K, n74_a_pi_iter hq K]
    ring
  set B := Real.exp (‖q‖ / (1 - ‖q‖)) * (Real.exp (1 / (1 - ‖q‖)) / (1 - ‖q‖))
  have hbd : ∀ K, ‖n55d_G q (-q) - S K‖ ≤ B * ‖q‖ ^ (K + 1) := by
    intro K
    have hz : ‖-q ^ (K + 1)‖ ≤ 1 := by
      rw [norm_neg, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
    rw [hdiff, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have h1 := n74_a_norm_negPoch_le hq K
    have h2 := n74_a_norm_G_sub_one hq hz
    rw [norm_neg, norm_pow] at h2
    calc ‖qPochhammer (-q) q K‖ * ‖n55d_G q (-q ^ (K + 1)) - 1‖
        ≤ Real.exp (‖q‖ / (1 - ‖q‖)) * (‖q‖ ^ (K + 1) *
            (Real.exp (1 / (1 - ‖q‖)) / (1 - ‖q‖))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = B * ‖q‖ ^ (K + 1) := by simp only [B]; ring
  have hS2 : Tendsto S atTop (𝓝 (n55d_G q (-q))) := by
    have h0 : Tendsto (fun K : ℕ ↦ B * ‖q‖ ^ (K + 1)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (B * ‖q‖)
      rw [mul_zero] at this
      refine this.congr fun K ↦ ?_
      ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) h0
    rw [norm_sub_rev]; exact hbd K
  exact tendsto_nhds_unique hS2 hS

/-- `π_0 = G(−1) = L(q)`. -/
lemma n74_a_pi_zero (hq : ‖q‖ < 1) : n55d_G q (-1) = n74_a_L q q := by
  have hf := n55d_G_feq hq (-1)
  have h1 := n74_a_pi_one hq
  rw [show (-1 : ℂ) * q = -q by ring] at hf
  rw [n74_a_L]
  have e : ∑' j : ℕ, (-1) ^ j * qPochhammer (-q) q j * q ^ (j + 1) =
      ∑' n : ℕ, (-1) ^ n * q ^ (n + 1) * qPochhammer (-q) q n :=
    tsum_congr fun j ↦ by ring
  rw [e]
  linear_combination hf - 2 * h1

/-- **Lemma P159 (ii)**, analytic: `π_{−m} = G(−q^{−m}) = 2Σ_{j≥1}(−1)^{j−1}(−q)_{j−1}q^{j(1+m)}`
for every `m ≥ 0`, `0 < |q| < 1`. -/
theorem n74_a_P159ii (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    n55d_G q (-(q ^ m)⁻¹) = n74_a_L q (q ^ (m + 1)) := by
  induction m with
  | zero => simpa using n74_a_pi_zero hq
  | succ m ih =>
    have hf := n55d_G_feq hq (-(q ^ (m + 1))⁻¹)
    have e : -(q ^ (m + 1))⁻¹ * q = -(q ^ m)⁻¹ := by
      rw [pow_succ]; field_simp
    rw [e, ih] at hf
    have hy0 : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hy : ‖q ^ (m + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    have hL := n74_a_L_feq hq hy0 hy
    rw [← pow_succ] at hL
    linear_combination hf - hL

end MockTheta.N74
