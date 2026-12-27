module

public import MockTheta.N21Defs
public import QSeries.Analytic.EulerExpansion
public import QSeries.Analytic.EulerSwap
public import QSeries.Analytic.PochPowerSeries
import Mathlib.Tactic

/-!
# v282 Lemma P392 (1), (2): the bilateral series `B₀(z; q)`, `𝓑(z; q)`

For `0 < |q| < 1` and `z ≠ 0`, with `(−q; q)_k` for all `k ∈ ℤ` (`n77_u1_P`):

* `n77_u1_f z q = f(z; q) = Σ_{k≥0} zᵏq^{k²}/(−q; q)_k`, `F(z; q) = n21_F q z`;
* `n77_u1_B0 z q = B₀(z; q) = Σ_{k∈ℤ} zᵏq^{k²}/(−q; q)_k`,
  `n77_u1_BB z q = 𝓑(z; q) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(−q; q)_n`;
* `n77_u1_lemmaP392_1`: absolute convergence, `B₀(z) = f(z) + (2q/z)F(q/z)`,
  `𝓑(z) = B₀(q/z)/(2z) = F(z) + f(q/z)/(2z)`;
* `n77_u1_lemmaP392_2`: the homogeneous `q`-difference equations of `B₀`, `𝓑` and the
  inhomogeneous one of `f`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N21 QSeries.Analytic

/-- `(−q; q)_k` for `k ∈ ℤ`: `∏_{j<k}(1 + q^{j+1})` for `k ≥ 0` and `1/∏_{l≤m}(1 + q^{−l})`
for `k = −(m + 1)`; it equals `(−q; q)_∞/(−q^{k+1}; q)_∞` (`n77_u1_P_mul_inf`). -/
def n77_u1_P (q : ℂ) : ℤ → ℂ
  | Int.ofNat n => (-q; q)_n
  | Int.negSucc m => (∏ l ∈ range (m + 1), (1 + q ^ (-(l : ℤ))))⁻¹

/-- `f(z; q) = Σ_{k≥0} zᵏq^{k²}/(−q; q)_k`. -/
def n77_u1_f (z q : ℂ) : ℂ := ∑' k : ℕ, z ^ k * q ^ (k ^ 2) / (-q; q)_k

/-- The term `zᵏq^{k²}/(−q; q)_k` of `B₀(z; q)`, `k ∈ ℤ`. -/
def n77_u1_bt (z q : ℂ) (k : ℤ) : ℂ := z ^ k * q ^ (k ^ 2) / n77_u1_P q k

/-- `B₀(z; q) = Σ_{k∈ℤ} zᵏq^{k²}/(−q; q)_k`. -/
def n77_u1_B0 (z q : ℂ) : ℂ := ∑' k : ℤ, n77_u1_bt z q k

/-- The term `zⁿq^{n(n+1)/2}(−q; q)_n` of `𝓑(z; q)`, `n ∈ ℤ`. -/
def n77_u1_Bt (z q : ℂ) (n : ℤ) : ℂ := z ^ n * q ^ (n * (n + 1) / 2) * n77_u1_P q n

/-- `𝓑(z; q) = Σ_{n∈ℤ} zⁿq^{n(n+1)/2}(−q; q)_n`. -/
def n77_u1_BB (z q : ℂ) : ℂ := ∑' n : ℤ, n77_u1_Bt z q n

variable {q z : ℂ}

lemma n77_u1_P_nat (q : ℂ) (n : ℕ) : n77_u1_P q n = (-q; q)_n := rfl

lemma n77_u1_negpoch (q : ℂ) (n : ℕ) : (-q; q)_n = ∏ i ∈ range n, (1 + q ^ (i + 1)) := by
  rw [qPochhammer]
  refine prod_congr rfl fun i _ ↦ ?_
  ring

lemma n77_u1_one_add_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : 1 + q ^ (n + 1) ≠ 0 := by
  intro h
  have h1 : q ^ (n + 1) = -1 := by linear_combination h
  have h2 := congrArg norm h1
  rw [norm_pow, norm_neg, norm_one] at h2
  have : ‖q‖ ^ (n + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
  linarith

lemma n77_u1_one_add_zpow_ne (_hq0 : q ≠ 0) (hq : ‖q‖ < 1) (l : ℕ) : 1 + q ^ (-(l : ℤ)) ≠ 0 := by
  intro h
  have h1 : q ^ (-(l : ℤ)) = -1 := by linear_combination h
  rw [zpow_neg, zpow_natCast] at h1
  have h2 : q ^ l = -1 := by
    have := congrArg (·⁻¹) h1
    simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_neg, norm_one] at h3
  rcases l with _ | l
  · norm_num at h2
  · have : ‖q‖ ^ (l + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by omega)
    linarith

lemma n77_u1_negpoch_ne (hq : ‖q‖ < 1) (n : ℕ) : (-q; q)_n ≠ 0 := by
  rw [n77_u1_negpoch, prod_ne_zero_iff]
  exact fun i _ ↦ n77_u1_one_add_ne hq i

lemma n77_u1_P_ne (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) : n77_u1_P q k ≠ 0 := by
  rcases k with n | m
  · exact n77_u1_negpoch_ne hq n
  · simp only [n77_u1_P, ne_eq, inv_eq_zero, prod_eq_zero_iff, mem_range, not_exists, not_and]
    exact fun l _ ↦ n77_u1_one_add_zpow_ne hq0 hq l

/-- `2·Σ_{i<n}(i + 1) = n(n + 1)`. -/
lemma n77_u1_two_sum (n : ℕ) : 2 * ∑ i ∈ range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

lemma n77_u1_tri (n : ℕ) : ∑ i ∈ range n, (i + 1) = n * (n + 1) / 2 := by
  have := n77_u1_two_sum n
  omega

/-- `1/(−q; q)_{−(n+1)} = 2q^{−n(n+1)/2}(−q; q)_n`. -/
lemma n77_u1_P_negSucc_inv (hq0 : q ≠ 0) (n : ℕ) :
    (n77_u1_P q (Int.negSucc n))⁻¹ * q ^ (n * (n + 1) / 2) = 2 * (-q; q)_n := by
  simp only [n77_u1_P, inv_inv]
  rw [prod_range_succ', n77_u1_negpoch, ← n77_u1_tri, ← prod_pow_eq_pow_sum]
  rw [show (1 + q ^ (-((0 : ℕ) : ℤ))) = (2 : ℂ) by norm_num, mul_comm _ (2 : ℂ), mul_assoc,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  rw [zpow_neg, zpow_natCast, add_mul, one_mul, inv_mul_cancel₀ (pow_ne_zero _ hq0)]
  ring

/-- `(−q; q)_k = (−q; q)_{k−1}(1 + q^k)` for every `k ∈ ℤ`. -/
lemma n77_u1_P_succ (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (k : ℤ) :
    n77_u1_P q (k + 1) = n77_u1_P q k * (1 + q ^ (k + 1)) := by
  rcases k with n | m
  · simp only [Int.ofNat_eq_natCast]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, n77_u1_P_nat, n77_u1_P_nat,
      zpow_natCast, n77_u1_negpoch, n77_u1_negpoch, prod_range_succ]
  · rcases m with _ | m
    · simp [n77_u1_P, qPochhammer]
    · have e : Int.negSucc (m + 1) + 1 = Int.negSucc m := by
        simp [Int.negSucc_eq]
      have e2 : (Int.negSucc m) = -(((m + 1 : ℕ)) : ℤ) := by
        simp [Int.negSucc_eq]
      rw [e]
      simp only [n77_u1_P]
      rw [prod_range_succ _ (m + 1), mul_inv, e2, mul_assoc,
        inv_mul_cancel₀ (n77_u1_one_add_zpow_ne hq0 hq _), mul_one]

/-! ### Summability -/

lemma n77_u1_choose_le_sq (k : ℕ) : k.choose 2 ≤ k ^ 2 := by
  rw [Nat.choose_two_right]
  calc k * (k - 1) / 2 ≤ k * (k - 1) := Nat.div_le_self _ _
    _ ≤ k * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = k ^ 2 := (sq k).symm

lemma n77_u1_choose_le_tri (k : ℕ) : k.choose 2 ≤ k * (k + 1) / 2 := by
  rw [Nat.choose_two_right]
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- `Σ_k ‖zᵏq^{k²}/(−q; q)_k‖ < ∞`. -/
lemma n77_u1_summable_f (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun k : ℕ ↦ ‖z ^ k * q ^ (k ^ 2) / (-q; q)_k‖ := by
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set C := Real.exp (ρ / ((1 - ρ) * (1 - ρ)))
  have hlow : ∀ k, C⁻¹ ≤ ‖(-q; q)_k‖ := fun k ↦ by
    have := pochPow_norm_ge (w := -q) (r := ρ) hq (by rw [norm_neg]) hq k
    rwa [Real.exp_neg] at this
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_pow_choose_two_mul_pow_of_nonneg hρ0 hq ‖z‖).mul_left C)
  have hP : 0 < ‖(-q; q)_k‖ := lt_of_lt_of_le (by positivity) (hlow k)
  rw [norm_div, norm_mul, norm_pow, norm_pow, div_le_iff₀ hP]
  have h1 : ρ ^ (k ^ 2) ≤ ρ ^ k.choose 2 :=
    pow_le_pow_of_le_one hρ0 hq.le (n77_u1_choose_le_sq k)
  have h2 : 1 ≤ C * ‖(-q; q)_k‖ := by
    have := mul_le_mul_of_nonneg_left (hlow k) (by positivity : 0 ≤ C)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  calc ‖z‖ ^ k * ρ ^ (k ^ 2) ≤ ‖z‖ ^ k * ρ ^ k.choose 2 * 1 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ ‖z‖ ^ k * ρ ^ k.choose 2 * (C * ‖(-q; q)_k‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * (ρ ^ k.choose 2 * ‖z‖ ^ k) * ‖(-q; q)_k‖ := by ring

/-- `Σ_n ‖q^{n(n+1)/2}wⁿ(−q; q)_n‖ < ∞`. -/
lemma n77_u1_summable_F (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun n : ℕ ↦ ‖q ^ (n * (n + 1) / 2) * w ^ n * (-q; q)_n‖ := by
  set ρ := ‖q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  set C := Real.exp (‖-q‖ / (1 - ρ))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_pow_choose_two_mul_pow_of_nonneg hρ0 hq ‖w‖).mul_left C)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ρ ^ (n * (n + 1) / 2) ≤ ρ ^ n.choose 2 :=
    pow_le_pow_of_le_one hρ0 hq.le (n77_u1_choose_le_tri n)
  have h2 : ‖(-q; q)_n‖ ≤ C := pochPow_norm_le hq n
  calc ρ ^ (n * (n + 1) / 2) * ‖w‖ ^ n * ‖(-q; q)_n‖
      ≤ ρ ^ n.choose 2 * ‖w‖ ^ n * C := by gcongr
    _ = C * (ρ ^ n.choose 2 * ‖w‖ ^ n) := by ring

lemma n77_u1_summable_F' (hq : ‖q‖ < 1) (w : ℂ) :
    Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) * w ^ n * (-q; q)_n :=
  (n77_u1_summable_F hq w).of_norm

/-! ### Part (1) -/

lemma n77_u1_bt_nat (z q : ℂ) (n : ℕ) :
    n77_u1_bt z q n = z ^ n * q ^ (n ^ 2) / (-q; q)_n := by
  rw [n77_u1_bt, n77_u1_P_nat, zpow_natCast,
    show ((n : ℤ) ^ 2) = ((n ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

lemma n77_u1_Bt_nat (z q : ℂ) (n : ℕ) :
    n77_u1_Bt z q n = q ^ (n * (n + 1) / 2) * z ^ n * (-q; q)_n := by
  simp only [n77_u1_Bt, n77_u1_P_nat, zpow_natCast]
  have e : ((n : ℤ) * ((n : ℤ) + 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; rfl
  rw [e, zpow_natCast]
  ring

/-- The negative terms of `B₀`: `z^{−(n+1)}q^{(n+1)²}/(−q; q)_{−(n+1)} =
(2q/z)·q^{n(n+1)/2}(q/z)ⁿ(−q; q)_n`. -/
lemma n77_u1_bt_neg (hq0 : q ≠ 0) (hz : z ≠ 0) (n : ℕ) :
    n77_u1_bt z q (-(n + 1 : ℤ)) =
      2 * q / z * (q ^ (n * (n + 1) / 2) * (q / z) ^ n * (-q; q)_n) := by
  have hP := n77_u1_P_negSucc_inv hq0 n
  have e : (-(n + 1 : ℤ)) = Int.negSucc n := by simp [Int.negSucc_eq]
  have hsq : ((Int.negSucc n) ^ 2 : ℤ) = (((n + 1) ^ 2 : ℕ) : ℤ) := by
    simp [Int.negSucc_eq]; ring
  have hT : (n + 1) ^ 2 = 1 + n + n * (n + 1) / 2 + n * (n + 1) / 2 := by
    have := n77_u1_two_sum n
    have := n77_u1_tri n
    nlinarith
  rw [e, n77_u1_bt, hsq, zpow_natCast, div_eq_mul_inv]
  have hz' : z ^ Int.negSucc n = (z ^ (n + 1))⁻¹ := zpow_negSucc z n
  rw [hz']
  have hqT : q ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  have key : (n77_u1_P q (Int.negSucc n))⁻¹ = 2 * (-q; q)_n / q ^ (n * (n + 1) / 2) := by
    rw [eq_div_iff hqT, hP]
  rw [key, hT, pow_add, pow_add, pow_add, div_pow]
  field_simp
  ring

/-- The negative terms of `𝓑`: `z^{−(n+1)}q^{n(n+1)/2}(−q; q)_{−(n+1)} =
(1/(2z))·(q/z)ⁿq^{n²}/(−q; q)_n`. -/
lemma n77_u1_Bt_neg (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (n : ℕ) :
    n77_u1_Bt z q (-(n + 1 : ℤ)) = 1 / (2 * z) * ((q / z) ^ n * q ^ (n ^ 2) / (-q; q)_n) := by
  have hP := n77_u1_P_negSucc_inv hq0 n
  have e : (-(n + 1 : ℤ)) = Int.negSucc n := by simp [Int.negSucc_eq]
  have hex : ((Int.negSucc n) * (Int.negSucc n + 1) / 2 : ℤ) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]
    simp only [Int.negSucc_eq]
    push_cast
    congr 1
    ring
  rw [e, n77_u1_Bt, hex, zpow_natCast, zpow_negSucc]
  have hqT : q ^ (n * (n + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
  have hne := n77_u1_negpoch_ne hq n
  have key : n77_u1_P q (Int.negSucc n) = q ^ (n * (n + 1) / 2) / (2 * (-q; q)_n) := by
    have hPn := n77_u1_P_ne hq0 hq (Int.negSucc n)
    rw [eq_div_iff (mul_ne_zero two_ne_zero hne), ← hP]
    field_simp
  have h2 : n ^ 2 + n = n * (n + 1) / 2 + n * (n + 1) / 2 := by
    have h4 := n77_u1_two_sum n
    have h5 := n77_u1_tri n
    have h3 : n * (n + 1) = n ^ 2 + n := by ring
    linarith
  have hpow : q ^ (n ^ 2) * q ^ n = q ^ (n * (n + 1) / 2) * q ^ (n * (n + 1) / 2) := by
    rw [← pow_add, ← pow_add, h2]
  rw [key, mul_assoc, mul_div_assoc', ← hpow, div_pow]
  field_simp
  ring

theorem n77_u1_hasSum_B0 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (n77_u1_bt z q) (n77_u1_f z q + 2 * q / z * n21_F q (q / z)) ∧
      Summable fun k : ℤ ↦ ‖n77_u1_bt z q k‖ := by
  have h1 : HasSum (fun n : ℕ ↦ n77_u1_bt z q n) (n77_u1_f z q) := by
    simp only [n77_u1_bt_nat]
    exact (n77_u1_summable_f hq z).of_norm.hasSum
  have h2 : HasSum (fun n : ℕ ↦ n77_u1_bt z q (-(n + 1 : ℤ))) (2 * q / z * n21_F q (q / z)) := by
    simp only [n77_u1_bt_neg hq0 hz]
    exact ((n77_u1_summable_F' hq (q / z)).hasSum).mul_left _
  refine ⟨h1.of_nat_of_neg_add_one h2, ?_⟩
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simp only [n77_u1_bt_nat]; exact n77_u1_summable_f hq z
  · simp only [n77_u1_bt_neg hq0 hz]
    exact ((n77_u1_summable_F hq (q / z)).mul_left ‖2 * q / z‖).congr fun n ↦ (norm_mul _ _).symm

theorem n77_u1_hasSum_BB (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (n77_u1_Bt z q) (n21_F q z + 1 / (2 * z) * n77_u1_f (q / z) q) ∧
      Summable fun k : ℤ ↦ ‖n77_u1_Bt z q k‖ := by
  have h1 : HasSum (fun n : ℕ ↦ n77_u1_Bt z q n) (n21_F q z) := by
    simp only [n77_u1_Bt_nat]
    exact (n77_u1_summable_F' hq z).hasSum
  have h2 : HasSum (fun n : ℕ ↦ n77_u1_Bt z q (-(n + 1 : ℤ)))
      (1 / (2 * z) * n77_u1_f (q / z) q) := by
    simp only [n77_u1_Bt_neg hq0 hq hz]
    exact ((n77_u1_summable_f hq (q / z)).of_norm.hasSum).mul_left _
  refine ⟨h1.of_nat_of_neg_add_one h2, ?_⟩
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · simp only [n77_u1_Bt_nat]; exact n77_u1_summable_F hq z
  · simp only [n77_u1_Bt_neg hq0 hq hz]
    exact ((n77_u1_summable_f hq (q / z)).mul_left ‖1 / (2 * z)‖).congr fun n ↦
      (norm_mul _ _).symm

lemma n77_u1_B0_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    n77_u1_B0 z q = n77_u1_f z q + 2 * q / z * n21_F q (q / z) :=
  (n77_u1_hasSum_B0 hq0 hq hz).1.tsum_eq

lemma n77_u1_BB_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    n77_u1_BB z q = n21_F q z + 1 / (2 * z) * n77_u1_f (q / z) q :=
  (n77_u1_hasSum_BB hq0 hq hz).1.tsum_eq

/-- **v282 Lemma P392 (1).** For `0 < |q| < 1` and `z ≠ 0` both bilateral series converge
absolutely, `B₀(z; q) = f(z; q) + (2q/z)F(q/z; q)` and
`𝓑(z; q) = B₀(q/z; q)/(2z) = F(z; q) + f(q/z; q)/(2z)`.

Scope: `B₀ = n77_u1_B0`, `𝓑 = n77_u1_BB`, `f = n77_u1_f`, `F(w; q) = n21_F q w`, with
`(−q; q)_k` for negative `k` as in `n77_u1_P`; `q ≠ 0` is assumed (at `q = 0` the negative terms
are not defined).
[formalises: v282 Lemma P392 (1)] -/
theorem n77_u1_lemmaP392_1 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (Summable fun k : ℤ ↦ ‖n77_u1_bt z q k‖) ∧ (Summable fun n : ℤ ↦ ‖n77_u1_Bt z q n‖) ∧
    n77_u1_B0 z q = n77_u1_f z q + 2 * q / z * n21_F q (q / z) ∧
    n77_u1_BB z q = 1 / (2 * z) * n77_u1_B0 (q / z) q ∧
    n77_u1_BB z q = n21_F q z + 1 / (2 * z) * n77_u1_f (q / z) q := by
  refine ⟨(n77_u1_hasSum_B0 hq0 hq hz).2, (n77_u1_hasSum_BB hq0 hq hz).2,
    n77_u1_B0_eq hq0 hq hz, ?_, n77_u1_BB_eq hq0 hq hz⟩
  rw [n77_u1_BB_eq hq0 hq hz, n77_u1_B0_eq hq0 hq (div_ne_zero hq0 hz)]
  rw [show q / (q / z) = z by field_simp]
  field_simp
  ring

/-! ### Part (2) -/

lemma n77_u1_zpow_two_mul (hq0 : q ≠ 0) (z : ℂ) (j : ℤ) :
    (q ^ 2 * z) ^ j = q ^ j * q ^ j * z ^ j := by
  rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
  congr 2
  push_cast; ring

lemma n77_u1_bt_shift (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (j : ℤ) :
    q * z * n77_u1_bt (q ^ 2 * z) q j = n77_u1_bt z q (j + 1) + n77_u1_bt (q * z) q (j + 1) := by
  have hPj := n77_u1_P_ne hq0 hq j
  have hP1 := n77_u1_P_ne hq0 hq (j + 1)
  rw [n77_u1_P_succ hq0 hq j] at hP1
  have h1 : 1 + q ^ (j + 1) ≠ 0 := right_ne_zero_of_mul hP1
  simp only [n77_u1_bt]
  rw [n77_u1_P_succ hq0 hq j, n77_u1_zpow_two_mul hq0, mul_zpow,
    show (j + 1) ^ 2 = j ^ 2 + j + j + 1 by ring, zpow_add_one₀ hq0, zpow_add₀ hq0,
    zpow_add₀ hq0, zpow_add_one₀ hz, zpow_add_one₀ hq0]
  rw [zpow_add_one₀ hq0, mul_comm] at h1
  field_simp

lemma n77_u1_tri_succ (n : ℤ) : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
  rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ two_ne_zero]

lemma n77_u1_Bt_shift (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) (n : ℤ) :
    q * z * n77_u1_Bt (q * z) q n + q ^ 2 * z * n77_u1_Bt (q ^ 2 * z) q n =
      n77_u1_Bt z q (n + 1) := by
  simp only [n77_u1_Bt]
  rw [n77_u1_P_succ hq0 hq n, n77_u1_zpow_two_mul hq0, mul_zpow, n77_u1_tri_succ,
    zpow_add₀ hq0, zpow_add_one₀ hq0]
  rw [zpow_add_one₀ hz]
  ring

lemma n77_u1_ft_shift (hq : ‖q‖ < 1) (z : ℂ) (j : ℕ) :
    z ^ (j + 1) * q ^ ((j + 1) ^ 2) / (-q; q)_(j + 1) +
        (q * z) ^ (j + 1) * q ^ ((j + 1) ^ 2) / (-q; q)_(j + 1) =
      q * z * ((q ^ 2 * z) ^ j * q ^ (j ^ 2) / (-q; q)_j) := by
  have h0 := n77_u1_negpoch_ne hq j
  have h1 := n77_u1_one_add_ne hq j
  rw [n77_u1_negpoch q (j + 1), prod_range_succ, ← n77_u1_negpoch]
  field_simp
  ring

/-- **v282 Lemma P392 (2).** For `0 < |q| < 1` and `z ≠ 0`:
`B₀(z) + B₀(qz) − qzB₀(q²z) = 0`, `𝓑(z) − qz𝓑(qz) − q²z𝓑(q²z) = 0`, and
`f(z) + f(qz) − qzf(q²z) = 2`.

Scope: as in `n77_u1_lemmaP392_1`; the inhomogeneous equation of `f` is stated for the same
`z`, `q`.
[formalises: v282 Lemma P392 (2)] -/
theorem n77_u1_lemmaP392_2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    n77_u1_B0 z q + n77_u1_B0 (q * z) q - q * z * n77_u1_B0 (q ^ 2 * z) q = 0 ∧
    n77_u1_BB z q - q * z * n77_u1_BB (q * z) q - q ^ 2 * z * n77_u1_BB (q ^ 2 * z) q = 0 ∧
    n77_u1_f z q + n77_u1_f (q * z) q - q * z * n77_u1_f (q ^ 2 * z) q = 2 := by
  have hqz : q * z ≠ 0 := mul_ne_zero hq0 hz
  have hq2z : q ^ 2 * z ≠ 0 := mul_ne_zero (pow_ne_zero 2 hq0) hz
  refine ⟨?_, ?_, ?_⟩
  · have s1 := (n77_u1_hasSum_B0 hq0 hq hz).1.summable
    have s2 := (n77_u1_hasSum_B0 hq0 hq hqz).1.summable
    have s1' : Summable fun x : ℤ ↦ n77_u1_bt z q (x + 1) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.2 s1
    have s2' : Summable fun x : ℤ ↦ n77_u1_bt (q * z) q (x + 1) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.2 s2
    have t1 : ∑' x : ℤ, n77_u1_bt z q (x + 1) = n77_u1_B0 z q :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (n77_u1_bt z q)
    have t2 : ∑' x : ℤ, n77_u1_bt (q * z) q (x + 1) = n77_u1_B0 (q * z) q :=
      (Equiv.addRight (1 : ℤ)).tsum_eq (n77_u1_bt (q * z) q)
    have e : q * z * n77_u1_B0 (q ^ 2 * z) q = n77_u1_B0 z q + n77_u1_B0 (q * z) q := by
      rw [n77_u1_B0, ← tsum_mul_left]
      simp_rw [n77_u1_bt_shift hq0 hq hz]
      rw [Summable.tsum_add s1' s2', t1, t2]
    rw [e]; ring
  · have s1 := (n77_u1_hasSum_BB hq0 hq hqz).1.summable
    have s2 := (n77_u1_hasSum_BB hq0 hq hq2z).1.summable
    have e : q * z * n77_u1_BB (q * z) q + q ^ 2 * z * n77_u1_BB (q ^ 2 * z) q =
        n77_u1_BB z q := by
      rw [n77_u1_BB, n77_u1_BB, ← tsum_mul_left, ← tsum_mul_left,
        ← Summable.tsum_add (s1.mul_left _) (s2.mul_left _)]
      simp_rw [n77_u1_Bt_shift hq0 hq hz]
      exact (Equiv.addRight (1 : ℤ)).tsum_eq (n77_u1_Bt z q)
    rw [← e]; ring
  · have s := fun w : ℂ ↦ (n77_u1_summable_f hq w).of_norm
    have e1 : n77_u1_f z q + n77_u1_f (q * z) q = 2 + q * z * n77_u1_f (q ^ 2 * z) q := by
      simp only [n77_u1_f]
      rw [← Summable.tsum_add (s z) (s (q * z)), (s z |>.add (s (q * z))).tsum_eq_zero_add,
        ← tsum_mul_left]
      congr 1
      · norm_num [qPochhammer]
      · exact tsum_congr fun j ↦ n77_u1_ft_shift hq z j
    rw [e1]; ring

end MockTheta.N77
