module

public import MockTheta.N77G9FinB
public import MockTheta.N77V7Hecke
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# The `y`-deformations `G₁(q, y)`, `G₃(q, y)` of `F₁`, `F₃`

For `0 < |q| < 1`, `|y| < 1`: `G₁(q, y) = Σ_r T_r W(y; r)` and `G₃(q, y) = Σ_r T³_r W₃(y; r)`
(`N77G9FinB`). Both are holomorphic in `y` on `|y| < 1` (`n77_g9_G1_diff`, `n77_g9_G3_diff`),
`G_j(q, 0) = F_j(q)` (`n77_g9_G1_zero`, `n77_g9_G3_zero`), and at `y = q^{N+1}` they are the finite
sums of the `y`-deformed terms (`n77_g9_G1_fin`, `n77_g9_G3_fin`).

The Hecke terms in closed form (`n77_g9_T1_eq`, `n77_g9_T3_eq`):
`T_r = (−1)^r q^{A(r)}(1 − q^{2r+1})(Σ_{i≤r}(−1)^i q^{−E₊(i)} + Σ_{i≤r}(−1)^i q^{−E₋(i)} − 1)`,
`T³_r = (−1)^r q^{A₃(n)}(1 + qⁿ)Σ_{i<n}(−1)^i(q^{−E₊(i)} − q^{−E₋(i+1)})`, `n = r + 1`.
-/

@[expose] public section

open Finset Filter Topology Complex Metric
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `G₁(q, y) = Σ_r T_r W(y; r)`. -/
def n77_g9_G1 (k ℓ : ℕ) (q y : ℂ) : ℂ := ∑' r, n77_g9_T1 k ℓ q r * n77_g9_W q y r

/-- `G₃(q, y) = Σ_r T³_r W₃(y; r)`. -/
def n77_g9_G3 (k ℓ : ℕ) (q y : ℂ) : ℂ := ∑' r, n77_g9_T3 k ℓ q r * n77_g9_W3 q y r

/-- The inner sum of `T_r`: `Σ_{i≤r}(−1)^i q^{−E₊(i)} + Σ_{i≤r}(−1)^i q^{−E₋(i)} − 1`. -/
def n77_g9_I1 (k ℓ : ℕ) (q : ℂ) (r : ℕ) : ℂ :=
  ∑ i ∈ range (r + 1), (-1) ^ i * (q ^ n77_v7_Ep k ℓ i)⁻¹ +
    ∑ i ∈ range (r + 1), (-1) ^ i * (q ^ n77_v7_Em k ℓ i)⁻¹ - 1

/-- The inner sum of `T³`: `Σ_{i<n}(−1)^i(q^{−E₊(i)} − q^{−E₋(i+1)})`. -/
def n77_g9_I3 (k ℓ : ℕ) (q : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range n, (-1) ^ i * ((q ^ n77_v7_Ep k ℓ i)⁻¹ - (q ^ n77_v7_Em k ℓ (i + 1))⁻¹)

lemma n77_g9_zpow_neg (q : ℂ) (e : ℕ) : q ^ (-(e : ℤ)) = (q ^ e)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

lemma n77_g9_inner1 {k ℓ : ℕ} (hℓ : ℓ ≤ k) (q : ℂ) (r : ℕ) :
    ∑ ν ∈ Icc (-(r : ℤ)) r, (-1 : ℂ) ^ ν * q ^ (-V105.eν k ℓ ν) = n77_g9_I1 k ℓ q r := by
  rw [n77_v7_Icc]
  have h0 : V105.eν k ℓ 0 = 0 := by
    have := n77_v7_eν_pos hℓ 0; simpa [n77_v7_Ep] using this
  simp only [n77_g9_I1, n77_v7_neg_one_zpow_nat, n77_v7_neg_one_zpow_neg, n77_v7_eν_pos hℓ,
    n77_v7_eν_neg, n77_g9_zpow_neg q, h0, neg_zero, zpow_zero, mul_one]

lemma n77_g9_inner3 {k ℓ : ℕ} (hℓ : ℓ ≤ k) (q : ℂ) (n : ℕ) :
    ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : ℂ) ^ ν * q ^ (-V105.eν k ℓ ν) = n77_g9_I3 k ℓ q n := by
  rw [n77_v7_Ico]
  have he : ∀ i : ℕ, -1 - (i : ℤ) = -((i + 1 : ℕ) : ℤ) := fun i ↦ by push_cast; ring
  simp only [he, n77_v7_neg_one_zpow_nat, n77_v7_neg_one_zpow_neg, n77_v7_eν_pos hℓ,
    n77_v7_eν_neg, n77_g9_zpow_neg q, n77_g9_I3]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ]; ring

lemma n77_g9_one_sub_ne {q : ℂ} (hq : ‖q‖ < 1) {j : ℕ} (hj : 0 < j) : (1 : ℂ) - q ^ j ≠ 0 := by
  intro h
  have h1 : q ^ j = 1 := by linear_combination -h
  have h2 := congrArg norm h1
  rw [norm_pow, norm_one] at h2
  exact (pow_lt_one₀ (norm_nonneg _) hq hj.ne').ne h2

/-- `T_r = (−1)^r q^{A(r)}(1 − q^{2r+1}) I₁(r)`. -/
lemma n77_g9_T1_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    n77_g9_T1 k ℓ q r =
      (-1) ^ r * q ^ n77_v7_A k r * (1 - q ^ (2 * r + 1)) * n77_g9_I1 k ℓ q r := by
  have hne := n77_g9_one_sub_ne hq one_pos
  rw [pow_one] at hne
  rw [n77_g9_T1, N75.n75_l_alpha, n77_g9_inner1 hℓ, n77_v7_A, pow_add]
  field_simp
  ring

/-- `T³_r = (−1)^r q^{A₃(r+1)}(1 + q^{r+1}) I₃(r + 1)`. -/
lemma n77_g9_T3_eq {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq : ‖q‖ < 1) (r : ℕ) :
    n77_g9_T3 k ℓ q r =
      (-1) ^ r * q ^ n77_v7_A3 k (r + 1) * (1 + q ^ (r + 1)) * n77_g9_I3 k ℓ q (r + 1) := by
  have hne := n77_g9_one_sub_ne hq (Nat.succ_pos r)
  have hexp : (r + 2).choose 2 + ((k + 1) * (r + 1) ^ 2 - (r + 1)) = n77_v7_A3 k (r + 1) := by
    have hm : r + 1 ≤ (k + 1) * (r + 1) ^ 2 := by nlinarith
    rw [n77_v7_A3, show r + 2 = (r + 1) + 1 by ring, n77_v7_choose_succ]
    omega
  have h2n : (1 : ℂ) - q ^ (2 * (r + 1)) = (1 - q ^ (r + 1)) * (1 + q ^ (r + 1)) := by
    rw [mul_comm 2, pow_mul]; ring
  rw [n77_g9_T3, N75.n75_l_alpha1, n77_g9_inner3 hℓ, ← hexp, pow_add, h2n]
  field_simp
  ring

/-! ## Crude bounds for fixed `q` -/

lemma n77_g9_Ep_mono (k ℓ : ℕ) : Monotone (n77_v7_Ep k ℓ) :=
  monotone_nat_of_le_succ fun i ↦ by rw [n77_v7_Ep_succ]; omega

lemma n77_g9_Em_mono (k ℓ : ℕ) : Monotone (n77_v7_Em k ℓ) :=
  monotone_nat_of_le_succ fun i ↦ by rw [n77_v7_Em_succ]; omega

lemma n77_g9_Em_le_Ep {k ℓ : ℕ} (hℓ : ℓ ≤ k) (i : ℕ) : n77_v7_Em k ℓ i ≤ n77_v7_Ep k ℓ i := by
  simp only [n77_v7_Em, n77_v7_Ep]
  have : ℓ ≤ 2 * k + 1 - ℓ := by omega
  nlinarith

/-- `‖q^A q^{−E}‖ ≤ ‖q‖^{B}` for `E + B ≤ A`. -/
lemma n77_g9_norm_pow_inv_le {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1) {A E B : ℕ} (h : E + B ≤ A) :
    ‖q ^ A * (q ^ E)⁻¹‖ ≤ ‖q‖ ^ B := by
  rw [← pow_sub₀ q hq0 (by omega), norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) hq (by omega)

lemma n77_g9_T1_bound {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    ‖n77_g9_T1 k ℓ q r‖ ≤ 2 * (2 * r + 3) * ‖q‖ ^ (r ^ 2) := by
  rw [n77_g9_T1_eq hℓ hq]
  have hA := n77_v7_A_Ep hℓ r
  have hP : ∀ i ∈ range (r + 1), n77_v7_Ep k ℓ i + r ^ 2 ≤ n77_v7_A k r := fun i hi ↦ by
    have := n77_g9_Ep_mono k ℓ (Nat.lt_succ_iff.mp (mem_range.mp hi)); omega
  have hM : ∀ i ∈ range (r + 1), n77_v7_Em k ℓ i + r ^ 2 ≤ n77_v7_A k r := fun i hi ↦ by
    have := hP i hi; have := n77_g9_Em_le_Ep hℓ i; omega
  have hI : ‖q ^ n77_v7_A k r * n77_g9_I1 k ℓ q r‖ ≤ (2 * r + 3) * ‖q‖ ^ (r ^ 2) := by
    rw [n77_g9_I1, mul_sub, mul_add, mul_sum, mul_sum, mul_one]
    have h1 : ‖∑ i ∈ range (r + 1), q ^ n77_v7_A k r * ((-1) ^ i * (q ^ n77_v7_Ep k ℓ i)⁻¹)‖ ≤
        (r + 1) * ‖q‖ ^ (r ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ ↦ ‖q‖ ^ (r ^ 2)) fun i hi ↦ ?_).trans
        (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl)
      rw [mul_left_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact n77_g9_norm_pow_inv_le hq0 hq.le (by have := hP i hi; omega)
    have h2 : ‖∑ i ∈ range (r + 1), q ^ n77_v7_A k r * ((-1) ^ i * (q ^ n77_v7_Em k ℓ i)⁻¹)‖ ≤
        (r + 1) * ‖q‖ ^ (r ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum (g := fun _ ↦ ‖q‖ ^ (r ^ 2)) fun i hi ↦ ?_).trans
        (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl)
      rw [mul_left_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact n77_g9_norm_pow_inv_le hq0 hq.le (by have := hM i hi; omega)
    have h3 : ‖q ^ n77_v7_A k r‖ ≤ ‖q‖ ^ (r ^ 2) := by
      rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ ‖_‖ + ‖_‖ + ‖_‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by linarith
  have h12 : ‖(1 : ℂ) - q ^ (2 * r + 1)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := 2 * r + 1)]
  calc ‖(-1) ^ r * q ^ n77_v7_A k r * (1 - q ^ (2 * r + 1)) * n77_g9_I1 k ℓ q r‖
      = ‖(1 : ℂ) - q ^ (2 * r + 1)‖ * ‖q ^ n77_v7_A k r * n77_g9_I1 k ℓ q r‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]; ring
    _ ≤ 2 * ((2 * r + 3) * ‖q‖ ^ (r ^ 2)) := by gcongr
    _ = _ := by ring

lemma n77_g9_T3_bound {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    ‖n77_g9_T3 k ℓ q r‖ ≤ 4 * (r + 1) * ‖q‖ ^ ((r + 1) ^ 2) := by
  rw [n77_g9_T3_eq hℓ hq]
  have hA := n77_v7_A3_Em hℓ (r + 1)
  have hM : ∀ i ∈ range (r + 1), n77_v7_Em k ℓ (i + 1) + (r + 1) ^ 2 ≤ n77_v7_A3 k (r + 1) :=
    fun i hi ↦ by
      have := n77_g9_Em_mono k ℓ (show i + 1 ≤ r + 1 from
        Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      omega
  have hP : ∀ i ∈ range (r + 1), n77_v7_Ep k ℓ i + (r + 1) ^ 2 ≤ n77_v7_A3 k (r + 1) :=
    fun i hi ↦ by have := hM i hi; have := n77_v7_Em_succ_Ep hℓ i; omega
  have hI : ‖q ^ n77_v7_A3 k (r + 1) * n77_g9_I3 k ℓ q (r + 1)‖ ≤
      (2 * (r + 1)) * ‖q‖ ^ ((r + 1) ^ 2) := by
    rw [n77_g9_I3, mul_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (g := fun _ ↦ 2 * ‖q‖ ^ ((r + 1) ^ 2)) fun i hi ↦ ?_).trans
      (by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring_nf; rfl)
    rw [mul_left_comm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith [n77_g9_norm_pow_inv_le hq0 hq.le (hP i hi),
      n77_g9_norm_pow_inv_le hq0 hq.le (hM i hi)]
  have h12 : ‖(1 : ℂ) + q ^ (r + 1)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (norm_nonneg q) hq.le (n := r + 1)]
  calc ‖(-1) ^ r * q ^ n77_v7_A3 k (r + 1) * (1 + q ^ (r + 1)) * n77_g9_I3 k ℓ q (r + 1)‖
      = ‖(1 : ℂ) + q ^ (r + 1)‖ * ‖q ^ n77_v7_A3 k (r + 1) * n77_g9_I3 k ℓ q (r + 1)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow]; ring
    _ ≤ 2 * ((2 * (r + 1)) * ‖q‖ ^ ((r + 1) ^ 2)) := by gcongr
    _ = _ := by ring

/-- `1 − x ≥ exp(−x/(1 − a))` for `0 ≤ x ≤ a < 1`. -/
lemma n77_g9_one_sub_ge_exp {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a < 1) :
    Real.exp (-(x / (1 - a))) ≤ 1 - x := by
  have h1 : 0 < 1 - x := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have h2 : -(x / (1 - a)) ≤ 1 - (1 - x)⁻¹ := by
    have : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
    rw [this, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx (by linarith) (by linarith)
  calc Real.exp (-(x / (1 - a))) ≤ Real.exp (Real.log (1 - x)) :=
        Real.exp_le_exp.mpr (h2.trans hl)
    _ = 1 - x := Real.exp_log h1

/-- `‖(y; q)_n‖ ≥ exp(−a/((1 − a)(1 − ‖q‖)))` for `‖y‖ ≤ a < 1`, `‖q‖ < 1`. -/
lemma n77_g9_poch_ge {y q : ℂ} {a : ℝ} (hya : ‖y‖ ≤ a) (ha : a < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    Real.exp (-(a / ((1 - a) * (1 - ‖q‖)))) ≤ ‖(y; q)_n‖ := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans hya
  have hfac : ∀ i, Real.exp (-(a * ‖q‖ ^ i / (1 - a))) ≤ ‖1 - y * q ^ i‖ := fun i ↦ by
    have hqi : ‖q‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    have hx : ‖y * q ^ i‖ ≤ a * ‖q‖ ^ i := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right hya (by positivity)
    calc Real.exp (-(a * ‖q‖ ^ i / (1 - a))) ≤ Real.exp (-(‖y * q ^ i‖ / (1 - a))) := by
          gcongr
      _ ≤ 1 - ‖y * q ^ i‖ := n77_g9_one_sub_ge_exp (norm_nonneg _)
          (hx.trans (mul_le_of_le_one_right ha0 hqi)) ha
      _ ≤ ‖1 - y * q ^ i‖ := by
          have := norm_sub_norm_le (1 : ℂ) (y * q ^ i); rw [norm_one] at this; linarith
  rw [qPochhammer, norm_prod]
  calc Real.exp (-(a / ((1 - a) * (1 - ‖q‖))))
      ≤ Real.exp (∑ i ∈ range n, -(a * ‖q‖ ^ i / (1 - a))) := by
        rw [Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
        have h1q : 0 < 1 - ‖q‖ := by linarith
        have h1a : 0 < 1 - a := by linarith
        have hS : ∑ i ∈ range n, ‖q‖ ^ i ≤ (1 - ‖q‖)⁻¹ := by
          calc ∑ i ∈ range n, ‖q‖ ^ i = (∑ i ∈ range n, ‖q‖ ^ i) * (1 - ‖q‖) * (1 - ‖q‖)⁻¹ := by
                field_simp
            _ ≤ 1 * (1 - ‖q‖)⁻¹ := by
                gcongr; rw [geom_sum_mul_neg]; linarith [pow_nonneg (norm_nonneg q) n]
            _ = (1 - ‖q‖)⁻¹ := one_mul _
        calc ∑ i ∈ range n, a * ‖q‖ ^ i / (1 - a) = a / (1 - a) * ∑ i ∈ range n, ‖q‖ ^ i := by
              rw [mul_sum]; refine sum_congr rfl fun i _ ↦ ?_; ring
          _ ≤ a / (1 - a) * (1 - ‖q‖)⁻¹ := by gcongr
          _ = a / ((1 - a) * (1 - ‖q‖)) := by field_simp
    _ = ∏ i ∈ range n, Real.exp (-(a * ‖q‖ ^ i / (1 - a))) := Real.exp_sum _ _
    _ ≤ ∏ i ∈ range n, ‖1 - y * q ^ i‖ :=
        Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ hfac i

lemma n77_g9_sum_range_succ_id (r : ℕ) : ∑ i ∈ range r, (i + 1) = (r + 1).choose 2 := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ, ih, n77_v7_choose_succ (r + 1)]

/-- `‖∏_{i<r}(1 − y/q^{i+1})‖ ≤ 2^r/‖q‖^{r(r+1)/2}` for `‖y‖ ≤ 1`, `0 < ‖q‖ ≤ 1`. -/
lemma n77_g9_num_le {y q : ℂ} (hy : ‖y‖ ≤ 1) (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1) (r : ℕ) :
    ‖∏ i ∈ range r, (1 - y / q ^ (i + 1))‖ ≤ 2 ^ r / ‖q‖ ^ ((r + 1).choose 2) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  rw [norm_prod, ← n77_g9_sum_range_succ_id, ← prod_pow_eq_pow_sum,
    show (2 : ℝ) ^ r = ∏ _i ∈ range r, (2 : ℝ) by simp, ← prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [le_div_iff₀ (by positivity)]
  have h1 : ‖q‖ ^ (i + 1) ≤ 1 := pow_le_one₀ hq'.le hq
  calc ‖1 - y / q ^ (i + 1)‖ * ‖q‖ ^ (i + 1) = ‖q ^ (i + 1) - y‖ := by
        rw [← norm_pow, ← norm_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hq0), one_mul]
    _ ≤ ‖q ^ (i + 1)‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_pow]; linarith

lemma n77_g9_summable_aux {x : ℝ} (hx0 : 0 < x) (hx : x < 1) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 3) * 4 ^ r * x ^ (r.choose 2) := by
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun r ↦ by positivity) ?_
  have he : ∀ r : ℕ, ‖((r + 1 : ℕ) + 3 : ℝ) * 4 ^ (r + 1) * x ^ ((r + 1).choose 2)‖ /
      ‖((r : ℝ) + 3) * 4 ^ r * x ^ (r.choose 2)‖ = 4 * ((r + 4) / (r + 3)) * x ^ r := fun r ↦ by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      n77_v7_choose_succ, pow_add, pow_succ]
    push_cast
    field_simp
    ring
  simp_rw [he]
  have h1 : Tendsto (fun r : ℕ ↦ ((r : ℝ) + 4) / (r + 3)) atTop (𝓝 1) := by
    have : Tendsto (fun r : ℕ ↦ 1 + 1 / ((r : ℝ) + 3)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    refine (this.congr fun r ↦ ?_).trans (by simp)
    field_simp; ring
  simpa using ((h1.const_mul 4).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hx0.le hx))

/-- A summable bound for the terms of `G₁(q, ·)` on `‖y‖ ≤ a`. -/
lemma n77_g9_G1_term_le {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℝ}
    (hya : ‖y‖ ≤ a) (ha : a < 1) (r : ℕ) :
    ‖n77_g9_T1 k ℓ q r * n77_g9_W q y r‖ ≤
      4 * Real.exp (a / ((1 - a) * (1 - ‖q‖))) *
        (((r : ℝ) + 3) * 4 ^ r * ‖q‖ ^ (r.choose 2)) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hy1 : ‖y‖ ≤ 1 := hya.trans ha.le
  have hd := n77_g9_poch_ge hya ha hq (r + 1)
  have hdpos : 0 < ‖(y; q)_(r + 1)‖ := (Real.exp_pos _).trans_le hd
  rw [norm_mul, n77_g9_W, norm_div]
  have hsq : r ^ 2 = (r + 1).choose 2 + r.choose 2 := by
    have := n77_v7_sq r; rw [n77_v7_choose_succ]; nlinarith
  calc ‖n77_g9_T1 k ℓ q r‖ * (‖∏ i ∈ range r, (1 - y / q ^ (i + 1))‖ / ‖(y; q)_(r + 1)‖)
      ≤ (2 * (2 * r + 3) * ‖q‖ ^ (r ^ 2)) *
        ((2 ^ r / ‖q‖ ^ ((r + 1).choose 2)) / Real.exp (-(a / ((1 - a) * (1 - ‖q‖))))) := by
        gcongr
        · exact n77_g9_T1_bound hℓ hq0 hq r
        · exact n77_g9_num_le hy1 hq0 hq.le r
    _ = 2 * (2 * r + 3) * 2 ^ r * ‖q‖ ^ (r.choose 2) *
        Real.exp (a / ((1 - a) * (1 - ‖q‖))) := by
        rw [hsq, pow_add, Real.exp_neg]; field_simp
    _ ≤ _ := by
        have h4 : (2 : ℝ) ^ r ≤ 4 ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
        have hx : 0 ≤ ‖q‖ ^ r.choose 2 * Real.exp (a / ((1 - a) * (1 - ‖q‖))) := by positivity
        have hc : 2 * (2 * (r : ℝ) + 3) * 2 ^ r ≤ 4 * (r + 3) * 4 ^ r := by
          calc 2 * (2 * (r : ℝ) + 3) * 2 ^ r ≤ 4 * (r + 3) * 2 ^ r := by
                have : 2 * (2 * (r : ℝ) + 3) ≤ 4 * (r + 3) := by linarith
                exact mul_le_mul_of_nonneg_right this (by positivity)
            _ ≤ 4 * (r + 3) * 4 ^ r := by gcongr
        calc 2 * (2 * (r : ℝ) + 3) * 2 ^ r * ‖q‖ ^ r.choose 2 *
              Real.exp (a / ((1 - a) * (1 - ‖q‖)))
            = (2 * (2 * (r : ℝ) + 3) * 2 ^ r) *
              (‖q‖ ^ r.choose 2 * Real.exp (a / ((1 - a) * (1 - ‖q‖)))) := by ring
          _ ≤ (4 * (r + 3) * 4 ^ r) *
              (‖q‖ ^ r.choose 2 * Real.exp (a / ((1 - a) * (1 - ‖q‖)))) :=
            mul_le_mul_of_nonneg_right hc hx
          _ = _ := by ring

/-- A summable bound for the terms of `G₃(q, ·)` on `‖y‖ ≤ a`. -/
lemma n77_g9_G3_term_le {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q y : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℝ}
    (hya : ‖y‖ ≤ a) (ha : a < 1) (r : ℕ) :
    ‖n77_g9_T3 k ℓ q r * n77_g9_W3 q y r‖ ≤
      8 * Real.exp (a / ((1 - a) * (1 - ‖q‖))) *
        (((r : ℝ) + 3) * 4 ^ r * ‖q‖ ^ (r.choose 2)) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hy1 : ‖y‖ ≤ 1 := hya.trans ha.le
  have hd := n77_g9_poch_ge hya ha hq (r + 1)
  have hdpos : 0 < ‖(y; q)_(r + 1)‖ := (Real.exp_pos _).trans_le hd
  rw [norm_mul, n77_g9_W3, norm_div]
  have hsq : (r + 1) ^ 2 = (r + 2).choose 2 + (r + 1).choose 2 := by
    have := n77_v7_sq (r + 1); rw [show r + 2 = r + 1 + 1 by ring, n77_v7_choose_succ (r + 1)]
    nlinarith
  have hc : r.choose 2 ≤ (r + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ r)
  calc ‖n77_g9_T3 k ℓ q r‖ * (‖∏ i ∈ range (r + 1), (1 - y / q ^ (i + 1))‖ / ‖(y; q)_(r + 1)‖)
      ≤ (4 * (r + 1) * ‖q‖ ^ ((r + 1) ^ 2)) *
        ((2 ^ (r + 1) / ‖q‖ ^ ((r + 1 + 1).choose 2)) /
          Real.exp (-(a / ((1 - a) * (1 - ‖q‖))))) := by
        gcongr
        · exact n77_g9_T3_bound hℓ hq0 hq r
        · exact n77_g9_num_le hy1 hq0 hq.le (r + 1)
    _ = 8 * (r + 1) * 2 ^ r * ‖q‖ ^ ((r + 1).choose 2) *
        Real.exp (a / ((1 - a) * (1 - ‖q‖))) := by
        rw [show r + 1 + 1 = r + 2 by ring, hsq, pow_add, Real.exp_neg, pow_succ]; field_simp
        ring
    _ ≤ _ := by
        have h4 : (2 : ℝ) ^ r ≤ 4 ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
        have h5 : ‖q‖ ^ ((r + 1).choose 2) ≤ ‖q‖ ^ (r.choose 2) :=
          pow_le_pow_of_le_one hq'.le hq.le hc
        have he : 0 ≤ Real.exp (a / ((1 - a) * (1 - ‖q‖))) := (Real.exp_pos _).le
        have : (r : ℝ) + 1 ≤ r + 3 := by linarith
        have h6 : 0 ≤ ‖q‖ ^ ((r + 1).choose 2) := by positivity
        calc 8 * (r + 1) * 2 ^ r * ‖q‖ ^ ((r + 1).choose 2) *
              Real.exp (a / ((1 - a) * (1 - ‖q‖)))
            ≤ 8 * (r + 3) * 4 ^ r * ‖q‖ ^ (r.choose 2) *
              Real.exp (a / ((1 - a) * (1 - ‖q‖))) := by gcongr
          _ = _ := by ring

lemma n77_g9_W_diff {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    DifferentiableOn ℂ (fun y ↦ n77_g9_W q y r) (ball 0 1) := by
  refine DifferentiableOn.div (by fun_prop) ?_ fun y hy ↦ ?_
  · simp only [qPochhammer]; fun_prop
  · exact n77_g9_poch_ne (by simpa using hy) hq.le _

lemma n77_g9_W3_diff {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (r : ℕ) :
    DifferentiableOn ℂ (fun y ↦ n77_g9_W3 q y r) (ball 0 1) := by
  refine DifferentiableOn.div (by fun_prop) ?_ fun y hy ↦ ?_
  · simp only [qPochhammer]; fun_prop
  · exact n77_g9_poch_ne (by simpa using hy) hq.le _

/-- `G₁(q, ·)` is holomorphic on `‖y‖ < a` for every `a < 1`. -/
lemma n77_g9_G1_diff {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℝ}
    (ha : a < 1) : DifferentiableOn ℂ (n77_g9_G1 k ℓ q) (ball 0 a) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine differentiableOn_tsum_of_summable_norm
    ((n77_g9_summable_aux hq' hq).mul_left (4 * Real.exp (a / ((1 - a) * (1 - ‖q‖)))))
    (fun r ↦ ((n77_g9_W_diff hq0 hq r).const_mul _).mono (ball_subset_ball ha.le))
    isOpen_ball fun r y hy ↦ ?_
  exact n77_g9_G1_term_le hℓ hq0 hq (mem_ball_zero_iff.mp hy).le ha r

/-- `G₃(q, ·)` is holomorphic on `‖y‖ < a` for every `a < 1`. -/
lemma n77_g9_G3_diff {k ℓ : ℕ} (hℓ : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {a : ℝ}
    (ha : a < 1) : DifferentiableOn ℂ (n77_g9_G3 k ℓ q) (ball 0 a) := by
  have hq' : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  refine differentiableOn_tsum_of_summable_norm
    ((n77_g9_summable_aux hq' hq).mul_left (8 * Real.exp (a / ((1 - a) * (1 - ‖q‖)))))
    (fun r ↦ ((n77_g9_W3_diff hq0 hq r).const_mul _).mono (ball_subset_ball ha.le))
    isOpen_ball fun r y hy ↦ ?_
  exact n77_g9_G3_term_le hℓ hq0 hq (mem_ball_zero_iff.mp hy).le ha r

/-- `G₁(q, 0) = F₁(q)`. -/
lemma n77_g9_G1_zero {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_g9_G1 k ℓ q 0 = n77_xx_F1 k ℓ q := by
  rw [n77_g9_G1, n77_xx_F1, (n77_xx_F1_hecke k ℓ h1 h2 hq0 hq).tsum_eq, ← tsum_mul_left]
  simp [n77_g9_W_y0, n77_g9_T1]

/-- `G₃(q, 0) = F₃(q)`. -/
lemma n77_g9_G3_zero {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    n77_g9_G3 k ℓ q 0 = n77_xx_F3 k ℓ q := by
  rw [n77_g9_G3, n77_xx_F3, (n77_xx_F3_hecke k ℓ h1 h2 hq0 hq).tsum_eq]
  simp [n77_g9_W3_y0, n77_g9_T3]

/-- `G₁(q, q^{N+1}) = Σ_{n≤N} ∏_{i=1}^{n}(q^{N+1} − qⁱ)(q)_n H_n(k, ℓ; 0; q)`. -/
lemma n77_g9_G1_fin {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N : ℕ) :
    n77_g9_G1 k ℓ q (q ^ (N + 1)) = ∑ n ∈ range (N + 1), n77_g9_u1 k ℓ q (q ^ (N + 1)) n := by
  rw [n77_g9_fin1 k ℓ h1 h2 hq0 hq N, n77_g9_G1]
  exact tsum_eq_sum fun r hr ↦ by
    rw [n77_g9_W_zero hq0 (by simpa using hr), mul_zero]

/-- `G₃(q, q^{N+1}) = Σ_{n<N} ∏_{i=1}^{n+1}(q^{N+1} − qⁱ)(q)_n H_{n+1}(k, ℓ; 1; q)`. -/
lemma n77_g9_G3_fin {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N : ℕ) :
    n77_g9_G3 k ℓ q (q ^ (N + 1)) = ∑ n ∈ range N, n77_g9_u3 k ℓ q (q ^ (N + 1)) n := by
  rw [n77_g9_fin3 k ℓ h1 h2 hq0 hq N, n77_g9_G3]
  exact tsum_eq_sum fun r hr ↦ by
    rw [n77_g9_W3_zero hq0 (by simpa using hr), mul_zero]

end MockTheta.N77
