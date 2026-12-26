module

public import MockTheta.R187C
public import MockTheta.Clausen
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The remainder `R(ζ) = Σ_{k<M} Π_{j≤k} (−ζ^j/(1 + ζ^j))` at `ζ = e(−1/N)`, `N = 2M`

`R = Σ_{k<M}(−1)^kζ^{k(k+1)/2}/(−ζ; ζ)_k` is the remainder in
`QSeries.Identities.RootPochAlt.alt_sum_eq`. At `ζ = e(−1/N)`, `N = 2M`, the factors
`u_j = −ζ^j/(1 + ζ^j)` have `|u_j| = 1/(2cos(πj/N))`, which is `≤ 1/√2` for `j ≤ N/4`, and
`u_j = −½ + O(j/N)`; beyond `k = N/4` the terms are
`|Π_{j≤k}u_j| = Π_{l≤m} 2sin(πl/N)/√M ≤ (π/4)^m/√M` (`m = M − 1 − k`, by pairing `l` with
`m + 1 − l` and `sin a·sin b ≤ sin²((a + b)/2)`). Hence `R = 2/3 + O(N^{−1/2})`
(`n77_c9_R_bound`).
-/

@[expose] public section

open Finset Complex
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.RK MockTheta.V189

/-- `ζ = e(−1/(2M))`. -/
def n77_c9_z (M : ℕ) : ℂ := cexp (-(2 * π * I) / (2 * M))

/-- The factor `u_j = −ζ^j/(1 + ζ^j)`. -/
def n77_c9_u (M j : ℕ) : ℂ := -n77_c9_z M ^ j / (1 + n77_c9_z M ^ j)

/-- The term `t_k = Π_{j<k} u_{j+1}`. -/
def n77_c9_t (M k : ℕ) : ℂ := ∏ j ∈ range k, n77_c9_u M (j + 1)

/-- `R = Σ_{k<M} t_k`. -/
def n77_c9_R (M : ℕ) : ℂ := ∑ k ∈ range M, n77_c9_t M k

lemma n77_c9_z_pow (M j : ℕ) :
    n77_c9_z M ^ j = cexp (-(2 * ((π * j / (2 * M) : ℝ) : ℂ)) * I) := by
  rw [n77_c9_z, ← Complex.exp_nat_mul]
  congr 1
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp

lemma n77_c9_one_add (M j : ℕ) :
    1 + n77_c9_z M ^ j = cexp (-((π * j / (2 * M) : ℝ) : ℂ) * I) *
      ((2 * Real.cos (π * j / (2 * M)) : ℝ) : ℂ) := by
  rw [n77_c9_z_pow, rk_one_add_exp]

lemma n77_c9_norm_z_pow (M j : ℕ) : ‖n77_c9_z M ^ j‖ = 1 := by
  rw [n77_c9_z_pow, show -(2 * ((π * j / (2 * M) : ℝ) : ℂ)) * I =
    ((-(2 * (π * j / (2 * M))) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma n77_c9_cos_pos {M j : ℕ} (hj : j < M) : 0 < Real.cos (π * j / (2 * M)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  refine Real.cos_pos_of_mem_Ioo ⟨by
    have : 0 ≤ π * j / (2 * M) := by positivity
    linarith [Real.pi_pos], ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have : (j : ℝ) < M := by exact_mod_cast hj
  nlinarith [Real.pi_pos]

lemma n77_c9_norm_one_add {M j : ℕ} (hj : j < M) :
    ‖1 + n77_c9_z M ^ j‖ = 2 * Real.cos (π * j / (2 * M)) := by
  rw [n77_c9_one_add, norm_mul, show -((π * j / (2 * M) : ℝ) : ℂ) * I =
    ((-(π * j / (2 * M))) : ℝ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by linarith [n77_c9_cos_pos hj])]

lemma n77_c9_norm_u {M j : ℕ} (hj : j < M) :
    ‖n77_c9_u M j‖ = 1 / (2 * Real.cos (π * j / (2 * M))) := by
  rw [n77_c9_u, norm_div, norm_neg, n77_c9_norm_z_pow, n77_c9_norm_one_add hj]

/-- `2cos(πj/N) ≥ √2` for `2j ≤ M`. -/
lemma n77_c9_cos_ge {M j : ℕ} (hM : 0 < M) (hj : 2 * j ≤ M) :
    √2 ≤ 2 * Real.cos (π * j / (2 * M)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : π * j / (2 * M) ≤ π / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * j : ℝ) ≤ M := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_four] at h2
  linarith

lemma n77_c9_norm_u_le {M j : ℕ} (hM : 0 < M) (hj : 2 * j ≤ M) :
    ‖n77_c9_u M j‖ ≤ √2 / 2 := by
  have hjM : j < M := by omega
  rw [n77_c9_norm_u hjM]
  have h := n77_c9_cos_ge hM hj
  have hs : (0 : ℝ) < √2 := by positivity
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- `|u_j + ½| ≤ πj/N` for `2j ≤ M`. -/
lemma n77_c9_norm_u_add {M j : ℕ} (hM : 0 < M) (hj : 2 * j ≤ M) :
    ‖n77_c9_u M j + 1 / 2‖ ≤ π * j / (2 * M) := by
  have hjM : j < M := by omega
  have hne : 1 + n77_c9_z M ^ j ≠ 0 := by
    intro h
    have := n77_c9_norm_one_add hjM
    rw [h, norm_zero] at this
    linarith [n77_c9_cos_pos hjM]
  have e : n77_c9_u M j + 1 / 2 = (1 - n77_c9_z M ^ j) / (2 * (1 + n77_c9_z M ^ j)) := by
    rw [n77_c9_u]; field_simp; ring
  rw [e, norm_div, norm_mul, n77_c9_norm_one_add hjM, Complex.norm_two]
  have hs : ‖1 - n77_c9_z M ^ j‖ ≤ 2 * (π * j / (2 * M)) := by
    rw [n77_c9_z_pow, show -(2 * ((π * j / (2 * M) : ℝ) : ℂ)) * I =
      ((-(2 * (π * j / (2 * M)))) : ℝ) * I by push_cast; ring, norm_one_sub_exp,
      show -(2 * (π * j / (2 * M))) / 2 = -(π * j / (2 * M)) by ring]
    have := Real.abs_sin_le_abs (x := -(π * j / (2 * M)))
    rw [abs_neg (π * j / (2 * M)), abs_of_nonneg (by positivity : (0 : ℝ) ≤ π * j / (2 * M))]
      at this
    linarith
  have hc := n77_c9_cos_ge hM hj
  have h2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hcp := n77_c9_cos_pos hjM
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ π * j / (2 * M) := by positivity
  nlinarith

/-- Difference of two products with factors bounded by `r` and differing by at most `δ`. -/
lemma n77_c9_prod_sub {a b : ℕ → ℂ} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (k : ℕ)
    (ha : ∀ j < k, ‖a j‖ ≤ r) (hb : ∀ j < k, ‖b j‖ ≤ r) (hd : ∀ j < k, ‖a j - b j‖ ≤ δ) :
    ‖∏ j ∈ range k, a j - ∏ j ∈ range k, b j‖ ≤ k * r ^ (k - 1) * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ]
    have hA : ‖∏ j ∈ range k, a j‖ ≤ r ^ k := by
      rw [norm_prod]
      calc (∏ j ∈ range k, ‖a j‖) ≤ ∏ _j ∈ range k, r :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ha j (by simp at hj; omega)
        _ = r ^ k := by simp
    have ih' := ih (fun j hj ↦ ha j (by omega)) (fun j hj ↦ hb j (by omega))
      (fun j hj ↦ hd j (by omega))
    have e : (∏ j ∈ range k, a j) * a k - (∏ j ∈ range k, b j) * b k =
        (∏ j ∈ range k, a j) * (a k - b k) +
          ((∏ j ∈ range k, a j) - ∏ j ∈ range k, b j) * b k := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hA (hd k (by omega)) (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul ih' (hb k (by omega)) (norm_nonneg _) (by positivity)
    have h3 : (k : ℝ) * r ^ (k - 1) * δ * r = k * r ^ k * δ := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]; ring
    rw [Nat.add_sub_cancel]
    push_cast
    nlinarith

/-- Region I: `|t_k − (−½)^k| ≤ k²(√2/2)^{k−1}·π/(2M)` for `2k ≤ M`. -/
lemma n77_c9_t_sub {M k : ℕ} (hM : 0 < M) (hk : 2 * k ≤ M) :
    ‖n77_c9_t M k - (-1 / 2 : ℂ) ^ k‖ ≤ k * (√2 / 2) ^ (k - 1) * (π * k / (2 * M)) := by
  rw [n77_c9_t, pow_eq_prod_const]
  refine n77_c9_prod_sub (by positivity) (by positivity) k
    (fun j hj ↦ n77_c9_norm_u_le hM (by omega)) (fun j _ ↦ ?_) (fun j hj ↦ ?_)
  · have : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]
    have : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · have h := n77_c9_norm_u_add hM (j := j + 1) (by omega)
    rw [show n77_c9_u M (j + 1) - -1 / 2 = n77_c9_u M (j + 1) + 1 / 2 by ring]
    refine h.trans ?_
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    gcongr
    exact_mod_cast (show j + 1 ≤ k by omega)

/-- `C(k) = Π_{j<k} 2cos(π(j + 1)/N)`, the modulus of `(−ζ; ζ)_k`. -/
def n77_c9_C (M k : ℕ) : ℝ := ∏ j ∈ range k, 2 * Real.cos (π * (j + 1 : ℕ) / (2 * M))

lemma n77_c9_C_pos {M k : ℕ} (hk : k < M) : 0 < n77_c9_C M k :=
  prod_pos fun j hj ↦ by
    simp only [mem_range] at hj
    linarith [n77_c9_cos_pos (M := M) (j := j + 1) (by omega)]

lemma n77_c9_norm_t {M k : ℕ} (hk : k < M) : ‖n77_c9_t M k‖ = 1 / n77_c9_C M k := by
  rw [n77_c9_t, norm_prod, n77_c9_C, one_div, ← prod_inv_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  simp only [mem_range] at hj
  rw [n77_c9_norm_u (by omega), one_div]

/-- `C(M − 1) = √M` (Lemma P183 (c)). -/
lemma n77_c9_C_top {M : ℕ} (hM : 0 < M) : n77_c9_C M (M - 1) = √M := by
  have h := congrArg norm (rk_P183c_value hM)
  rw [norm_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp] at h
  have hre : (2 * π * I * (-((M : ℂ) - 1) / 8)).re = 0 := by simp
  rw [hre, Real.exp_zero, mul_one] at h
  rw [← h, n77_c9_C]
  refine prod_congr rfl fun j hj ↦ ?_
  simp only [mem_range] at hj
  rw [show Complex.exp (-(2 * π * I) / (2 * M)) = n77_c9_z M from rfl,
    n77_c9_norm_one_add (by omega)]

/-- `sin a·sin b ≤ ((a + b)/2)²`. -/
lemma n77_c9_sin_mul_le (a b : ℝ) : Real.sin a * Real.sin b ≤ ((a + b) / 2) ^ 2 := by
  have e1 : Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have e2 : Real.cos (a + b) = 1 - 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at h
    linarith [Real.cos_sq_add_sin_sq ((a + b) / 2)]
  have h3 := Real.cos_le_one (a - b)
  have h4 := Real.sin_sq_le_sq (x := (a + b) / 2)
  rw [e1, e2]
  linarith

/-- Pairing: `Π_{i<m} 2sin(π(m − i)/N) ≤ (π(m + 1)/N)^m`. -/
lemma n77_c9_sin_prod_le (M m : ℕ) (hM : 0 < M) (hm : m < M) :
    ∏ i ∈ range m, 2 * Real.sin (π * (m - i : ℕ) / (2 * M)) ≤
      (π * (m + 1 : ℕ) / (2 * M)) ^ m := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set s : ℕ → ℝ := fun i ↦ 2 * Real.sin (π * (m - i : ℕ) / (2 * M)) with hs
  have hnn : ∀ i ∈ range m, 0 ≤ s i := fun i hi ↦ by
    simp only [mem_range] at hi
    refine mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ (by positivity)]
    have : ((m - i : ℕ) : ℝ) ≤ M := by exact_mod_cast (show m - i ≤ M by omega)
    nlinarith [Real.pi_pos]
  have hP0 : 0 ≤ ∏ i ∈ range m, s i := prod_nonneg hnn
  have hsq : (∏ i ∈ range m, s i) ^ 2 ≤ ((π * (m + 1 : ℕ) / (2 * M)) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, pow_eq_prod_const _ m, sq]
    nth_rewrite 2 [← prod_range_reflect]
    rw [← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i hi ↦ mul_nonneg (hnn i hi) (hnn _ ?_)) fun i hi ↦ ?_
    · simp only [mem_range] at hi ⊢; omega
    simp only [mem_range] at hi
    simp only [hs]
    have h := n77_c9_sin_mul_le (π * (m - i : ℕ) / (2 * M)) (π * (m - (m - 1 - i) : ℕ) / (2 * M))
    have e : π * (m - i : ℕ) / (2 * M) + π * (m - (m - 1 - i) : ℕ) / (2 * M) =
        π * (m + 1 : ℕ) / (2 * M) := by
      rw [Nat.cast_sub hi.le, show m - (m - 1 - i) = i + 1 by omega]
      push_cast; ring
    rw [e] at h
    nlinarith
  exact (pow_le_pow_iff_left₀ hP0 (by positivity) (by norm_num)).1 hsq

/-- Region II: `|t_k| ≤ (π/4)^{M−1−k}/√M` for `M < 2k`, `k < M`. -/
lemma n77_c9_t_upper {M k : ℕ} (hk : k < M) (h2 : M < 2 * k) :
    ‖n77_c9_t M k‖ ≤ (π / 4) ^ (M - 1 - k) / √M := by
  have hM : 0 < M := by omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set m := M - 1 - k with hm
  have hsplit : n77_c9_C M (M - 1) = n77_c9_C M k *
      ∏ i ∈ range m, 2 * Real.sin (π * (m - i : ℕ) / (2 * M)) := by
    rw [n77_c9_C, n77_c9_C, show M - 1 = k + m by omega, prod_range_add]
    congr 1
    refine prod_congr rfl fun i hi ↦ ?_
    simp only [mem_range] at hi
    rw [← Real.sin_pi_div_two_sub]
    congr 2
    rw [Nat.cast_sub hi.le, show (k + i + 1 : ℕ) = M - (m - i) by omega,
      Nat.cast_sub (by omega), Nat.cast_sub hi.le]
    field_simp
    ring
  have hS := n77_c9_sin_prod_le M m hM (by omega)
  have hb : π * (m + 1 : ℕ) / (2 * M) ≤ π / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 * (m + 1) : ℝ) ≤ M := by exact_mod_cast (show 2 * (m + 1) ≤ M by omega)
    push_cast
    nlinarith [Real.pi_pos]
  have hS2 : ∏ i ∈ range m, 2 * Real.sin (π * (m - i : ℕ) / (2 * M)) ≤ (π / 4) ^ m :=
    hS.trans (pow_le_pow_left₀ (by positivity) hb m)
  rw [n77_c9_norm_t hk, n77_c9_C_top hM] at *
  have hC := n77_c9_C_pos hk
  have hsq : (0 : ℝ) < √M := Real.sqrt_pos.2 hM'
  rw [div_le_div_iff₀ hC hsq, one_mul, hsplit]
  nlinarith

/-- **`R = 2/3 + O(M^{−1/2})`.** -/
theorem n77_c9_R_bound : ∃ C : ℝ, ∀ M : ℕ, 0 < M → ‖n77_c9_R M - 2 / 3‖ ≤ C / √M := by
  set r : ℝ := √2 / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by norm_num)]
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsum : Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_of_nonneg hr0]; exact hr1)
  set S₂ := ∑' k : ℕ, (k : ℝ) ^ 2 * r ^ k
  have hq0 : (0 : ℝ) ≤ π / 4 := by positivity
  have hq1 : π / 4 < 1 := by linarith [Real.pi_lt_four]
  refine ⟨√2 * π * S₂ / 2 + 2 + 1 / (1 - π / 4), fun M hM ↦ ?_⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsq : (0 : ℝ) < √M := Real.sqrt_pos.2 hM'
  have hsqM : √M ≤ M := by
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  set K := M / 2 + 1 with hK
  have hKM : K ≤ M := by omega
  have hsplit : n77_c9_R M - 2 / 3 =
      ∑ k ∈ range K, (n77_c9_t M k - (-1 / 2 : ℂ) ^ k) +
        (∑ k ∈ range K, (-1 / 2 : ℂ) ^ k - 2 / 3) + ∑ k ∈ Ico K M, n77_c9_t M k := by
    rw [n77_c9_R, ← sum_range_add_sum_Ico _ hKM, sum_sub_distrib]; ring
  rw [hsplit]
  -- region I
  have h1 : ‖∑ k ∈ range K, (n77_c9_t M k - (-1 / 2 : ℂ) ^ k)‖ ≤ √2 * π * S₂ / 2 / √M := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ range K, ‖n77_c9_t M k - (-1 / 2 : ℂ) ^ k‖ ≤
        √2 * π / (2 * M) * ((k : ℝ) ^ 2 * r ^ k) := by
      intro k hk
      simp only [mem_range] at hk
      refine (n77_c9_t_sub hM (by omega)).trans (le_of_eq ?_)
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      simp only [hr]
      rw [pow_succ (√2 / 2 : ℝ) k']
      have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      push_cast
      linear_combination (-(((k' : ℝ) + 1) ^ 2 * (√2 / 2) ^ k' * π / (2 * M)) / 2) * h22
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    have hle : ∑ k ∈ range K, (k : ℝ) ^ 2 * r ^ k ≤ S₂ :=
      hsum.sum_le_tsum _ fun k _ ↦ by positivity
    have hS0 : 0 ≤ S₂ := tsum_nonneg fun k ↦ by positivity
    calc √2 * π / (2 * M) * ∑ k ∈ range K, (k : ℝ) ^ 2 * r ^ k ≤ √2 * π / (2 * M) * S₂ := by
          gcongr
      _ ≤ √2 * π * S₂ / 2 / √M := by
          rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : 0 ≤ √2 * π * S₂ := by positivity
          nlinarith
  -- the geometric tail
  have h2 : ‖∑ k ∈ range K, (-1 / 2 : ℂ) ^ k - 2 / 3‖ ≤ 2 / √M := by
    rw [geom_sum_eq (by norm_num)]
    have e : ((-1 / 2 : ℂ) ^ K - 1) / (-1 / 2 - 1) - 2 / 3 = -(2 / 3) * (-1 / 2 : ℂ) ^ K := by
      field_simp; ring
    rw [e, norm_mul, norm_pow]
    have n1 : ‖(-(2 / 3) : ℂ)‖ = 2 / 3 := by norm_num
    have n2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [n1, n2, one_div_pow]
    have hK2 : (M : ℝ) < 2 * 2 ^ K := by
      have : M < 2 * 2 ^ K := by
        have := Nat.lt_two_pow_self (n := K); omega
      exact_mod_cast this
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    rw [mul_one_div, div_le_div_iff₀ h2K hsq]
    nlinarith
  -- region II
  have h3 : ‖∑ k ∈ Ico K M, n77_c9_t M k‖ ≤ 1 / (1 - π / 4) / √M := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Ico K M, ‖n77_c9_t M k‖ ≤ (π / 4) ^ (M - 1 - k) / √M := by
      intro k hk
      simp only [mem_Ico] at hk
      exact n77_c9_t_upper hk.2 (by omega)
    refine (sum_le_sum hterm).trans ?_
    rw [← sum_div]
    gcongr
    calc ∑ k ∈ Ico K M, (π / 4) ^ (M - 1 - k) ≤ ∑ k ∈ range M, (π / 4) ^ (M - 1 - k) :=
          sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by simp at hk ⊢; omega)
            fun _ _ _ ↦ by positivity
      _ = ∑ k ∈ range M, (π / 4) ^ k := by
          rw [← sum_range_reflect]
          exact sum_congr rfl fun k hk ↦ by simp at hk; congr 1; omega
      _ ≤ (π / 4) ^ 0 / (1 - π / 4) := by
          rw [range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hq0 hq1
      _ = 1 / (1 - π / 4) := by rw [pow_zero]
  calc _ ≤ ‖∑ k ∈ range K, (n77_c9_t M k - (-1 / 2 : ℂ) ^ k) +
        (∑ k ∈ range K, (-1 / 2 : ℂ) ^ k - 2 / 3)‖ + ‖∑ k ∈ Ico K M, n77_c9_t M k‖ :=
        norm_add_le _ _
    _ ≤ ‖∑ k ∈ range K, (n77_c9_t M k - (-1 / 2 : ℂ) ^ k)‖ +
        ‖∑ k ∈ range K, (-1 / 2 : ℂ) ^ k - 2 / 3‖ + ‖∑ k ∈ Ico K M, n77_c9_t M k‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ √2 * π * S₂ / 2 / √M + 2 / √M + 1 / (1 - π / 4) / √M := by gcongr
    _ = _ := by ring

end MockTheta.N77
