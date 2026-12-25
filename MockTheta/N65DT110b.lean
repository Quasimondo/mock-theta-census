module

public import MockTheta.N65DT110a
public import MockTheta.Rule
public import QSeries.Analytic.QPochhammerLower
public import QSeries.Identities.QBinomialPF
import Mathlib.Tactic

/-!
# v102 Theorem 110 (c): the rules `R_{k,ℓ}`, `R^{(3)}_{k,ℓ}` through `L`, and the kernel `𝒦_{2,ℓ}`

Over `ℂ`, `0 < |Q| < 1`, with the values `u_j` of Lemma P80 (`n60g_u`):

* `R_{k,ℓ}(Q)` and `R^{(3)}_{k,ℓ}(Q)` are the sums of v101 §1 over the tuples
  `0 ≤ n₁ ≤ … ≤ n_{k−1}` (`n65d_R`, `n65d_R3`; `k = K + 2`, the tuples given by their increments
  as in `MockTheta.V152.ruleB`, with `nN`, `cN`, `chiR` of `MockTheta.Rule`; tuples with
  `c = c_{k−1} < 0` contribute `0`, the binomials `[n_{i+1} − n_i + c_i; c_i]` are `0` for
  `c_i < 0`). Theorem 110 (c) term by term (`n65d_c_general`): the inner sums are the
  `½(Q)∞(1/(Q)_c)L[…]` of (b).
* For `k = 2` (`n65d_R_two`): the sum over `m = n₁`, `c = 2m + χ`, `e₀ = m² + (χ − 1)m`, and
  the kernel `𝒦_{2,ℓ}(t) = Σ_m (−1)ᵐQ^{m(m+1)/2+χ(m+1)}t^{−m−χ}(Q/t; Q)_m/((Q; Q)_{2m+χ}
  (tQ^{m+χ}; Q)∞)` (`n65d_Kt`, `n65d_K`), whose terms are bounded on `ρ₁ ≤ |t| ≤ ρ₂`
  (`0 < ρ₁`, `ρ₂ < 1`) by a summable sequence (`n65d_Kt_bound`); and
  `R_{2,ℓ} = ½(Q)∞L[𝒦_{2,ℓ}] = −½(Q)∞³(1/2πi)∮ θ(t²)/θ(t)²𝒦_{2,ℓ}(t)dt` (`n65d_k2`).
-/

@[expose] public section

open Complex Filter Topology Finset Metric QSeries.Analytic QSeries.AppellLerch MockTheta.N60
open MockTheta.V152 (nN cN chiR extD)
open scoped Real

noncomputable section

namespace MockTheta.N65

variable {q : ℂ}

/-! ### The rules of v101 §1 -/

/-- `[A; B]_Q`, and `0` unless `0 ≤ B ≤ A`. -/
def n65d_gb (q : ℂ) (A B : ℤ) : ℂ := if 0 ≤ B ∧ B ≤ A then qChoose q A.toNat B.toNat else 0

/-- `(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j}u_{j−c}` (the inner sum of `R_{k,ℓ}`). -/
def n65d_S1 (q : ℂ) (c m : ℕ) : ℂ :=
  (qPochhammer q q c)⁻¹ * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
    q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j) * n60g_u q ((j : ℤ) - c)

/-- `(1/(Q)_c)Σ_{j≤c}(−1)ʲ[c; j]Q^{j(j−1)/2+(1−m)j+j−c−1}u_{j−c−1}` (inner sum of `R^{(3)}`). -/
def n65d_S3 (q : ℂ) (c m : ℕ) : ℂ :=
  (qPochhammer q q c)⁻¹ * ∑ j ∈ range (c + 1), (-1) ^ j * qChoose q c j *
    q ^ j.choose 2 * q ^ ((1 - (m : ℤ)) * j + j - c - 1) * n60g_u q ((j : ℤ) - (c + 1))

/-- `t^{−c}(tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞`. -/
def n65d_g1 (q : ℂ) (c m : ℕ) (t : ℂ) : ℂ :=
  t ^ (-(c : ℤ)) * qPochhammer (t * q ^ (-(m : ℤ))) q m / qPochhammerInf (t * q ^ ((c : ℤ) - m)) q

/-- `t^{−c−1}(tQ^{1−m}; Q)_c/(t; Q)∞`. -/
def n65d_g3 (q : ℂ) (c m : ℕ) (t : ℂ) : ℂ :=
  t ^ (-(c : ℤ) - 1) * qPochhammer (t * q ^ (1 - (m : ℤ))) q c / qPochhammerInf t q

/-- `e₀ = −Σ_{i≤k−1}(n_i² + (1 − b)n_i) − Σ_{i≤k−2}(n_{i+1} − n_i)c_i + m·c` (`e₀` for `b = 0`,
`e₀′` for `b = 1`), `k = K + 2`, the tuple given by its increments `e`. -/
def n65d_e0 (ℓ b K' : ℕ) (e : ℕ → ℕ) : ℤ :=
  -(∑ i ∈ range (K' + 1), ((nN e i : ℤ) ^ 2 + (1 - (b : ℤ)) * nN e i)) -
    ∑ i ∈ range K', (e (i + 1) : ℤ) * cN ℓ b e i + nN e K' * cN ℓ b e K'

/-- `Π_{i≤k−2}[n_{i+1} − n_i + c_i; c_i]`. -/
def n65d_P (q : ℂ) (ℓ b K' : ℕ) (e : ℕ → ℕ) : ℂ :=
  ∏ i ∈ range K', n65d_gb q ((e (i + 1) : ℤ) + cN ℓ b e i) (cN ℓ b e i)

/-- `R_{k,ℓ}(Q)` of v101 §1, `k = K + 2`: `Σ Q^{e₀}·Π[…]·(1/(Q)_c)Σ_j(−1)ʲ[c; j]
Q^{j(j−1)/2+(1−m)j}u_{j−c}` over the tuples `0 ≤ n₁ ≤ … ≤ n_{k−1}`. -/
def n65d_R (q : ℂ) (K' ℓ : ℕ) : ℂ :=
  ∑' d : Fin (K' + 1) → ℕ, q ^ n65d_e0 ℓ 0 K' (extD d) * n65d_P q ℓ 0 K' (extD d) *
    (if 0 ≤ cN ℓ 0 (extD d) K' then
      n65d_S1 q (cN ℓ 0 (extD d) K').toNat (nN (extD d) K') else 0)

/-- `R^{(3)}_{k,ℓ}(Q)` of v101 §1, `k = K + 2`: `−Σ Q^{e₀′}·Π[…]·(1/(Q)_c)Σ_j(−1)ʲ[c; j]
Q^{j(j−1)/2+(1−m)j+j−c−1}u_{j−c−1}`, with the `c_i` for `b = 1`. -/
def n65d_R3 (q : ℂ) (K' ℓ : ℕ) : ℂ :=
  -∑' d : Fin (K' + 1) → ℕ, q ^ n65d_e0 ℓ 1 K' (extD d) * n65d_P q ℓ 1 K' (extD d) *
    (if 0 ≤ cN ℓ 1 (extD d) K' then
      n65d_S3 q (cN ℓ 1 (extD d) K').toNat (nN (extD d) K') else 0)

lemma n65d_S1_eq (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) {c m : ℕ} (hmc : m ≤ c) :
    n65d_S1 q c m = 1 / 2 * qPochhammerInf q q * (q ^ c / qPochhammer q q c) *
      n65d_L q r (n65d_g1 q c m) :=
  n65d_b1 hq0 hqr hr hmc

lemma n65d_S3_eq (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (c m : ℕ) :
    n65d_S3 q c m = 1 / 2 * qPochhammerInf q q * (qPochhammer q q c)⁻¹ *
      n65d_L q r (n65d_g3 q c m) :=
  n65d_b2 hq0 hqr hr c m

lemma n65d_m_le_c (ℓ K' : ℕ) (e : ℕ → ℕ) : (nN e K' : ℤ) ≤ cN ℓ 0 e K' := by
  have hchi : ∀ r, 0 ≤ chiR ℓ r := fun r ↦ by unfold chiR; split_ifs <;> norm_num
  have h := Finset.single_le_sum (f := fun r ↦ 2 * (nN e r : ℤ) + chiR ℓ r)
    (fun r _ ↦ by have := hchi r; positivity) (mem_range.mpr (Nat.lt_succ_self K'))
  simp only [cN, Nat.cast_zero, zero_mul, sub_zero]
  have := hchi K'
  have : (0 : ℤ) ≤ nN e K' := Nat.cast_nonneg _
  linarith

/-- **Theorem 110 (c)**, term by term in the sums over the tuples:
`R_{k,ℓ} = ½(Q)∞·Σ Q^{e₀+c}·Π[…]·(1/(Q)_c)·L[t^{−c}(tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞]` and
`R^{(3)}_{k,ℓ} = −½(Q)∞·Σ Q^{e₀′}·Π[…]·(1/(Q)_c)·L[t^{−c−1}(tQ^{1−m}; Q)_c/(t; Q)∞]`. -/
theorem n65d_c_general (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (K' ℓ : ℕ) :
    n65d_R q K' ℓ = 1 / 2 * qPochhammerInf q q * ∑' d : Fin (K' + 1) → ℕ,
      q ^ (n65d_e0 ℓ 0 K' (extD d) + cN ℓ 0 (extD d) K') * n65d_P q ℓ 0 K' (extD d) *
        (if 0 ≤ cN ℓ 0 (extD d) K' then
          (qPochhammer q q (cN ℓ 0 (extD d) K').toNat)⁻¹ *
            n65d_L q r (n65d_g1 q (cN ℓ 0 (extD d) K').toNat (nN (extD d) K')) else 0) ∧
    n65d_R3 q K' ℓ = -(1 / 2 * qPochhammerInf q q * ∑' d : Fin (K' + 1) → ℕ,
      q ^ n65d_e0 ℓ 1 K' (extD d) * n65d_P q ℓ 1 K' (extD d) *
        (if 0 ≤ cN ℓ 1 (extD d) K' then
          (qPochhammer q q (cN ℓ 1 (extD d) K').toNat)⁻¹ *
            n65d_L q r (n65d_g3 q (cN ℓ 1 (extD d) K').toNat (nN (extD d) K')) else 0)) := by
  constructor
  · rw [n65d_R, ← tsum_mul_left]
    refine tsum_congr fun d ↦ ?_
    split_ifs with hc
    · obtain ⟨C, hC⟩ : ∃ C : ℕ, cN ℓ 0 (extD d) K' = C := ⟨_, (Int.toNat_of_nonneg hc).symm⟩
      have hmc : nN (extD d) K' ≤ C := by
        have := n65d_m_le_c ℓ K' (extD d); omega
      rw [hC, Int.toNat_natCast, n65d_S1_eq hq0 hqr hr hmc, zpow_add₀ hq0, zpow_natCast]
      ring
    · ring
  · rw [n65d_R3, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun d ↦ ?_
    split_ifs with hc
    · rw [n65d_S3_eq hq0 hqr hr]
      ring
    · ring

/-! ### `k = 2` -/

/-- `χ = χ₁ = [ℓ > 1]` (so `χ = ℓ − 1` for `ℓ = 1, 2`). -/
def n65d_chi (ℓ : ℕ) : ℕ := if 1 < ℓ then 1 else 0

/-- `R_{2,ℓ} = Σ_m Q^{m²+(χ−1)m}·(1/(Q)_c)Σ_j(…)u_{j−c}` with `c = 2m + χ`. -/
theorem n65d_R_two (ℓ : ℕ) :
    n65d_R q 0 ℓ = ∑' m : ℕ, q ^ ((m : ℤ) ^ 2 + ((n65d_chi ℓ : ℤ) - 1) * m) *
      n65d_S1 q (2 * m + n65d_chi ℓ) m := by
  rw [n65d_R, ← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  have hn : nN (extD ((Equiv.funUnique (Fin 1) ℕ).symm m)) 0 = m := by
    simp [nN, extD]
  have hchi : chiR ℓ 0 = (n65d_chi ℓ : ℤ) := by
    simp only [chiR, n65d_chi, zero_add]; split_ifs <;> norm_num
  have hc : cN ℓ 0 (extD ((Equiv.funUnique (Fin 1) ℕ).symm m)) 0 =
      ((2 * m + n65d_chi ℓ : ℕ) : ℤ) := by
    simp only [cN, zero_add, range_one, sum_singleton, hn, hchi]
    push_cast; ring
  have he : n65d_e0 ℓ 0 0 (extD ((Equiv.funUnique (Fin 1) ℕ).symm m)) =
      (m : ℤ) ^ 2 + ((n65d_chi ℓ : ℤ) - 1) * m := by
    simp only [n65d_e0, zero_add, range_one, sum_singleton, hn, hc, range_zero, sum_empty]
    push_cast; ring
  simp only [hc, he, hn, n65d_P, range_zero, prod_empty, mul_one, Int.toNat_natCast]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by positivity) h]

/-- The terms of `𝒦_{2,ℓ}`:
`(−1)ᵐQ^{m(m+1)/2+χ(m+1)}t^{−m−χ}(Q/t; Q)_m/((Q; Q)_{2m+χ}(tQ^{m+χ}; Q)∞)`. -/
def n65d_Kt (q : ℂ) (χ m : ℕ) (t : ℂ) : ℂ :=
  (-1) ^ m * q ^ ((m + 1).choose 2 + χ * (m + 1)) * t ^ (-((m : ℤ) + χ)) *
    qPochhammer (q / t) q m / (qPochhammer q q (2 * m + χ) * qPochhammerInf (t * q ^ (m + χ)) q)

/-- `𝒦_{2,ℓ}(t) = Σ_{m≥0} …` (`χ = ℓ − 1`). -/
def n65d_K (q : ℂ) (χ : ℕ) (t : ℂ) : ℂ := ∑' m : ℕ, n65d_Kt q χ m t

lemma n65d_prod_reflect (hq0 : q ≠ 0) {t : ℂ} (ht : t ≠ 0) (k : ℕ) :
    (∏ i ∈ range k, (1 - t * (q ^ (i + 1))⁻¹)) * q ^ (k + 1).choose 2 =
      (-t) ^ k * qPochhammer (q / t) q k := by
  induction k with
  | zero => simp [qPochhammer]
  | succ k ih =>
    have hc : (k + 1 + 1).choose 2 = (k + 1).choose 2 + (k + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [prod_range_succ, hc, pow_add q ((k + 1).choose 2) (k + 1), qPochhammer_succ']
    have hk : q ^ (k + 1) ≠ 0 := pow_ne_zero _ hq0
    calc _ = ((∏ i ∈ range k, (1 - t * (q ^ (i + 1))⁻¹)) * q ^ (k + 1).choose 2) *
          ((1 - t * (q ^ (k + 1))⁻¹) * q ^ (k + 1)) := by ring
      _ = (-t) ^ k * qPochhammer (q / t) q k * (-t * (1 - q / t * q ^ k)) := by
          rw [ih]; congr 1; field_simp; ring
      _ = _ := by ring

/-- `(tQ^{−m}; Q)_m = (−t)ᵐQ^{−m(m+1)/2}(Q/t; Q)_m`. -/
lemma n65d_poch_reflect (hq0 : q ≠ 0) {t : ℂ} (ht : t ≠ 0) (m : ℕ) :
    qPochhammer (t * q ^ (-(m : ℤ))) q m * q ^ (m + 1).choose 2 =
      (-t) ^ m * qPochhammer (q / t) q m := by
  have h1 : qPochhammer (t * q ^ (-(m : ℤ))) q m = ∏ i ∈ range m, (1 - t * (q ^ (i + 1))⁻¹) := by
    rw [qPochhammer, ← prod_range_reflect]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    congr 1
    rw [mul_assoc, ← zpow_natCast q (m - 1 - i), ← zpow_add₀ hq0,
      show -(m : ℤ) + ((m - 1 - i : ℕ) : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast [Nat.sub_sub]; omega,
      zpow_neg, zpow_natCast]
  rw [h1]
  exact n65d_prod_reflect hq0 ht m

lemma n65d_two_choose (m : ℕ) : 2 * ((m + 1).choose 2 : ℤ) = m * (m + 1) := by
  exact_mod_cast QSeries.Identities.two_mul_choose_succ_two m

/-- `Q^{e₀+c}/(Q)_c·t^{−c}(tQ^{−m}; Q)_m/(tQ^{c−m}; Q)∞` is the `m`-th term of `𝒦_{2,ℓ}`. -/
lemma n65d_g1_eq_Kt (hq0 : q ≠ 0) {t : ℂ} (ht : t ≠ 0) (χ m : ℕ) :
    q ^ ((m : ℤ) ^ 2 + ((χ : ℤ) - 1) * m + ((2 * m + χ : ℕ) : ℤ)) *
        (qPochhammer q q (2 * m + χ))⁻¹ * n65d_g1 q (2 * m + χ) m t = n65d_Kt q χ m t := by
  have hR := n65d_poch_reflect hq0 ht m
  have hc : q ^ (m + 1).choose 2 ≠ 0 := pow_ne_zero _ hq0
  have hP : qPochhammer (t * q ^ (-(m : ℤ))) q m =
      (-t) ^ m * qPochhammer (q / t) q m / q ^ (m + 1).choose 2 := by
    rw [← hR]; field_simp
  have e1 : ((2 * m + χ : ℕ) : ℤ) - m = ((m + χ : ℕ) : ℤ) := by push_cast; ring
  simp only [n65d_g1, n65d_Kt]
  rw [hP, e1, zpow_natCast q (m + χ)]
  have hE : q ^ ((m : ℤ) ^ 2 + ((χ : ℤ) - 1) * m + ((2 * m + χ : ℕ) : ℤ)) =
      q ^ ((m + 1).choose 2 + χ * (m + 1)) * q ^ (m + 1).choose 2 := by
    rw [← pow_add, ← zpow_natCast]
    congr 1
    have := n65d_two_choose m
    push_cast
    linarith
  have hT : t ^ (-((2 * m + χ : ℕ) : ℤ)) * t ^ m = t ^ (-((m : ℤ) + χ)) := by
    rw [← zpow_natCast t m, ← zpow_add₀ ht]; congr 1; push_cast; ring
  rw [hE, neg_pow, ← hT]
  field_simp

/-! ### Bounds for the terms of `𝒦_{2,ℓ}` -/

lemma n65d_rpos (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : 0 < qPochhammerInf ‖q‖ ‖q‖ := by
  have h0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hn : ‖(‖q‖ : ℝ)‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have hm := qPochhammerInf_real_mem (b := ‖q‖) h0 hq.le h0 hq
  have hne : qPochhammerInf ‖q‖ ‖q‖ ≠ 0 := qPochhammerInf_ne_zero _ hn fun i h ↦ by
    have : ‖q‖ * ‖q‖ ^ i < 1 := by
      calc ‖q‖ * ‖q‖ ^ i ≤ ‖q‖ * 1 := by gcongr; exact pow_le_one₀ h0 hq.le
        _ < 1 := by rw [mul_one]; exact hq
    rw [h] at this; exact lt_irrefl _ this
  exact lt_of_le_of_ne hm.1 (Ne.symm hne)

lemma n65d_norm_poch_ge (hq : ‖q‖ < 1) (N : ℕ) :
    qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammer q q N‖ :=
  (qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq N).trans
    (norm_qPochhammer_ge_of_norm_le hq le_rfl N)

lemma n65d_norm_pinf_ge (hq : ‖q‖ < 1) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (1 - ‖x‖) * qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammerInf x q‖ := by
  rw [qPochhammerInf_eq_one_sub_mul x hq, norm_mul]
  have h1 : 1 - ‖x‖ ≤ ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x; rw [norm_one] at this; linarith
  have h2 : qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammerInf (x * q) q‖ :=
    norm_qPochhammerInf_ge_of_norm_le hq (by
      rw [norm_mul]; calc ‖x‖ * ‖q‖ ≤ 1 * ‖q‖ := by gcongr
        _ = ‖q‖ := one_mul _)
  have h3 : 0 ≤ qPochhammerInf ‖q‖ ‖q‖ :=
    (qPochhammerInf_real_mem (norm_nonneg q) hq.le (norm_nonneg q) hq).1
  have h4 : 0 ≤ 1 - ‖x‖ := by linarith
  exact mul_le_mul h1 h2 h3 (norm_nonneg _)

lemma n65d_norm_poch_le {ρ₁ : ℝ} (hρ : 0 < ρ₁) (hq : ‖q‖ < 1) {t : ℂ} (ht : ρ₁ ≤ ‖t‖) (m : ℕ) :
    ‖qPochhammer (q / t) q m‖ ≤ (1 + ‖q‖ / ρ₁) ^ m := by
  rw [qPochhammer]
  refine (Finset.norm_prod_le _ _).trans ?_
  calc ∏ i ∈ range m, ‖1 - q / t * q ^ i‖ ≤ ∏ _i ∈ range m, (1 + ‖q‖ / ρ₁) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
        have htp : 0 < ‖t‖ := hρ.trans_le ht
        calc ‖1 - q / t * q ^ i‖ ≤ ‖(1 : ℂ)‖ + ‖q / t * q ^ i‖ := norm_sub_le _ _
          _ = 1 + ‖q‖ / ‖t‖ * ‖q‖ ^ i := by rw [norm_one, norm_mul, norm_div, norm_pow]
          _ ≤ 1 + ‖q‖ / ρ₁ * 1 := by
              gcongr
              exact pow_le_one₀ (norm_nonneg _) hq.le
          _ = 1 + ‖q‖ / ρ₁ := by ring
    _ = _ := by rw [prod_const, card_range]

/-- `Σ_m a^{m(m+1)/2}Kᵐ < ∞` for `0 < a < 1`, `K > 0`. -/
lemma n65d_summable_tri {a K : ℝ} (ha0 : 0 < a) (ha : a < 1) (hK : 0 < K) :
    Summable fun m : ℕ ↦ a ^ (m + 1).choose 2 * K ^ m := by
  refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
    (Eventually.of_forall fun m ↦ by positivity) ?_
  have h : ∀ m : ℕ, ‖a ^ (m + 1 + 1).choose 2 * K ^ (m + 1)‖ / ‖a ^ (m + 1).choose 2 * K ^ m‖ =
      a ^ (m + 1) * K := by
    intro m
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring, pow_add, pow_succ]
    have : a ^ (m + 1).choose 2 * K ^ m ≠ 0 := by positivity
    field_simp
    ring
  simp only [h]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha).comp (tendsto_add_atTop_nat 1)
  simpa using ht.mul_const K

/-- The constant and the ratio in the bound of the terms of `𝒦_{2,ℓ}`. -/
def n65d_KC (q : ℂ) (χ : ℕ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (ρ₁⁻¹) ^ χ / (qPochhammerInf ‖q‖ ‖q‖ * ((1 - ρ₂) * qPochhammerInf ‖q‖ ‖q‖))

/-- On `ρ₁ ≤ |t| ≤ ρ₂`: `‖𝒦_m(t)‖ ≤ C·|Q|^{m(m+1)/2}·((1 + |Q|/ρ₁)/ρ₁)ᵐ`. -/
theorem n65d_Kt_bound (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : ρ₂ < 1)
    (χ m : ℕ) {t : ℂ} (ht₁ : ρ₁ ≤ ‖t‖) (ht₂ : ‖t‖ ≤ ρ₂) :
    ‖n65d_Kt q χ m t‖ ≤
      n65d_KC q χ ρ₁ ρ₂ * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / ρ₁) / ρ₁) ^ m) := by
  have hR := n65d_rpos hq0 hq
  have htp : 0 < ‖t‖ := hρ₁.trans_le ht₁
  have hx : ‖t * q ^ (m + χ)‖ ≤ ‖t‖ := by
    rw [norm_mul, norm_pow]
    calc ‖t‖ * ‖q‖ ^ (m + χ) ≤ ‖t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ = ‖t‖ := mul_one _
  have h1 := n65d_norm_pinf_ge hq (x := t * q ^ (m + χ)) (by linarith)
  have h1' : (1 - ρ₂) * qPochhammerInf ‖q‖ ‖q‖ ≤ ‖qPochhammerInf (t * q ^ (m + χ)) q‖ :=
    le_trans (by gcongr; linarith) h1
  have h2 := n65d_norm_poch_ge hq (2 * m + χ)
  have h3 := n65d_norm_poch_le hρ₁ hq ht₁ m
  have h4 : ‖t ^ (-((m : ℤ) + χ))‖ ≤ (ρ₁⁻¹) ^ m * (ρ₁⁻¹) ^ χ := by
    rw [norm_zpow, show -((m : ℤ) + χ) = -((m + χ : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, ← inv_pow, pow_add]
    have : ‖t‖⁻¹ ≤ ρ₁⁻¹ := inv_anti₀ hρ₁ ht₁
    gcongr
  have h5 : ‖q‖ ^ ((m + 1).choose 2 + χ * (m + 1)) ≤ ‖q‖ ^ (m + 1).choose 2 := by
    rw [pow_add]
    calc ‖q‖ ^ (m + 1).choose 2 * ‖q‖ ^ (χ * (m + 1)) ≤ ‖q‖ ^ (m + 1).choose 2 * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ = _ := mul_one _
  have hd : 0 < (1 - ρ₂) * qPochhammerInf ‖q‖ ‖q‖ := mul_pos (by linarith) hR
  simp only [n65d_Kt, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [div_le_iff₀ (mul_pos (hR.trans_le h2) (hd.trans_le h1'))]
  calc ‖q‖ ^ ((m + 1).choose 2 + χ * (m + 1)) * ‖t ^ (-((m : ℤ) + χ))‖ *
        ‖qPochhammer (q / t) q m‖
      ≤ ‖q‖ ^ (m + 1).choose 2 * ((ρ₁⁻¹) ^ m * (ρ₁⁻¹) ^ χ) * (1 + ‖q‖ / ρ₁) ^ m := by
        gcongr
    _ = n65d_KC q χ ρ₁ ρ₂ * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / ρ₁) / ρ₁) ^ m) *
        (qPochhammerInf ‖q‖ ‖q‖ * ((1 - ρ₂) * qPochhammerInf ‖q‖ ‖q‖)) := by
        simp only [n65d_KC]
        field_simp
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ _ := by
        have : 0 ≤ n65d_KC q χ ρ₁ ρ₂ * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / ρ₁) / ρ₁) ^ m) := by
          simp only [n65d_KC]; positivity
        gcongr

lemma n65d_summable_KB (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) (χ : ℕ)
    (ρ₂ : ℝ) :
    Summable fun m : ℕ ↦
      n65d_KC q χ ρ₁ ρ₂ * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / ρ₁) / ρ₁) ^ m) :=
  (n65d_summable_tri (norm_pos_iff.mpr hq0) hq (by positivity)).mul_left _

/-- The terms of `𝒦_{2,ℓ}` are continuous on `0 < |t| < 1`. -/
lemma n65d_Kt_contAt (hq : ‖q‖ < 1) (χ m : ℕ) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 1) :
    ContinuousAt (n65d_Kt q χ m) t := by
  have hx : ‖t * q ^ (m + χ)‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖t‖ * ‖q‖ ^ (m + χ) ≤ ‖t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by rw [mul_one]; exact ht
  have hP : qPochhammer q q (2 * m + χ) ≠ 0 := by
    have := n65d_norm_poch_ge hq (2 * m + χ)
    intro h0; rw [h0, norm_zero] at this
    exact absurd this (not_le.mpr (n65d_rpos (by rintro rfl; simp at *) hq))
  have hD : qPochhammerInf (t * q ^ (m + χ)) q ≠ 0 := n65d_tinf_ne hq hx
  have hc1 : ContinuousAt (fun t : ℂ ↦ qPochhammer (q / t) q m) t := by
    unfold qPochhammer
    exact tendsto_finsetProd _ fun i _ ↦ continuousAt_const.sub
      ((continuousAt_const.div continuousAt_id ht0).mul continuousAt_const)
  have hc2 : ContinuousAt (fun t : ℂ ↦ qPochhammerInf (t * q ^ (m + χ)) q) t :=
    ((differentiable_qPochhammerInf hq).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt
  unfold n65d_Kt
  exact ((continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl ht0))).mul hc1).div
    (continuousAt_const.mul hc2) (mul_ne_zero hP hD)

/-! ### The integral -/

lemma n65d_kq_contOn (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) :
    ContinuousOn (n65d_kq q) (sphere 0 r) := fun t ht ↦ by
  obtain ⟨htr, ht0⟩ := n65d_on_sphere hqr hq0 ht
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hth : n60g_th q t ≠ 0 := by
    intro h0
    have hj := jTheta_ne_zero hq0 hq ht0
      (ne_zpow_of_norm_lt hq0 (by rw [htr]; exact hqr) (by rw [htr]; exact hr))
    exact hj (by rw [n60g_jTheta, h0, zero_mul])
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero _ ht0
  have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ n60g_th q (x ^ 2)) t :=
    DifferentiableAt.comp (g := n60g_th q) (f := fun x : ℂ ↦ x ^ 2) t
      (n60g_th_differentiableAt hq ht2) (differentiableAt_pow 2)
  have hd : DifferentiableAt ℂ (n65d_kq q) t := by
    change DifferentiableAt ℂ (fun x ↦ n60g_th q (x ^ 2) / n60g_th q x ^ 2) t
    exact h1.div ((n60g_th_differentiableAt hq ht0).pow 2) (pow_ne_zero _ hth)
  exact hd.continuousAt.continuousWithinAt

lemma n65d_g1_contOn (hq : ‖q‖ < 1) (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1)
    {c m : ℕ} (hmc : m ≤ c) : ContinuousOn (n65d_g1 q c m) (sphere 0 r) := fun t ht ↦ by
  obtain ⟨htr, ht0⟩ := n65d_on_sphere hqr hq0 ht
  have hx : ‖t * q ^ ((c : ℤ) - m)‖ < 1 := by
    rw [show (c : ℤ) - m = ((c - m : ℕ) : ℤ) by push_cast [hmc]; ring, zpow_natCast, norm_mul,
      norm_pow]
    calc ‖t‖ * ‖q‖ ^ (c - m) ≤ ‖t‖ * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
      _ < 1 := by rw [mul_one, htr]; exact hr
  refine ContinuousAt.continuousWithinAt ?_
  have hc1 : Continuous fun t : ℂ ↦ qPochhammer (t * q ^ (-(m : ℤ))) q m := by
    unfold qPochhammer; fun_prop
  exact ((continuousAt_zpow₀ _ _ (Or.inl ht0)).mul hc1.continuousAt).div
    ((differentiable_qPochhammerInf hq).continuous.comp
      (continuous_id.mul continuous_const)).continuousAt (n65d_tinf_ne hq hx)

/-- The `m`-th term of `R_{2,ℓ}` is `−½(Q)∞³(1/2πi)∮ θ(t²)/θ(t)²·𝒦_m(t) dt`. -/
lemma n65d_term_two (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (χ m : ℕ) :
    q ^ ((m : ℤ) ^ 2 + ((χ : ℤ) - 1) * m) * n65d_S1 q (2 * m + χ) m =
      -(1 / 2) * qPochhammerInf q q ^ 3 * ((2 * π * I)⁻¹ *
        ∮ t in C(0, r), n65d_kq q t * n65d_Kt q χ m t) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  have hmc : m ≤ 2 * m + χ := by omega
  rw [n65d_S1_eq hq0 hqr hr hmc, n65d_P81 hq0 hqr hr (n65d_g1_contOn hq hq0 hqr hr hmc)]
  have hint : (∮ t in C(0, r), n65d_kq q t * n65d_Kt q χ m t) =
      ∮ t in C(0, r), q ^ ((m : ℤ) ^ 2 + ((χ : ℤ) - 1) * m + ((2 * m + χ : ℕ) : ℤ)) *
        (qPochhammer q q (2 * m + χ))⁻¹ * (n65d_kq q t * n65d_g1 q (2 * m + χ) m t) := by
    refine circleIntegral.integral_congr hr0.le fun t ht ↦ ?_
    obtain ⟨_, ht0⟩ := n65d_on_sphere hqr hq0 ht
    show _ = _
    rw [← n65d_g1_eq_Kt hq0 ht0 χ m]
    ring
  rw [hint, circleIntegral.integral_const_mul,
    zpow_add₀ hq0 ((m : ℤ) ^ 2 + ((χ : ℤ) - 1) * m) ((2 * m + χ : ℕ) : ℤ), zpow_natCast]
  simp only [n65d_g1]
  ring

/-- `𝒦_{2,ℓ}` is continuous on the circle, as a uniform limit. -/
lemma n65d_K_contOn (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (χ : ℕ) :
    ContinuousOn (n65d_K q χ) (sphere 0 r) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  refine continuousOn_tsum (fun m t ht ↦ ?_) (n65d_summable_KB hq0 hq hr0 χ r)
    fun m t ht ↦ ?_
  · obtain ⟨htr, ht0⟩ := n65d_on_sphere hqr hq0 ht
    exact (n65d_Kt_contAt hq χ m ht0 (by rw [htr]; exact hr)).continuousWithinAt
  · obtain ⟨htr, _⟩ := n65d_on_sphere hqr hq0 ht
    exact n65d_Kt_bound hq0 hq hr0 hr χ m htr.ge htr.le

/-- **Theorem 110 (c) for `k = 2`**: the terms of `𝒦_{2,ℓ}` are bounded on the circle by a
summable sequence (so the series converges uniformly there), and
`R_{2,ℓ} = ½(Q)∞·L[𝒦_{2,ℓ}] = −½(Q)∞³·(1/2πi)∮_{|t|=r} θ(t²)/θ(t)²·𝒦_{2,ℓ}(t) dt`. -/
theorem n65d_k2 (hq0 : q ≠ 0) {r : ℝ} (hqr : ‖q‖ < r) (hr : r < 1) (ℓ : ℕ) :
    (∃ M : ℕ → ℝ, Summable M ∧ ∀ m : ℕ, ∀ t ∈ sphere (0 : ℂ) r,
      ‖n65d_Kt q (n65d_chi ℓ) m t‖ ≤ M m) ∧
    n65d_R q 0 ℓ = 1 / 2 * qPochhammerInf q q * n65d_L q r (n65d_K q (n65d_chi ℓ)) ∧
    1 / 2 * qPochhammerInf q q * n65d_L q r (n65d_K q (n65d_chi ℓ)) =
      -(1 / 2) * qPochhammerInf q q ^ 3 *
        ((2 * π * I)⁻¹ * ∮ t in C(0, r), n65d_kq q t * n65d_K q (n65d_chi ℓ) t) := by
  have hq : ‖q‖ < 1 := hqr.trans hr
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hqr
  set χ := n65d_chi ℓ
  have hB : ∀ m : ℕ, ∀ t ∈ sphere (0 : ℂ) r, ‖n65d_Kt q χ m t‖ ≤
      n65d_KC q χ r r * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / r) / r) ^ m) := by
    intro m t ht
    obtain ⟨htr, _⟩ := n65d_on_sphere hqr hq0 ht
    exact n65d_Kt_bound hq0 hq hr0 hr χ m htr.ge htr.le
  have h3 : 1 / 2 * qPochhammerInf q q * n65d_L q r (n65d_K q χ) =
      -(1 / 2) * qPochhammerInf q q ^ 3 *
        ((2 * π * I)⁻¹ * ∮ t in C(0, r), n65d_kq q t * n65d_K q χ t) := by
    rw [n65d_P81 hq0 hqr hr (n65d_K_contOn hq0 hqr hr χ)]
    ring
  refine ⟨⟨_, n65d_summable_KB hq0 hq hr0 χ r, hB⟩, ?_, h3⟩
  rw [h3, n65d_R_two]
  simp only [n65d_term_two hq0 hqr hr]
  rw [tsum_mul_left, tsum_mul_left]
  congr 2
  obtain ⟨Mk, hMk⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (n65d_kq_contOn hq0 hqr hr)
  have hI := hasSum_circleIntegral_of_bound (f := fun m t ↦ n65d_kq q t * n65d_Kt q χ m t)
    (F := fun t ↦ n65d_kq q t * n65d_K q χ t) (c := 0) hr0.le
    (M := fun m ↦ Mk * (n65d_KC q χ r r * (‖q‖ ^ (m + 1).choose 2 * ((1 + ‖q‖ / r) / r) ^ m)))
    (fun m t ht ↦ ?_) (fun m t ht ↦ ?_) ((n65d_summable_KB hq0 hq hr0 χ r).mul_left Mk)
    (fun t ht ↦ ?_)
  · exact hI.tsum_eq
  · obtain ⟨htr, ht0⟩ := n65d_on_sphere hqr hq0 ht
    exact (n65d_kq_contOn hq0 hqr hr t ht).mul
      (n65d_Kt_contAt hq χ m ht0 (by rw [htr]; exact hr)).continuousWithinAt
  · rw [norm_mul]
    exact mul_le_mul (hMk t ht) (hB m t ht) (norm_nonneg _) ((norm_nonneg _).trans (hMk t ht))
  · obtain ⟨htr, _⟩ := n65d_on_sphere hqr hq0 ht
    refine HasSum.mul_left _ (Summable.hasSum ?_)
    exact Summable.of_norm_bounded (n65d_summable_KB hq0 hq hr0 χ r) fun m ↦
      n65d_Kt_bound hq0 hq hr0 hr χ m htr.ge htr.le

end MockTheta.N65
