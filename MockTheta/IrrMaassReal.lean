module

public import MockTheta.IrrMaassDefs
import Mathlib.Tactic

/-!
# v239 Theorem 254, Steps 2–3: the real side at `Q = x²`, `a = −xˢ`

For `0 < x ≤ 1/2`, `Q = x²`, `b = −x^{s−2}` (`a = Qb = −xˢ`), `z_i = x Qⁱ`:

* `G_a(z; Q)` converges for `|z| < 1` and satisfies `(1 − z) G(z) = (1 − b) + (b − Qz) G(Qz)`
  (v239 Lemma P320 (a)); iterating it gives (2.1) of v239, `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)`;
* given Lemma P320 (b) at general `a` (as the hypothesis `hr`), `R_M(z)` is the series of the
  positive terms `r_m z^m`, `m ≥ 2M + 1`, each at most `1/6` of the previous one at `z = z_M`,
  so `T_0 ≤ R_M(z_M) ≤ (6/5) T_0`; with `W_M = (−x^{s−2})^M (−x^{5−s}; x²)_M` this gives
  `x^{E_s}/64 ≤ |W_M R_M(z_M)| ≤ 64 x^{E_s}` for `s ∈ {3, 4}`;
* `|B_{M,M}| ≤ 4096 (M + 1)`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V239

/-! ### Products `∏ (1 + yᵢ)` -/

lemma re_prod_one_add_mul_le (y : ℕ → ℝ) (h0 : ∀ i, 0 ≤ y i) : ∀ n,
    (∏ i ∈ range n, (1 + y i)) * (1 - ∑ i ∈ range n, y i) ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := re_prod_one_add_mul_le y h0 n
    have hP : 0 ≤ ∏ i ∈ range n, (1 + y i) := prod_nonneg fun i _ ↦ by linarith [h0 i]
    have hS : 0 ≤ ∑ i ∈ range n, y i := sum_nonneg fun i _ ↦ h0 i
    have hy := h0 n
    rw [prod_range_succ, sum_range_succ]
    nlinarith [mul_nonneg hP (mul_nonneg hy hS), mul_nonneg hP (mul_nonneg hy hy)]

lemma re_apoch_ge_one {a Q : ℝ} (ha : a ≤ 0) (hQ : 0 ≤ Q) (k : ℕ) : ∀ n, 1 ≤ apoch a Q k n
  | 0 => by simp [apoch]
  | n + 1 => by
    have ih := re_apoch_ge_one ha hQ k n
    rw [apoch] at ih
    rw [apoch, prod_range_succ]
    have : 0 ≤ -a * Q ^ (k + n) := mul_nonneg (by linarith) (pow_nonneg hQ _)
    exact one_le_mul_of_one_le_of_one_le ih (by nlinarith)

lemma re_apoch_pos {a Q : ℝ} (ha : a ≤ 0) (hQ : 0 ≤ Q) (k n : ℕ) : 0 < apoch a Q k n :=
  lt_of_lt_of_le one_pos (re_apoch_ge_one ha hQ k n)

/-- `(−c Q^k; Q)_n ≤ 3` when `c Q^k ≤ 1/2`, `0 ≤ Q ≤ 1/4`. -/
lemma re_apoch_le_three {c Q : ℝ} (hc : 0 ≤ c) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) {k : ℕ}
    (hck : c * Q ^ k ≤ 1 / 2) (n : ℕ) : apoch (-c) Q k n ≤ 3 := by
  have e : apoch (-c) Q k n = ∏ i ∈ range n, (1 + c * Q ^ k * Q ^ i) := by
    simp only [apoch, pow_add]; exact prod_congr rfl fun i _ ↦ by ring
  have h0 : ∀ i, 0 ≤ c * Q ^ k * Q ^ i := fun i ↦ by positivity
  have h1 := re_prod_one_add_mul_le _ h0 n
  have hg : (∑ i ∈ range n, Q ^ i) * (1 - Q) = 1 - Q ^ n := geom_sum_mul_neg Q n
  have hS : ∑ i ∈ range n, c * Q ^ k * Q ^ i ≤ 2 / 3 := by
    rw [← mul_sum]
    have hs0 : 0 ≤ ∑ i ∈ range n, Q ^ i := sum_nonneg fun i _ ↦ pow_nonneg hQ0 i
    have : ∑ i ∈ range n, Q ^ i ≤ 4 / 3 := by nlinarith [pow_nonneg hQ0 n]
    have hck0 : 0 ≤ c * Q ^ k := by positivity
    nlinarith
  have hP : 0 ≤ ∏ i ∈ range n, (1 + c * Q ^ k * Q ^ i) :=
    prod_nonneg fun i _ ↦ by linarith [h0 i]
  rw [e]; nlinarith

/-! ### The series `G_a(z; Q)` -/

section series

variable {Q b : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (hb : b ≤ 0)
include hQ0 hQ hb

omit hQ in
lemma re_Qb_nonpos : Q * b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hQ0 hb

lemma re_cA_bounds (n : ℕ) :
    0 ≤ qc Q n / apoch (Q * b) Q 0 n ∧ qc Q n / apoch (Q * b) Q 0 n ≤ 1 := by
  have h1 := re_apoch_ge_one (re_Qb_nonpos hQ0 hb) hQ0 0 n
  have q0 := poch_nonneg' hQ0 (by linarith) 1 n
  have q1 := poch_le_one' hQ0 (by linarith) 1 n
  refine ⟨div_nonneg q0 (by linarith), (div_le_one (by linarith)).2 (q1.trans h1)⟩

lemma re_norm_cA_le (z : ℝ) (n : ℕ) :
    ‖qc Q n / apoch (Q * b) Q 0 n * z ^ n‖ ≤ |z| ^ n := by
  obtain ⟨h0, h1⟩ := re_cA_bounds hQ0 hQ hb n
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (by positivity) h1

lemma re_hasSum_GA {z : ℝ} (hz : |z| < 1) :
    HasSum (fun n ↦ qc Q n / apoch (Q * b) Q 0 n * z ^ n) (GA Q (Q * b) z) :=
  (Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg z) hz)
    (re_norm_cA_le hQ0 hQ hb z)).hasSum

omit hQ0 hQ hb in
lemma re_cA_succ (hne : ∀ n, apoch (Q * b) Q 0 n ≠ 0) (n : ℕ) :
    qc Q (n + 1) / apoch (Q * b) Q 0 (n + 1) * (1 - b * Q ^ (n + 1)) =
      qc Q n / apoch (Q * b) Q 0 n * (1 - Q ^ (n + 1)) := by
  have e : apoch (Q * b) Q 0 (n + 1) = apoch (Q * b) Q 0 n * (1 - Q * b * Q ^ (0 + n)) := by
    rw [apoch, prod_range_succ]; rfl
  have h1 := hne n
  have h2 := hne (n + 1)
  rw [e] at h2 ⊢
  have h3 : 1 - Q * b * Q ^ (0 + n) ≠ 0 := fun h ↦ h2 (by rw [h, mul_zero])
  rw [qc_succ]
  field_simp
  rw [zero_add]; ring

omit hQ0 hQ hb in
lemma re_GA_partial (hne : ∀ n, apoch (Q * b) Q 0 n ≠ 0) (z : ℝ) : ∀ L,
    (1 - z) * (∑ n ∈ range L, qc Q n / apoch (Q * b) Q 0 n * z ^ n) - (1 - b) -
      (b - Q * z) * (∑ n ∈ range L, qc Q n / apoch (Q * b) Q 0 n * (Q * z) ^ n) =
      -(qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * z ^ L)
  | 0 => by simp [qc, poch, apoch]
  | L + 1 => by
    have ih := re_GA_partial hne z L
    have hc := re_cA_succ hne L
    simp only [sum_range_succ]
    linear_combination ih + z ^ (L + 1) * hc

/-- **Lemma P320 (a)**: `(1 − z) G(z) = (1 − b) + (b − Qz) G(Qz)`, `a = Qb`. -/
lemma re_GA_func {z : ℝ} (hz : |z| < 1) :
    (1 - z) * GA Q (Q * b) z = (1 - b) + (b - Q * z) * GA Q (Q * b) (Q * z) := by
  have hne : ∀ n, apoch (Q * b) Q 0 n ≠ 0 := fun n ↦
    (re_apoch_pos (re_Qb_nonpos hQ0 hb) hQ0 0 n).ne'
  have hQz : |Q * z| < 1 := by
    rw [abs_mul, abs_of_nonneg hQ0]; nlinarith [abs_nonneg z]
  have t1 := (re_hasSum_GA hQ0 hQ hb hz).tendsto_sum_nat
  have t2 := (re_hasSum_GA hQ0 hQ hb hQz).tendsto_sum_nat
  have hL := ((t1.const_mul (1 - z)).sub_const (1 - b)).sub (t2.const_mul (b - Q * z))
  have hR : Tendsto (fun L ↦ -(qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * z ^ L))
      atTop (𝓝 0) := by
    have hg : Tendsto (fun L : ℕ ↦ (1 - b) * |z| ^ L) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg z) hz).const_mul (1 - b)
    have : Tendsto (fun L ↦ qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * z ^ L) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun L ↦ ?_) hg
      obtain ⟨h0, h1⟩ := re_cA_bounds hQ0 hQ hb L
      have hq1 : 1 ≤ 1 - b * Q ^ L := by nlinarith [pow_nonneg hQ0 L]
      have hq2 : 1 - b * Q ^ L ≤ 1 - b := by
        nlinarith [pow_le_one₀ hQ0 (show Q ≤ 1 by linarith) (n := L)]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith),
        abs_pow]
      calc qc Q L / apoch (Q * b) Q 0 L * (1 - b * Q ^ L) * |z| ^ L
          ≤ 1 * (1 - b) * |z| ^ L := by gcongr
        _ = (1 - b) * |z| ^ L := by ring
    simpa using this.neg
  have := tendsto_nhds_unique (hL.congr fun L ↦ re_GA_partial hne z L) hR
  linear_combination this

end series

/-! ### (2.1) of v239 -/

lemma re_Qb_eq (x : ℝ) {s : ℕ} (hs : 2 ≤ s) : x ^ 2 * -(x ^ (s - 2)) = -(x ^ s) := by
  rw [mul_neg, ← pow_add, show 2 + (s - 2) = s by omega]

/-- The iteration of v239 §2: if `(1 − z_i) g_i = (1 − b) + (b − z_{i+1}) g_{i+1}` then
`W_k g_k = U_k + V_k g_0`. -/
lemma re_iterateA (Q q b : ℝ) (g : ℕ → ℝ)
    (hg : ∀ i, (1 - q * Q ^ i) * g i = (1 - b) + (b - q * Q ^ (i + 1)) * g (i + 1)) :
    ∀ k, WA Q q b k * g k = UA Q q b k + VA Q q b k * g 0
  | 0 => by simp [WA, UA, VA]
  | k + 1 => by
    have ih := re_iterateA Q q b g hg k
    simp only [WA, UA, VA]
    linear_combination (-WA Q q b k) * hg k + (1 - q * Q ^ k) * ih

/-- **(2.1) of v239** at `a = −xˢ`, `Q = x²`: `B_{M,k} ξ − A_{M,k} = W_k R_M(z_k)`. -/
theorem BA_xi_sub_AA {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {s : ℕ} (hs : 3 ≤ s) (M k : ℕ) :
    BA (x ^ 2) x (-(x ^ (s - 2))) M k * GA (x ^ 2) (-(x ^ s)) x -
        AA (x ^ 2) x (-(x ^ (s - 2))) M k =
      WA (x ^ 2) x (-(x ^ (s - 2))) k * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ k) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hb : -(x ^ (s - 2)) ≤ 0 := neg_nonpos.2 (pow_nonneg hx0.le _)
  rw [← re_Qb_eq x (by omega : 2 ≤ s)]
  set b := -(x ^ (s - 2))
  set g : ℕ → ℝ := fun i ↦ GA (x ^ 2) (x ^ 2 * b) (x * (x ^ 2) ^ i)
  have hz : ∀ i, |x * (x ^ 2) ^ i| < 1 := fun i ↦ by
    rw [abs_of_nonneg (by positivity)]
    calc x * (x ^ 2) ^ i ≤ x * 1 := by gcongr; exact pow_le_one₀ hQ0 (by linarith)
      _ < 1 := by linarith
  have hg : ∀ i, (1 - x * (x ^ 2) ^ i) * g i =
      (1 - b) + (b - x * (x ^ 2) ^ (i + 1)) * g (i + 1) := by
    intro i
    have h := re_GA_func hQ0 hQ hb (hz i)
    rw [show x ^ 2 * (x * (x ^ 2) ^ i) = x * (x ^ 2) ^ (i + 1) by ring] at h
    exact h
  have hit := re_iterateA (x ^ 2) x b g hg k
  simp only [g, pow_zero, mul_one] at hit
  rw [BA, AA, RA]
  linear_combination (-(QA (x ^ 2) (x ^ 2 * b) M (x * (x ^ 2) ^ k))) * hit

/-! ### The remainder as a series of positive terms -/

lemma re_apoch_add {R : Type*} [CommRing R] (a Q : R) (k n₁ n₂ : ℕ) :
    apoch a Q k (n₁ + n₂) = apoch a Q k n₁ * apoch a Q (k + n₁) n₂ := by
  rw [apoch, apoch, apoch, prod_range_add]
  congr 1; exact prod_congr rfl fun i _ ↦ by rw [add_assoc]

lemma re_coefA_low {Q a : ℝ} (hne : ∀ k n, apoch a Q k n ≠ 0) {M m j : ℕ} (hj : j ≤ m)
    (hm : m ≤ M) : eA Q a M j * (qc Q (m - j) / apoch a Q 0 (m - j)) =
      eP Q M j * qc Q (m - j) * apoch a Q (m - j) (2 * M - m) := by
  have h1 : apoch a Q 0 (2 * M - j) = apoch a Q 0 (m - j) * apoch a Q (m - j) (2 * M - m) := by
    rw [show 2 * M - j = (m - j) + (2 * M - m) by omega, re_apoch_add, zero_add]
  rw [eA, h1]
  field_simp [hne 0 (m - j)]

lemma re_coefA_high {Q a : ℝ} (hne : ∀ k n, apoch a Q k n ≠ 0) {M m j : ℕ} (hj : j ≤ M)
    (hm : M ≤ m) : eA Q a M j * (qc Q (m - j) / apoch a Q 0 (m - j)) =
      eP Q M j * qc Q (m - j) * apoch a Q M (M - j) * apoch a Q (m - j) j /
        apoch a Q M (m - M) := by
  have h1 : apoch a Q 0 (2 * M - j) = apoch a Q 0 M * apoch a Q M (M - j) := by
    rw [show 2 * M - j = M + (M - j) by omega, re_apoch_add, zero_add]
  have h2 : apoch a Q 0 m = apoch a Q 0 (m - j) * apoch a Q (m - j) j := by
    have := re_apoch_add a Q 0 (m - j) j
    rwa [zero_add, show m - j + j = m by omega] at this
  have h3 : apoch a Q 0 m = apoch a Q 0 M * apoch a Q M (m - M) := by
    have := re_apoch_add a Q 0 M (m - M)
    rwa [zero_add, show M + (m - M) = m by omega] at this
  rw [eA, h1, eq_div_iff (hne M (m - M))]
  calc eP Q M j * (apoch a Q 0 M * apoch a Q M (M - j)) * (qc Q (m - j) / apoch a Q 0 (m - j)) *
        apoch a Q M (m - M) = eP Q M j * qc Q (m - j) * apoch a Q M (M - j) *
          (apoch a Q 0 M * apoch a Q M (m - M)) / apoch a Q 0 (m - j) := by ring
    _ = _ := by rw [← h3, h2]; field_simp [hne 0 (m - j)]

/-- The terms `r_{2M+1+t} z^{2M+1+t}` of `R_M(z)` (Lemma P320 (b) at `a = Qb`). -/
noncomputable def re_TA (Q b : ℝ) (M : ℕ) (z : ℝ) (t : ℕ) : ℝ :=
  apoch b Q 0 M * Q ^ (M * (M + 1)) * qc Q (M + 1 + t) * poch Q (t + 1) M /
    apoch (Q * b) Q M (M + 1 + t) * z ^ (2 * M + 1 + t)

section remainder

variable {Q b : ℝ} (hQ0 : 0 ≤ Q) (hQ : Q ≤ 1 / 4) (hb : b ≤ 0)
include hQ0 hQ hb

/-- Given Lemma P320 (b) (`hr`): `R_M(z) = Σ_t r_{2M+1+t} z^{2M+1+t}`. -/
lemma re_hasSum_TA (hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m)
    (M : ℕ) {z : ℝ} (hz : |z| < 1) : HasSum (re_TA Q b M z) (RA Q (Q * b) M z) := by
  set a := Q * b
  have hne : ∀ k n, apoch a Q k n ≠ 0 := fun k n ↦
    (re_apoch_pos (re_Qb_nonpos hQ0 hb) hQ0 k n).ne'
  have hG := re_hasSum_GA hQ0 hQ hb hz
  set f : ℕ → ℕ → ℝ := fun j m ↦
    if j ≤ m then eA Q a M j * (qc Q (m - j) / apoch a Q 0 (m - j)) * z ^ m else 0
  have hf : ∀ j ∈ range (M + 1), HasSum (f j) (eA Q a M j * z ^ j * GA Q a z) := by
    intro j _
    rw [← hasSum_nat_add_iff' j]
    have h0 : ∑ i ∈ range j, f j i = 0 :=
      sum_eq_zero fun i hi ↦ by simp [f, show ¬ j ≤ i by have := mem_range.1 hi; omega]
    rw [h0, sub_zero]
    have := hG.mul_left (eA Q a M j * z ^ j)
    refine this.congr_fun fun n ↦ ?_
    simp only [f, ite_eq_left (show j ≤ n + j by omega), Nat.add_sub_cancel, pow_add]; ring
  have hQG := hasSum_sum hf
  rw [← sum_mul] at hQG
  have hP : HasSum (fun m ↦ if m < M + 1 then pA Q a M m * z ^ m else 0) (PA Q a M z) := by
    have : HasSum (fun m ↦ if m < M + 1 then pA Q a M m * z ^ m else 0)
        (∑ m ∈ range (M + 1), if m < M + 1 then pA Q a M m * z ^ m else 0) :=
      hasSum_sum_of_ne_finset_zero (fun m hm ↦ by simp only [mem_range] at hm; simp [hm])
    rw [PA]; convert this using 1
    exact sum_congr rfl fun m hm ↦ by simp [mem_range.1 hm]
  have hD := hQG.sub hP
  have hcoef : ∀ m, ∑ j ∈ range (M + 1), f j m -
      (if m < M + 1 then pA Q a M m * z ^ m else 0) =
      if m < M + 1 then 0 else rA Q a M m / apoch a Q M (m - M) * z ^ m := by
    intro m
    simp only [f]
    rw [← sum_filter]
    split_ifs with hm
    · rw [show (range (M + 1)).filter (· ≤ m) = range (m + 1) by
        ext j; simp only [mem_filter, mem_range]; omega, pA, sum_mul, sub_eq_zero]
      exact sum_congr rfl fun j hj ↦ by
        rw [re_coefA_low hne (Nat.lt_succ_iff.1 (mem_range.1 hj)) (by omega)]
    · rw [filter_true_of_mem fun j hj ↦ by have := mem_range.1 hj; omega, sub_zero, rA,
        sum_div, sum_mul]
      exact sum_congr rfl fun j hj ↦ by
        rw [re_coefA_high hne (Nat.lt_succ_iff.1 (mem_range.1 hj)) (by omega)]
  rw [RA, QA]
  simp_rw [hcoef] at hD
  have h0 : ∑ i ∈ range (M + 1),
      (if i < M + 1 then (0 : ℝ) else rA Q a M i / apoch a Q M (i - M) * z ^ i) = 0 :=
    sum_eq_zero fun i hi ↦ ite_eq_left (mem_range.1 hi)
  rw [← hasSum_nat_add_iff' (M + 1), h0, sub_zero] at hD
  have h1 : ∑ n ∈ range M, (if n + (M + 1) < M + 1 then (0 : ℝ) else
      rA Q a M (n + (M + 1)) / apoch a Q M (n + (M + 1) - M) * z ^ (n + (M + 1))) = 0 :=
    sum_eq_zero fun n hn ↦ by
      rw [ite_eq_right (by omega), hr Q b M _ (by omega), add_comm n (M + 1), Sc_eq,
        ite_eq_left (mem_range.1 hn), mul_zero, zero_div, zero_mul]
  rw [← hasSum_nat_add_iff' M, h1, sub_zero] at hD
  refine hD.congr_fun fun t ↦ ?_
  rw [ite_eq_right (by omega), hr Q b M _ (by omega),
    show t + M + (M + 1) = M + 1 + (M + t) by omega, Sc_eq, ite_eq_right (by omega), re_TA,
    show M + t + 1 = M + 1 + t by omega, show M + 1 + t - M = t + 1 by omega,
    show M + 1 + (M + t) - M = M + 1 + t by omega,
    show M + 1 + (M + t) = 2 * M + 1 + t by omega]
  ring

lemma re_TA_nonneg (M : ℕ) {z : ℝ} (hz : 0 ≤ z) (t : ℕ) : 0 ≤ re_TA Q b M z t := by
  have h1 := re_apoch_ge_one hb hQ0 0 M
  have h2 := re_apoch_pos (re_Qb_nonpos hQ0 hb) hQ0 M (M + 1 + t)
  have h3 := poch_nonneg' hQ0 (by linarith) 1 (M + 1 + t)
  have h4 := poch_nonneg' hQ0 (by linarith) (t + 1) M
  unfold re_TA qc at *
  positivity

lemma re_TA_succ_le (M : ℕ) {z : ℝ} (hz : 0 ≤ z) (t : ℕ) :
    re_TA Q b M z (t + 1) * (1 - Q ^ (t + 1)) ≤ re_TA Q b M z t * z := by
  set a := Q * b
  have hQ1 : Q ≤ 1 := by linarith
  have hK : 0 ≤ apoch b Q 0 M * Q ^ (M * (M + 1)) :=
    mul_nonneg (by linarith [re_apoch_ge_one hb hQ0 0 M]) (pow_nonneg hQ0 _)
  have e1 : qc Q (M + 1 + (t + 1)) = qc Q (M + 1 + t) * (1 - Q ^ (M + 1 + t + 1)) := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, qc_succ]
  have e2 : poch Q (t + 1 + 1) M * (1 - Q ^ (t + 1)) =
      poch Q (t + 1) M * (1 - Q ^ (t + 1 + M)) := by
    have a1 := poch_add Q (t + 1) 1 M
    have b1 := poch_add Q (t + 1) M 1
    rw [add_comm 1 M] at a1
    simp only [poch, range_one, prod_singleton, add_zero] at a1 b1
    simp only [poch]
    linear_combination b1 - a1
  have e3 : apoch a Q M (M + 1 + (t + 1)) =
      apoch a Q M (M + 1 + t) * (1 - a * Q ^ (M + (M + 1 + t))) := by
    rw [show M + 1 + (t + 1) = M + 1 + t + 1 by omega, apoch, prod_range_succ]; rfl
  have hD := re_apoch_pos (re_Qb_nonpos hQ0 hb) hQ0 M (M + 1 + t)
  have hf : 1 ≤ 1 - a * Q ^ (M + (M + 1 + t)) := by
    have : a * Q ^ (M + (M + 1 + t)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (re_Qb_nonpos hQ0 hb) (pow_nonneg hQ0 _)
    linarith
  have hq0 := poch_nonneg' hQ0 (by linarith) 1 (M + 1 + t)
  have hp0 := poch_nonneg' hQ0 (by linarith) (t + 1) M
  have hu1 : 0 ≤ 1 - Q ^ (M + 1 + t + 1) := sub_nonneg.2 (pow_le_one₀ hQ0 hQ1)
  have hu1' : 1 - Q ^ (M + 1 + t + 1) ≤ 1 := by linarith [pow_nonneg hQ0 (M + 1 + t + 1)]
  have hu2 : 0 ≤ 1 - Q ^ (t + 1 + M) := sub_nonneg.2 (pow_le_one₀ hQ0 hQ1)
  have hu2' : 1 - Q ^ (t + 1 + M) ≤ 1 := by linarith [pow_nonneg hQ0 (t + 1 + M)]
  unfold re_TA
  rw [e1, e3, show 2 * M + 1 + (t + 1) = 2 * M + 1 + t + 1 by omega, pow_succ]
  set K := apoch b Q 0 M * Q ^ (M * (M + 1))
  set q0 := qc Q (M + 1 + t)
  set u1 := 1 - Q ^ (M + 1 + t + 1)
  set p0 := poch Q (t + 1) M
  set u2 := 1 - Q ^ (t + 1 + M)
  set D := apoch a Q M (M + 1 + t)
  set f := 1 - a * Q ^ (M + (M + 1 + t))
  set w := z ^ (2 * M + 1 + t)
  have hw : 0 ≤ w := pow_nonneg hz _
  have hX : K * q0 * u1 * (p0 * u2) / (D * f) ≤ K * q0 * p0 / D := by
    rw [div_le_div_iff₀ (mul_pos hD (by linarith)) hD]
    have hu : u1 * u2 ≤ f := by nlinarith
    have hKqp : 0 ≤ K * q0 * p0 * D := mul_nonneg (mul_nonneg (mul_nonneg hK hq0) hp0) hD.le
    calc K * q0 * u1 * (p0 * u2) * D = K * q0 * p0 * D * (u1 * u2) := by ring
      _ ≤ K * q0 * p0 * D * f := mul_le_mul_of_nonneg_left hu hKqp
      _ = K * q0 * p0 * (D * f) := by ring
  calc K * (q0 * u1) * poch Q (t + 1 + 1) M / (D * f) * (w * z) * (1 - Q ^ (t + 1))
      = K * q0 * u1 * (poch Q (t + 1 + 1) M * (1 - Q ^ (t + 1))) / (D * f) * (w * z) := by
        ring
    _ = K * q0 * u1 * (p0 * u2) / (D * f) * (w * z) := by rw [e2]
    _ ≤ K * q0 * p0 / D * (w * z) := mul_le_mul_of_nonneg_right hX (mul_nonneg hw hz)
    _ = K * q0 * p0 / D * w * z := by ring

lemma re_TA_le_geom (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 8) :
    ∀ t, re_TA Q b M z t ≤ re_TA Q b M z 0 * (1 / 6) ^ t
  | 0 => by simp
  | t + 1 => by
    have ih := re_TA_le_geom M hz0 hz t
    have h1 := re_TA_succ_le hQ0 hQ hb M hz0 t
    have h2 := re_TA_nonneg hQ0 hQ hb M hz0 (t + 1)
    have h3 := re_TA_nonneg hQ0 hQ hb M hz0 t
    have hq : Q ^ (t + 1) ≤ 1 / 4 :=
      (pow_le_of_le_one hQ0 (by linarith) (by omega)).trans hQ
    have h4 : re_TA Q b M z (t + 1) * (3 / 4) ≤ re_TA Q b M z t / 8 := by nlinarith
    rw [pow_succ]; nlinarith

/-- `T_0 ≤ R_M(z) ≤ (6/5) T_0` for `0 ≤ z ≤ 1/8`. -/
lemma re_RA_bounds (hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m)
    (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 8) :
    re_TA Q b M z 0 ≤ RA Q (Q * b) M z ∧ RA Q (Q * b) M z ≤ 6 / 5 * re_TA Q b M z 0 := by
  have hR := re_hasSum_TA hQ0 hQ hb hr M (z := z) (by rw [abs_of_nonneg hz0]; linarith)
  have hR1 := (hasSum_nat_add_iff' 1).2 hR
  simp only [range_one, sum_singleton] at hR1
  have hg : HasSum (fun t ↦ re_TA Q b M z 0 * (1 / 6) ^ (t + 1)) (re_TA Q b M z 0 / 5) := by
    have := (hasSum_geometric_of_lt_one (r := (1 / 6 : ℝ)) (by norm_num) (by norm_num)).mul_left
      (re_TA Q b M z 0 * (1 / 6))
    convert this using 1
    · ext t; ring
    · norm_num; ring
  have hle := hasSum_le (fun t ↦ re_TA_le_geom hQ0 hQ hb M hz0 hz (t + 1)) hR1 hg
  have hge := hR1.nonneg fun t ↦ re_TA_nonneg hQ0 hQ hb M hz0 (t + 1)
  constructor <;> linarith

end remainder

/-! ### The sizes at `Q = x²`, `a = −xˢ`, `s ∈ {3, 4}` -/

lemma re_WA_eq (Q x c d : ℝ) (h : ∀ i : ℕ, -d - x * Q ^ (i + 1) = -d * (1 + c * Q ^ i)) :
    ∀ M, WA Q x (-d) M = (-d) ^ M * apoch (-c) Q 0 M
  | 0 => by simp [WA, apoch]
  | M + 1 => by
    rw [WA, re_WA_eq Q x c d h M, h M]
    simp only [apoch, prod_range_succ, zero_add]
    ring

lemma re_pow_small {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) : x ^ n ≤ 1 / 2 :=
  (pow_le_of_le_one hx0.le (by linarith) (by omega)).trans hx

/-- `x^{E_s}/64 ≤ |W_M R_M(z_M)| ≤ 64 x^{E_s}` (v239 Theorem 254, Step 3), given Lemma P320 (b)
at general `a` (`hr`). -/
theorem WA_RA_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {s M : ℕ} (hs : s = 3 ∨ s = 4)
    (hM : 1 ≤ M)
    (hr : ∀ (Q b : ℝ) (M m : ℕ), M ≤ m → rA Q (Q * b) M m = apoch b Q 0 M * Sc Q M m) :
    x ^ Es s M / 64 ≤
        |WA (x ^ 2) x (-(x ^ (s - 2))) M * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ M)| ∧
      |WA (x ^ 2) x (-(x ^ (s - 2))) M * RA (x ^ 2) (-(x ^ s)) M (x * (x ^ 2) ^ M)| ≤
        64 * x ^ Es s M := by
  have hs3 : 3 ≤ s := by omega
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQ1 : x ^ 2 ≤ 1 / 2 := by linarith
  have hb : -(x ^ (s - 2)) ≤ 0 := neg_nonpos.2 (pow_nonneg hx0.le _)
  rw [← re_Qb_eq x (by omega : 2 ≤ s)]
  set z := x * (x ^ 2) ^ M
  have hz0 : 0 ≤ z := by positivity
  have hz : z ≤ 1 / 8 := by
    have : (x ^ 2) ^ M ≤ x ^ 2 := pow_le_of_le_one hQ0 (by linarith) (by omega)
    calc z ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
      _ ≤ 1 / 2 * (1 / 4) := by gcongr
      _ ≤ 1 / 8 := by norm_num
  obtain ⟨hR1, hR2⟩ := re_RA_bounds hQ0 hQ hb hr M hz0 hz
  -- `W_M`
  have hW := re_WA_eq (x ^ 2) x (x ^ (5 - s)) (x ^ (s - 2)) (fun i ↦ by
    rcases hs with rfl | rfl <;> norm_num <;> ring) M
  set P := apoch (-(x ^ (5 - s))) (x ^ 2) 0 M
  have hP1 : 1 ≤ P := re_apoch_ge_one (neg_nonpos.2 (pow_nonneg hx0.le _)) hQ0 0 M
  have hP3 : P ≤ 3 := re_apoch_le_three (pow_nonneg hx0.le _) hQ0 hQ
    (by rw [pow_zero, mul_one]; exact re_pow_small hx0 hx (by omega)) M
  -- `T_0`
  set F := apoch (-(x ^ (s - 2))) (x ^ 2) 0 M * qc (x ^ 2) (M + 1) * qc (x ^ 2) M /
    apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1)
  set core := (x ^ 2) ^ (M * (M + 1)) * z ^ (2 * M + 1)
  have hT : re_TA (x ^ 2) (-(x ^ (s - 2))) M z 0 = F * core := by
    simp only [re_TA, F, core, add_zero, zero_add, qc]; ring
  have hcore : 0 ≤ core := by positivity
  have hA1 := re_apoch_ge_one hb hQ0 0 M
  have hA3 : apoch (-(x ^ (s - 2))) (x ^ 2) 0 M ≤ 3 := re_apoch_le_three (pow_nonneg hx0.le _) hQ0
    hQ (by rw [pow_zero, mul_one]; exact re_pow_small hx0 hx (by omega)) M
  have hD1 := re_apoch_ge_one (re_Qb_nonpos hQ0 hb) hQ0 M (M + 1)
  have hD3 : apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1) ≤ 3 := by
    rw [mul_neg]
    refine re_apoch_le_three (by positivity) hQ0 hQ ?_ (M + 1)
    have h1 : (x ^ 2) ^ M ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    have h2 : x ^ 2 * x ^ (s - 2) ≤ 1 / 2 := by
      have := re_pow_small hx0 hx (n := s - 2) (by omega)
      nlinarith [pow_nonneg hx0.le (s - 2)]
    nlinarith [pow_nonneg hQ0 M, mul_nonneg hQ0 (pow_nonneg hx0.le (s - 2))]
  have hq1 := qc_ge hQ0 hQ1 (M + 1)
  have hq2 := qc_ge hQ0 hQ1 M
  have hq1' := poch_le_one' hQ0 hQ1 1 (M + 1)
  have hq2' := poch_le_one' hQ0 hQ1 1 M
  have hDpos : 0 < apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) M (M + 1) := by linarith
  have hF1 : 1 / 48 ≤ F := by
    simp only [F]
    rw [le_div_iff₀ hDpos]
    have : 1 / 16 ≤ qc (x ^ 2) (M + 1) * qc (x ^ 2) M := by nlinarith
    nlinarith
  have hF3 : F ≤ 3 := by
    simp only [F]
    rw [div_le_iff₀ hDpos]
    have : qc (x ^ 2) (M + 1) * qc (x ^ 2) M ≤ 1 := by
      unfold qc at *; nlinarith
    have : 0 ≤ qc (x ^ 2) (M + 1) * qc (x ^ 2) M := mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- the exponent
  have hexp : x ^ ((s - 2) * M) * core = x ^ Es s M := by
    simp only [core, z]
    rcases hs with rfl | rfl <;> simp only [Es] <;> ring
  have hWabs : |WA (x ^ 2) x (-(x ^ (s - 2))) M| = x ^ ((s - 2) * M) * P := by
    rw [hW, abs_mul, abs_pow, abs_neg, abs_of_nonneg (pow_nonneg hx0.le _),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ P), ← pow_mul]
  have hRpos : 0 ≤ RA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z := by
    rw [hT] at hR1; nlinarith
  set R := RA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z
  set A := x ^ ((s - 2) * M)
  rw [abs_mul, hWabs, abs_of_nonneg hRpos]
  rw [hT] at hR1 hR2
  have hxe : 0 ≤ A := pow_nonneg hx0.le _
  have hFc1 : core / 48 ≤ F * core := by nlinarith
  have hFc3 : F * core ≤ 3 * core := mul_le_mul_of_nonneg_right hF3 hcore
  have hPR1 : core / 48 ≤ P * R := by nlinarith
  have hPR3 : P * R ≤ 54 / 5 * core := by nlinarith
  have hl := mul_le_mul_of_nonneg_left hPR1 hxe
  have hu := mul_le_mul_of_nonneg_left hPR3 hxe
  have hE : 0 ≤ A * core := by rw [hexp]; exact pow_nonneg hx0.le _
  rw [← hexp]
  constructor
  · calc A * core / 64 ≤ A * (core / 48) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_left hE (by norm_num) (by norm_num)
      _ ≤ A * P * R := by rw [mul_assoc]; exact hl
  · calc A * P * R = A * (P * R) := by ring
      _ ≤ A * (54 / 5 * core) := hu
      _ = 54 / 5 * (A * core) := by ring
      _ ≤ 64 * (A * core) := by linarith

lemma re_VA_bounds {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) (b : ℝ) :
    ∀ k, 0 ≤ VA (x ^ 2) x b k ∧ VA (x ^ 2) x b k ≤ 1
  | 0 => by simp [VA]
  | k + 1 => by
    obtain ⟨h0, h1⟩ := re_VA_bounds hx0 hx b k
    have hp : x * (x ^ 2) ^ k ≤ 1 / 2 := by
      have : (x ^ 2) ^ k ≤ 1 := pow_le_one₀ (sq_nonneg x) (by nlinarith)
      nlinarith
    have hp0 : 0 ≤ x * (x ^ 2) ^ k := by positivity
    rw [VA]
    constructor <;> nlinarith

/-- `|B_{M,M}| ≤ 4096 (M + 1)` at `Q = x²`, `a = −xˢ`. -/
theorem abs_BA_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {s M : ℕ} (_hs : s = 3 ∨ s = 4) :
    |BA (x ^ 2) x (-(x ^ (s - 2))) M M| ≤ 4096 * (M + 1) := by
  have hQ0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hQ : x ^ 2 ≤ 1 / 4 := by nlinarith
  have hQa : |x ^ 2| ≤ 1 / 2 := by rw [abs_of_nonneg hQ0]; linarith
  obtain ⟨hV0, hV1⟩ := re_VA_bounds hx0 hx (-(x ^ (s - 2))) M
  set z := x * (x ^ 2) ^ M
  have hz : |z| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    have : (x ^ 2) ^ M ≤ 1 := pow_le_one₀ hQ0 (by linarith)
    nlinarith
  have hc : x ^ 2 * x ^ (s - 2) ≤ 1 / 2 := by
    have : x ^ (s - 2) ≤ 1 := pow_le_one₀ hx0.le (by linarith)
    nlinarith [pow_nonneg hx0.le (s - 2)]
  have he : ∀ j ∈ range (M + 1),
      |eA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M j * z ^ j| ≤ 768 := fun j hj ↦ by
    have hj' := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [abs_mul, abs_pow, eA, abs_mul]
    have h1 := abs_eP_le hQa hj'
    have h2 := re_apoch_ge_one (re_Qb_nonpos hQ0 (neg_nonpos.2 (pow_nonneg hx0.le (s - 2)))) hQ0 0
      (2 * M - j)
    have h3 : apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 (2 * M - j) ≤ 3 := by
      rw [mul_neg]
      exact re_apoch_le_three (by positivity) hQ0 hQ (by rw [pow_zero, mul_one]; exact hc) _
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 _)]
    calc |eP (x ^ 2) M j| * apoch (x ^ 2 * -(x ^ (s - 2))) (x ^ 2) 0 (2 * M - j) * |z| ^ j
        ≤ 256 * 3 * 1 := by
          gcongr
          · exact pow_le_one₀ (abs_nonneg z) hz
      _ = 768 := by norm_num
  have hQA : |QA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z| ≤ 768 * (M + 1) := by
    unfold QA
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum he).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  rw [BA, abs_mul, abs_of_nonneg hV0]
  have : (0 : ℝ) ≤ M := M.cast_nonneg
  nlinarith [abs_nonneg (QA (x ^ 2) (x ^ 2 * -(x ^ (s - 2))) M z)]

end MockTheta.V239
