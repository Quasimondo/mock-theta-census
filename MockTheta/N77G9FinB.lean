module

public import MockTheta.N77G9CV
public import MockTheta.N77XProp32
import RogersRamanujan.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Finite Bailey identities for the `y`-deformations of `F₁` and `F₃`

For `y ∈ ℂ` put `W(y; r) = ∏_{i=1}^{r}(1 − y/qⁱ)/(y; q)_{r+1}` and
`W₃(y; r) = ∏_{i=1}^{r+1}(1 − y/qⁱ)/(y; q)_{r+1}`. For `0 < |q| < 1` and `y = q^{N+1}`:

* `n77_g9_fin1`: `Σ_{n≤N} ∏_{i=1}^{n}(y − qⁱ)(q)_n H_n(k, ℓ; 0; q) = Σ_{r≤N} T_r W(y; r)` with
  `T_r = (1 − q)(−1)^r q^{r(r+1)/2}α_r` (`α` of Lemma 3.1 (3.3), `N75.n75_l_alpha`);
* `n77_g9_fin3`: `Σ_{n<N} ∏_{i=1}^{n+1}(y − qⁱ)(q)_n H_{n+1}(k, ℓ; 1; q) = Σ_{r<N} T³_r W₃(y; r)`
  with `T³_r = (−1)^{r+1}q^{(r+1)(r+2)/2}α¹_{r+1}/(1 − q^{r+1})` (`N75.n75_l_alpha1`).

At `y = 0` the left sides are the partial sums of `F₁`, `F₃` and `W(0; r) = W₃(0; r) = 1`. The inner
sums are the `q`-Chu–Vandermonde sum `n77_g9_cv` (`n77_g9_inner`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

/-- `W(y; r) = ∏_{i=1}^{r}(1 − y/qⁱ)/(y; q)_{r+1}`. -/
def n77_g9_W (q y : ℂ) (r : ℕ) : ℂ :=
  (∏ i ∈ range r, (1 - y / q ^ (i + 1))) / (y; q)_(r + 1)

/-- `W₃(y; r) = ∏_{i=1}^{r+1}(1 − y/qⁱ)/(y; q)_{r+1}`. -/
def n77_g9_W3 (q y : ℂ) (r : ℕ) : ℂ :=
  (∏ i ∈ range (r + 1), (1 - y / q ^ (i + 1))) / (y; q)_(r + 1)

/-- The Hecke term `T_r = (1 − q)(−1)^r q^{r(r+1)/2}α_r` of `F₁`. -/
def n77_g9_T1 (k ℓ : ℕ) (q : ℂ) (r : ℕ) : ℂ :=
  (1 - q) * ((-1) ^ r * q ^ ((r + 1).choose 2) * N75.n75_l_alpha q k ℓ r)

/-- The Hecke term `T³_r = (−1)^{r+1}q^{(r+1)(r+2)/2}α¹_{r+1}/(1 − q^{r+1})` of `F₃`. -/
def n77_g9_T3 (k ℓ : ℕ) (q : ℂ) (r : ℕ) : ℂ :=
  (-1) ^ (r + 1) * q ^ ((r + 2).choose 2) * N75.n75_l_alpha1 q k ℓ (r + 1) / (1 - q ^ (r + 1))

/-- The `y`-deformed term `∏_{i=1}^{n}(y − qⁱ)(q)_n H_n(k, ℓ; 0; q)` of `F₁`. -/
def n77_g9_u1 (k ℓ : ℕ) (q y : ℂ) (n : ℕ) : ℂ :=
  (∏ i ∈ range n, (y - q ^ (i + 1))) * (q; q)_n * N6.n6_t278_H q k ℓ 0 n

/-- The `y`-deformed term `∏_{i=1}^{n+1}(y − qⁱ)(q)_n H_{n+1}(k, ℓ; 1; q)` of `F₃`. -/
def n77_g9_u3 (k ℓ : ℕ) (q y : ℂ) (n : ℕ) : ℂ :=
  (∏ i ∈ range (n + 1), (y - q ^ (i + 1))) * (q; q)_n * N6.n6_t278_H q k ℓ 1 (n + 1)

lemma n77_g9_poch_ne {a q : ℂ} (ha : ‖a‖ < 1) (hq : ‖q‖ ≤ 1) (n : ℕ) : (a; q)_n ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h
  have h1 : a * q ^ i = 1 := by linear_combination -h
  have h2 : ‖a * q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hq)) ha
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

lemma n77_g9_qq_ne {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) : (q; q)_n ≠ 0 :=
  n77_g9_poch_ne hq hq.le n

/-- `(q^{a+1}; q)_j = (q)_{a+j}/(q)_a`. -/
lemma n77_g9_shift {q : ℂ} (hq : ‖q‖ < 1) (a j : ℕ) :
    (q ^ (a + 1); q)_j = (q; q)_(a + j) / (q; q)_a := by
  rw [qPochhammer_add', eq_div_iff (n77_g9_qq_ne hq a), pow_succ']
  ring

/-- The inner sum: `Σ_{j≤M} (−1)ʲq^{j(j−1)/2+(R+1)j}(q)_{s+j}/((q)_j(q)_{M−j}(q)_{s+R+1+j})
= (q)_s(q)_{R+M}/((q)_R(q)_M(q)_{s+R+1+M})`. -/
lemma n77_g9_inner {q : ℂ} (hq : ‖q‖ < 1) (s R M : ℕ) :
    ∑ j ∈ range (M + 1), (-1) ^ j * q ^ (j.choose 2 + (R + 1) * j) * (q; q)_(s + j) /
      ((q; q)_j * (q; q)_(M - j) * (q; q)_(s + R + 1 + j)) =
    (q; q)_s * (q; q)_(R + M) / ((q; q)_R * (q; q)_M * (q; q)_(s + R + 1 + M)) := by
  have h := n77_g9_cv q (q ^ (s + 1)) (q ^ (R + 1)) M
  have hne := n77_g9_qq_ne hq
  rw [n77_g9_shift hq] at h
  have hz : ∀ j ≤ M, (q ^ (s + 1) * q ^ (R + 1) * q ^ j; q)_(M - j) =
      (q; q)_(s + R + 1 + M) / (q; q)_(s + R + 1 + j) := fun j hj ↦ by
    rw [show q ^ (s + 1) * q ^ (R + 1) * q ^ j = q ^ ((s + R + 1 + j) + 1) by ring,
      n77_g9_shift hq, show s + R + 1 + j + (M - j) = s + R + 1 + M by omega]
  have hc : ∀ j ≤ M, qChoose q M j = (q; q)_M / ((q; q)_j * (q; q)_(M - j)) := fun j hj ↦ by
    rw [eq_div_iff (mul_ne_zero (hne _) (hne _)), ← mul_assoc,
      qChoose_mul_qPochhammer_mul_qPochhammer hj]
  have hs : ∀ j ∈ range (M + 1), qChoose q M j * ((-1) ^ j * q ^ j.choose 2) *
      (q ^ (R + 1)) ^ j * (q ^ (s + 1); q)_j * (q ^ (s + 1) * q ^ (R + 1) * q ^ j; q)_(M - j) =
      ((q; q)_M * (q; q)_(s + R + 1 + M) / (q; q)_s) *
      ((-1) ^ j * q ^ (j.choose 2 + (R + 1) * j) * (q; q)_(s + j) /
        ((q; q)_j * (q; q)_(M - j) * (q; q)_(s + R + 1 + j))) := fun j hj ↦ by
    have hj' : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [hz j hj', hc j hj', n77_g9_shift hq, ← pow_mul, pow_add]
    have := hne j; have := hne (M - j); have := hne (s + R + 1 + j); have := hne s
    field_simp
  rw [sum_congr rfl hs, ← mul_sum] at h
  have := hne M; have := hne (s + R + 1 + M); have := hne s; have := hne R
  field_simp at h ⊢
  linear_combination h

/-- `∏_{i<n}(q^{N+1} − q^{i+1}) = (−1)ⁿq^{n(n+1)/2}(q)_N/(q)_{N−n}` for `n ≤ N`. -/
lemma n77_g9_P_fin {q : ℂ} (hq : ‖q‖ < 1) {N n : ℕ} (hn : n ≤ N) :
    ∏ i ∈ range n, (q ^ (N + 1) - q ^ (i + 1)) =
      (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_N / (q; q)_(N - n) := by
  induction n with
  | zero => simp [div_self (n77_g9_qq_ne hq N)]
  | succ n ih =>
    rw [prod_range_succ, ih (by omega)]
    have e : (q; q)_(N - n) = (q; q)_(N - (n + 1)) * (1 - q * q ^ (N - (n + 1))) := by
      rw [← qPochhammer_succ']; congr 1; omega
    have hN : q ^ (N + 1) = q ^ (n + 1) * (q * q ^ (N - (n + 1))) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [e, hN, Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]
    have h1 := n77_g9_qq_ne hq (N - (n + 1))
    have h2 : (1 - q * q ^ (N - (n + 1))) ≠ 0 := by
      intro h0
      have := n77_g9_qq_ne hq (N - n)
      rw [e, h0, mul_zero] at this
      exact this rfl
    field_simp
    ring

/-- `∏_{i<r}(1 − q^{N+1}/q^{i+1}) = (q)_N/(q)_{N−r}` for `r ≤ N`. -/
lemma n77_g9_num_fin {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N r : ℕ} (hr : r ≤ N) :
    ∏ i ∈ range r, (1 - q ^ (N + 1) / q ^ (i + 1)) = (q; q)_N / (q; q)_(N - r) := by
  have h := n77_g9_P_fin hq hr
  have hp : ∏ i ∈ range r, (q ^ (N + 1) - q ^ (i + 1)) =
      (∏ i ∈ range r, (-q ^ (i + 1))) * ∏ i ∈ range r, (1 - q ^ (N + 1) / q ^ (i + 1)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_
    have : q ^ (i + 1) ≠ 0 := pow_ne_zero _ hq0
    field_simp
    ring
  have hneg : ∏ i ∈ range r, (-q ^ (i + 1)) = (-1) ^ r * q ^ ((r + 1).choose 2) := by
    have := N19.n19_hk_prod_neg_pow q (r + 1)
    rw [prod_range_succ', pow_zero] at this
    linear_combination -this
  rw [hp, hneg] at h
  have h0 : (-1 : ℂ) ^ r * q ^ ((r + 1).choose 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hq0)
  have := n77_g9_qq_ne hq (N - r)
  apply mul_left_cancel₀ h0
  rw [h]
  field_simp

/-- `W(q^{N+1}; r) = (q)_N²/((q)_{N−r}(q)_{N+r+1})` for `r ≤ N`. -/
lemma n77_g9_W_fin {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N r : ℕ} (hr : r ≤ N) :
    n77_g9_W q (q ^ (N + 1)) r = (q; q)_N ^ 2 / ((q; q)_(N - r) * (q; q)_(N + r + 1)) := by
  rw [n77_g9_W, n77_g9_num_fin hq0 hq hr, n77_g9_shift hq,
    show N + (r + 1) = N + r + 1 by ring]
  have := n77_g9_qq_ne hq N; have := n77_g9_qq_ne hq (N - r)
  have := n77_g9_qq_ne hq (N + r + 1)
  field_simp

/-- `W(q^{N+1}; r) = 0` for `r > N`. -/
lemma n77_g9_W_zero {q : ℂ} (hq0 : q ≠ 0) {N r : ℕ} (hr : N < r) :
    n77_g9_W q (q ^ (N + 1)) r = 0 := by
  rw [n77_g9_W, prod_eq_zero (mem_range.mpr hr), zero_div]
  rw [div_self (pow_ne_zero _ hq0), sub_self]

/-- `W₃(q^{N+1}; r) = 0` for `r ≥ N`. -/
lemma n77_g9_W3_zero {q : ℂ} (hq0 : q ≠ 0) {N r : ℕ} (hr : N ≤ r) :
    n77_g9_W3 q (q ^ (N + 1)) r = 0 := by
  rw [n77_g9_W3, prod_eq_zero (mem_range.mpr (by omega : N < r + 1)), zero_div]
  rw [div_self (pow_ne_zero _ hq0), sub_self]

/-- `W₃(q^{N+1}; r) = (q)_N²/((q)_{N−r−1}(q)_{N+r+1})` for `r < N`. -/
lemma n77_g9_W3_fin {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {N r : ℕ} (hr : r < N) :
    n77_g9_W3 q (q ^ (N + 1)) r =
      (q; q)_N ^ 2 / ((q; q)_(N - (r + 1)) * (q; q)_(N + r + 1)) := by
  rw [n77_g9_W3, n77_g9_num_fin hq0 hq hr, n77_g9_shift hq,
    show N + (r + 1) = N + r + 1 by ring]
  have := n77_g9_qq_ne hq N; have := n77_g9_qq_ne hq (N - (r + 1))
  have := n77_g9_qq_ne hq (N + r + 1)
  field_simp

lemma n77_g9_W_y0 (q : ℂ) (r : ℕ) : n77_g9_W q 0 r = 1 := by
  simp [n77_g9_W, qPochhammer_zero_fst]

lemma n77_g9_W3_y0 (q : ℂ) (r : ℕ) : n77_g9_W3 q 0 r = 1 := by
  simp [n77_g9_W3, qPochhammer_zero_fst]

lemma n77_g9_u1_y0 (k ℓ : ℕ) (q : ℂ) (n : ℕ) :
    n77_g9_u1 k ℓ q 0 n =
      (-1) ^ n * q ^ ((n + 1).choose 2) * (q; q)_n * N6.n6_t278_H q k ℓ 0 n := by
  have := N19.n19_hk_prod_neg_pow q (n + 1)
  rw [prod_range_succ', pow_zero] at this
  have h' : ∏ i ∈ range n, (0 - q ^ (i + 1)) = (-1) ^ n * q ^ ((n + 1).choose 2) := by
    simp only [zero_sub]
    linear_combination -this
  rw [n77_g9_u1, h']

lemma n77_g9_u3_y0 (k ℓ : ℕ) (q : ℂ) (n : ℕ) :
    n77_g9_u3 k ℓ q 0 n =
      (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) * (q; q)_n * N6.n6_t278_H q k ℓ 1 (n + 1) := by
  have := N19.n19_hk_prod_neg_pow q (n + 2)
  rw [prod_range_succ', pow_zero] at this
  have h' : ∏ i ∈ range (n + 1), (0 - q ^ (i + 1)) = (-1) ^ (n + 1) * q ^ ((n + 2).choose 2) := by
    simp only [zero_sub]
    linear_combination -this
  rw [n77_g9_u3, h']

/-- **Finite Bailey identity for `F₁`** at `y = q^{N+1}`. -/
theorem n77_g9_fin1 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N : ℕ) :
    ∑ n ∈ range (N + 1), n77_g9_u1 k ℓ q (q ^ (N + 1)) n =
      ∑ r ∈ range (N + 1), n77_g9_T1 k ℓ q r * n77_g9_W q (q ^ (N + 1)) r := by
  have hne := n77_g9_qq_ne hq
  have hpair := N75.n75_l_pairQ (N75.n75_l_gen hq0 hq) k ℓ h1 h2
  simp_rw [n77_g9_u1, hpair, mul_sum]
  rw [sum_triangle_reindex]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrN : r ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hin := n77_g9_inner hq r r (N - r)
  rw [show r + (N - r) = N by omega, show r + r + 1 + (N - r) = N + r + 1 by omega] at hin
  have hs : ∀ j ∈ range (N - r + 1),
      (∏ i ∈ range (r + j), (q ^ (N + 1) - q ^ (i + 1))) * (q; q)_(r + j) *
        (N75.n75_l_alpha q k ℓ r / ((q; q)_(r + j - r) * (q * q; q)_(r + j + r))) =
      (N75.n75_l_alpha q k ℓ r * ((-1) ^ r * q ^ ((r + 1).choose 2) * (1 - q) * (q; q)_N)) *
        ((-1) ^ j * q ^ (j.choose 2 + (r + 1) * j) * (q; q)_(r + j) /
          ((q; q)_j * (q; q)_(N - r - j) * (q; q)_(r + r + 1 + j))) := fun j hj ↦ by
    have hj : j ≤ N - r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [n77_g9_P_fin hq (by omega : r + j ≤ N), show r + j - r = j by omega,
      show N - (r + j) = N - r - j by omega]
    have hqq : (q; q)_(r + r + 1 + j) = (1 - q) * (q * q; q)_(r + j + r) := by
      rw [show r + r + 1 + j = (r + j + r) + 1 by ring, qPochhammer_succ]
    rw [hqq]
    have hc : (r + j + 1).choose 2 = (r + 1).choose 2 + j.choose 2 + (r + 1) * j := by
      rw [show r + j + 1 = r + 1 + j by ring]
      exact QSeries.Analytic.BaileyRhoInf.choose_two_add (r + 1) j
    rw [hc, pow_add, pow_add, pow_add]
    have h1q : (1 : ℂ) - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hq; linarith
    have := hne (N - r - j); have := hne j
    have hqq' : (q * q; q)_(r + j + r) ≠ 0 :=
      n77_g9_poch_ne (by rw [norm_mul]; nlinarith [norm_nonneg q]) hq.le _
    field_simp
    ring
  rw [sum_congr rfl hs, ← mul_sum, hin, n77_g9_W_fin hq0 hq hrN, n77_g9_T1]
  have := hne r; have := hne (N - r); have := hne (N + r + 1)
  field_simp

/-- **Finite Bailey identity for `F₃`** at `y = q^{N+1}`. -/
theorem n77_g9_fin3 (k ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N : ℕ) :
    ∑ n ∈ range N, n77_g9_u3 k ℓ q (q ^ (N + 1)) n =
      ∑ r ∈ range N, n77_g9_T3 k ℓ q r * n77_g9_W3 q (q ^ (N + 1)) r := by
  have hne := n77_g9_qq_ne hq
  have hpair := N75.n75_n_lemma31one k ℓ h1 h2 q hq0 hq
  obtain _ | N' := N
  · simp
  have hH : ∀ n, N6.n6_t278_H q k ℓ 1 (n + 1) = ∑ r ∈ range (n + 1),
      N75.n75_l_alpha1 q k ℓ (r + 1) / ((q; q)_(n - r) * (q; q)_(n + r + 2)) := fun n ↦ by
    rw [hpair (n + 1) (by omega), sum_range_succ']
    have h0 : N75.n75_l_alpha1 q k ℓ 0 = 0 := by simp [N75.n75_l_alpha1]
    rw [h0, zero_div, add_zero]
    refine sum_congr rfl fun r _ ↦ ?_
    congr 3 <;> omega
  simp_rw [n77_g9_u3, hH, mul_sum]
  rw [sum_triangle_reindex]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrN : r ≤ N' := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hin := n77_g9_inner hq r (r + 1) (N' - r)
  rw [show r + 1 + (N' - r) = N' + 1 by omega,
    show r + (r + 1) + 1 + (N' - r) = N' + 1 + r + 1 by omega] at hin
  have hs : ∀ j ∈ range (N' - r + 1),
      (∏ i ∈ range (r + j + 1), (q ^ (N' + 1 + 1) - q ^ (i + 1))) * (q; q)_(r + j) *
        (N75.n75_l_alpha1 q k ℓ (r + 1) / ((q; q)_(r + j - r) * (q; q)_(r + j + r + 2))) =
      (N75.n75_l_alpha1 q k ℓ (r + 1) * ((-1) ^ (r + 1) * q ^ ((r + 2).choose 2) *
        (q; q)_(N' + 1))) *
        ((-1) ^ j * q ^ (j.choose 2 + (r + 1 + 1) * j) * (q; q)_(r + j) /
          ((q; q)_j * (q; q)_(N' - r - j) * (q; q)_(r + (r + 1) + 1 + j))) := fun j hj ↦ by
    have hj : j ≤ N' - r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [n77_g9_P_fin hq (by omega : r + j + 1 ≤ N' + 1), show r + j - r = j by omega,
      show N' + 1 - (r + j + 1) = N' - r - j by omega,
      show r + (r + 1) + 1 + j = r + j + r + 2 by ring]
    have hc : (r + j + 1 + 1).choose 2 = (r + 2).choose 2 + j.choose 2 + (r + 1 + 1) * j := by
      rw [show r + j + 1 + 1 = r + 2 + j by ring]
      exact QSeries.Analytic.BaileyRhoInf.choose_two_add (r + 2) j
    rw [hc, pow_add, pow_add, pow_add]
    have := hne (N' - r - j); have := hne j; have := hne (r + j + r + 2)
    field_simp
    ring
  rw [sum_congr rfl hs, ← mul_sum, hin, n77_g9_W3_fin hq0 hq (by omega : r < N' + 1), n77_g9_T3]
  have e : (q; q)_(r + 1) = (q; q)_r * (1 - q ^ (r + 1)) := by
    rw [qPochhammer_succ', ← pow_succ']
  rw [e, show N' + 1 - (r + 1) = N' - r by omega]
  have := hne r; have := hne (N' - r); have := hne (N' + 1 + r + 1)
  have h1r : (1 : ℂ) - q ^ (r + 1) ≠ 0 := by
    intro h0; have := hne (r + 1); rw [e, h0, mul_zero] at this; exact this rfl
  field_simp

end MockTheta.N77
