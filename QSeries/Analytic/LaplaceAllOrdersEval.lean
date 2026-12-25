module

public import QSeries.Analytic.LaplaceAllOrdersGauss
import Mathlib.Tactic

/-!
# Evaluating the coefficients `c_k` of the all-orders Laplace expansion

Notation of `LaplaceAllOrdersGauss`. The coefficient `c_k = lao_coeff N A₂ A B k` is a sum over
`f : Fin p → Fin (2N − 1)`; this file turns it into a finite recursion that `simp` can evaluate
for small `k`.

* `lao_wsum n p w c s = Σ_{f : Fin p → Fin n} [Σᵢ w(fᵢ) = s]·∏ᵢ c(fᵢ)` (any commutative semiring),
  with `lao_wsum_zero` and the recursion `lao_wsum_succ`:
  `lao_wsum n (p + 1) w c s = Σ_{j<n} c_j·[w j ≤ s]·lao_wsum n p w c (s − w j)`
  (`lao_wsum_succ_le`: the sum over `j ≤ s` if `w j ≥ j` and `s < n`);
* `lao_cond_iff`: the index condition of `c_k` is `l + p + 2m ≤ 2k` and `Σᵢ fᵢ = 2k − 2m − l − p`;
* `lao_coeff_eq_wsum`: `c_k = Σ_{m,l,p} [l + p + 2m ≤ 2k]·B_{m,l}/p!·
  lao_wsum (2N − 1) p id (A_{·+3}) (2k − 2m − l − p)·(2(k + p − m) − 1)!!·(−1/A₂)^{k+p−m}`.
-/

@[expose] public section

open Finset
open scoped Nat

namespace QSeries.Analytic

/-- `Σ_{f : Fin p → Fin n} [Σᵢ w(fᵢ) = s]·∏ᵢ c(fᵢ)`. -/
def lao_wsum {R : Type*} [CommSemiring R] (n p : ℕ) (w : ℕ → ℕ) (c : ℕ → R) (s : ℕ) : R :=
  ∑ f : Fin p → Fin n, if ∑ i, w (f i : ℕ) = s then ∏ i, c (f i : ℕ) else 0

lemma lao_wsum_zero {R : Type*} [CommSemiring R] (n : ℕ) (w : ℕ → ℕ) (c : ℕ → R) (s : ℕ) :
    lao_wsum n 0 w c s = if s = 0 then 1 else 0 := by
  simp [lao_wsum, eq_comm]

lemma lao_wsum_succ {R : Type*} [CommSemiring R] (n p : ℕ) (w : ℕ → ℕ) (c : ℕ → R) (s : ℕ) :
    lao_wsum n (p + 1) w c s =
      ∑ j ∈ range n, c j * (if w j ≤ s then lao_wsum n p w c (s - w j) else 0) := by
  unfold lao_wsum
  rw [← (Fin.consEquiv fun _ : Fin (p + 1) ↦ Fin n).sum_comp, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range
      (fun j ↦ c j * (if w j ≤ s then ∑ f : Fin p → Fin n,
        (if ∑ i, w (f i : ℕ) = s - w j then ∏ i, c (f i : ℕ) else 0) else 0)) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : ∑ i, w (g i : ℕ) = s - w j
    · rw [ite_eq_left (by omega), ite_eq_left hg]
    · rw [ite_eq_right (by omega), ite_eq_right hg, mul_zero]
  · rw [mul_zero]
    exact Finset.sum_eq_zero fun g _ ↦ by rw [ite_eq_right (by omega)]

/-- The recursion of `lao_wsum` with the sum cut at `s` (for weights `w j ≥ j` and `s < n`). -/
lemma lao_wsum_succ_le {R : Type*} [CommSemiring R] {n : ℕ} (p : ℕ) {w : ℕ → ℕ}
    (hw : ∀ j, j ≤ w j) (c : ℕ → R) {s : ℕ} (hs : s < n) :
    lao_wsum n (p + 1) w c s =
      ∑ j ∈ range (s + 1), c j * (if w j ≤ s then lao_wsum n p w c (s - w j) else 0) := by
  rw [lao_wsum_succ]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hj' ↦ ?_).symm
  have : s < w j := by
    have := hw j
    simp only [Finset.mem_range] at hj hj'
    omega
  rw [ite_eq_right (by omega), mul_zero]

lemma lao_cond_iff {m l p k n : ℕ} (f : Fin p → Fin n) :
    (Even (l + lao_jsum f) ∧ lao_kidx m l p f = k) ↔
      (l + p + 2 * m ≤ 2 * k ∧ ∑ i, (f i : ℕ) = 2 * k - 2 * m - l - p) := by
  have hj := lao_jsum_eq f
  rw [lao_kidx, Nat.even_iff]
  omega

/-- **`c_k` as a finite recursion.** -/
theorem lao_coeff_eq_wsum (N : ℕ) (A2 : ℂ) (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ) (k : ℕ) :
    lao_coeff N A2 A B k = ∑ m ∈ range N, ∑ l ∈ range (2 * N), ∑ p ∈ range (2 * N),
      if l + p + 2 * m ≤ 2 * k then
        B m l / (p ! : ℂ) * lao_wsum (2 * N - 1) p id (fun j ↦ A (j + 3)) (2 * k - 2 * m - l - p) *
          ((2 * (k + p - m) - 1)‼ : ℂ) * (-1 / A2) ^ (k + p - m)
      else 0 := by
  unfold lao_coeff
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs with h
  · unfold lao_wsum
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hj := lao_jsum_eq f
    by_cases hf : ∑ i, (f i : ℕ) = 2 * k - 2 * m - l - p
    · rw [ite_eq_left ((lao_cond_iff f).2 ⟨h, hf⟩), ite_eq_left (by simpa using hf), lao_term,
        show l + lao_jsum f - 1 = 2 * (k + p - m) - 1 by omega,
        show (l + lao_jsum f) / 2 = k + p - m by omega]
    · rw [ite_eq_right (fun hc ↦ hf ((lao_cond_iff f).1 hc).2), ite_eq_right (by simpa using hf)]
      simp
  · exact Finset.sum_eq_zero fun f _ ↦ by
      rw [ite_eq_right (fun hc ↦ h ((lao_cond_iff f).1 hc).1)]

end QSeries.Analytic
