module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Gauss's alternating sum of Gaussian binomial coefficients

`∑_{k ≤ N} [N; k]_q (−1)^k` is `(q; q²)_j` for `N = 2j` and `0` for odd `N`. The proof uses the
two Pascal rules (`qChoose_succ_succ`, `qChoose_succ_succ'`) to show
`S_{N+2} = (1 − q^{N+1}) S_N`.

This file is written to be independent of the rest of the project (a candidate for upstreaming
to AxiomMath/RogersRamanujan).
-/

open Finset
open scoped QTheory

@[expose] public section

variable {R : Type*} [CommRing R] (q : R)

/-- The first Pascal rule, summed against a function. -/
theorem sum_qChoose_succ_mul (N : ℕ) (g : ℕ → R) :
    ∑ m ∈ range (N + 2), qChoose q (N + 1) m * g m =
      ∑ k ∈ range (N + 1), qChoose q N k * (g (k + 1) + q ^ k * g k) := by
  have h2 : ∑ k ∈ range (N + 1), qChoose q N k * (q ^ k * g k) =
      ∑ k ∈ range (N + 1), q ^ (k + 1) * qChoose q N (k + 1) * g (k + 1) + g 0 := by
    rw [← add_zero (∑ k ∈ range (N + 1), qChoose q N k * (q ^ k * g k)),
      show (0 : R) = qChoose q N (N + 1) * (q ^ (N + 1) * g (N + 1)) by simp,
      ← sum_range_succ, sum_range_succ']
    simp [mul_comm, mul_left_comm]
  rw [sum_range_succ', qChoose_zero]
  simp_rw [qChoose_succ_succ]
  simp only [mul_add, add_mul, sum_add_distrib, one_mul, h2]
  rw [add_assoc]

/-- The second Pascal rule, summed against a function. -/
theorem sum_qChoose_succ_mul' (N : ℕ) (g : ℕ → R) :
    ∑ m ∈ range (N + 2), qChoose q (N + 1) m * g m =
      ∑ k ∈ range (N + 1), qChoose q N k * (q ^ (N - k) * g (k + 1) + g k) := by
  have h2 : ∑ k ∈ range (N + 1), qChoose q N k * g k =
      ∑ k ∈ range (N + 1), qChoose q N (k + 1) * g (k + 1) + g 0 := by
    rw [← add_zero (∑ k ∈ range (N + 1), qChoose q N k * g k),
      show (0 : R) = qChoose q N (N + 1) * g (N + 1) by simp,
      ← sum_range_succ, sum_range_succ']
    simp
  rw [sum_range_succ', qChoose_zero]
  simp_rw [qChoose_succ_succ']
  simp only [add_mul, mul_add, sum_add_distrib, one_mul, h2]
  rw [add_assoc]
  congr 1
  exact sum_congr rfl fun k _ ↦ by ring

/-- `S_N = ∑_{k ≤ N} [N; k]_q (−1)^k`. -/
def qChooseAltSum (N : ℕ) : R := ∑ k ∈ range (N + 1), qChoose q N k * (-1) ^ k

theorem qChooseAltSum_add_two (N : ℕ) :
    qChooseAltSum q (N + 2) = (1 - q ^ (N + 1)) * qChooseAltSum q N := by
  set S := qChooseAltSum q N with hS
  set T := ∑ k ∈ range (N + 1), qChoose q N k * (q ^ k * (-1) ^ k) with hT
  set U := ∑ k ∈ range (N + 1), qChoose q N k * (q ^ (N - k) * (-1) ^ k) with hU
  have e1 : qChooseAltSum q (N + 1) = -S + T := by
    rw [qChooseAltSum, sum_qChoose_succ_mul, hS, qChooseAltSum, hT, ← sum_neg_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have e2 : qChooseAltSum q (N + 1) = -U + S := by
    rw [qChooseAltSum, sum_qChoose_succ_mul', hS, qChooseAltSum, hU, ← sum_neg_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
  have e3 : qChooseAltSum q (N + 2) = U - q ^ (N + 1) * S - S + T := by
    rw [qChooseAltSum, sum_qChoose_succ_mul, sum_qChoose_succ_mul', hS, qChooseAltSum, hT, hU,
      mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : q ^ (N + 1) = q ^ (N - k) * q ^ (k + 1) := by rw [← pow_add]; congr 1; omega
    rw [this]
    ring
  linear_combination e3 + e2 - e1

theorem qChooseAltSum_zero : qChooseAltSum q 0 = 1 := by simp [qChooseAltSum]

theorem qChooseAltSum_one : qChooseAltSum q 1 = 0 := by
  simp [qChooseAltSum, sum_range_succ, qChoose_self]

/-- **Gauss**: `∑_{k ≤ 2j} [2j; k]_q (−1)^k = (q; q²)_j`. -/
theorem qChooseAltSum_even (j : ℕ) : qChooseAltSum q (2 * j) = (q; q ^ 2)_j := by
  induction j with
  | zero => simp [qChooseAltSum_zero, qPochhammer_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, qChooseAltSum_add_two, ih, qPochhammer_succ']
    ring

/-- **Gauss**: `∑_{k ≤ 2j+1} [2j+1; k]_q (−1)^k = 0`. -/
theorem qChooseAltSum_odd (j : ℕ) : qChooseAltSum q (2 * j + 1) = 0 := by
  induction j with
  | zero => simpa using qChooseAltSum_one q
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, qChooseAltSum_add_two, ih, mul_zero]
