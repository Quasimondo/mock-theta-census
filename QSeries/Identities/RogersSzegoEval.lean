module

public import QSeries.Identities.RogersSzego
public import QSeries.Identities.QPochhammerSplit
import Mathlib.Tactic

/-!
# Two evaluations of the Rogers–Szegő polynomials

In any commutative ring, for `H_m(x) = Σ_{i ≤ m} [m; i]_q xⁱ` (`rogersSzego q m x`):

* `rogersSzego_three_term`: `H_{n+2}(x) = (1 + x) H_{n+1}(x) − (1 − q^{n+1}) x H_n(x)`;
* `rogersSzego_neg_one_even`, `rogersSzego_neg_one_odd` (Gauss):
  `Σ_j (−1)^j [2M; j]_q = (q; q²)_M` and `Σ_j (−1)^j [2M+1; j]_q = 0`;
* `rogersSzego_sq`: `Σ_j [N; j]_{x²} x^j = (−x; x)_N` (the value at `x = q^{1/2}`);
* `rogersSzego_reflect`: `Σ_{j ≤ N} [N; j]_q x^{N−j} = H_N(x)`.

References: G. E. Andrews, *The Theory of Partitions*, Chapter 3, Examples 3–6 and (3.3.8).
-/

@[expose] public section

open Finset
open scoped QTheory

namespace QSeries.Identities

variable {R : Type*} [CommRing R]

/-- The three-term recurrence `H_{n+2}(x) = (1 + x) H_{n+1}(x) − (1 − q^{n+1}) x H_n(x)`. -/
theorem rogersSzego_three_term (q x : R) (n : ℕ) :
    rogersSzego q (n + 2) x =
      (1 + x) * rogersSzego q (n + 1) x - (1 - q ^ (n + 1)) * x * rogersSzego q n x := by
  have h2 : rogersSzego q (n + 2) x =
      ∑ j ∈ range (n + 2), qChoose q (n + 2) (j + 1) * x ^ (j + 1) + 1 := by
    rw [rogersSzego, sum_range_succ']; simp [qChoose_zero]
  have h1 : rogersSzego q (n + 1) x =
      ∑ j ∈ range (n + 2), qChoose q (n + 1) (j + 1) * x ^ (j + 1) + 1 := by
    rw [rogersSzego, sum_range_succ', sum_range_succ (n := n + 1),
      qChoose_eq_zero_of_lt (show n + 1 < n + 1 + 1 by omega)]
    simp [qChoose_zero]
  have h1x : x * rogersSzego q (n + 1) x =
      ∑ j ∈ range (n + 2), qChoose q (n + 1) j * x ^ (j + 1) := by
    rw [rogersSzego, mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have h0x : x * rogersSzego q n x = ∑ j ∈ range (n + 2), qChoose q n j * x ^ (j + 1) := by
    rw [rogersSzego, mul_sum, sum_range_succ (n := n + 1),
      qChoose_eq_zero_of_lt (show n < n + 1 by omega)]
    simp only [zero_mul, add_zero]
    exact sum_congr rfl fun j _ ↦ by ring
  have hH : ∑ j ∈ range (n + 2), qChoose q (n + 2) (j + 1) * x ^ (j + 1) =
      ∑ j ∈ range (n + 2), qChoose q (n + 1) (j + 1) * x ^ (j + 1) +
        ∑ j ∈ range (n + 2), qChoose q (n + 1) j * x ^ (j + 1) -
        (1 - q ^ (n + 1)) * ∑ j ∈ range (n + 2), qChoose q n j * x ^ (j + 1) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    linear_combination (-x ^ (j + 1)) * qChoose_hermite q n j
  rw [h2, hH, ← h0x, ← h1x]
  linear_combination -h1

/-- **Gauss**: `Σ_j (−1)^j [2M; j]_q = (q; q²)_M` and `Σ_j (−1)^j [2M+1; j]_q = 0`. -/
theorem rogersSzego_neg_one (q : R) (M : ℕ) :
    rogersSzego q (2 * M) (-1) = (q; q ^ 2)_M ∧ rogersSzego q (2 * M + 1) (-1) = 0 := by
  induction M with
  | zero => simp [rogersSzego_one]
  | succ M ih =>
    have e1 : rogersSzego q (2 * (M + 1)) (-1) = (q; q ^ 2)_(M + 1) := by
      rw [show 2 * (M + 1) = 2 * M + 2 by ring, rogersSzego_three_term, ih.1, ih.2,
        qPochhammer_succ', ← pow_mul, ← pow_succ']
      ring
    refine ⟨e1, ?_⟩
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 2 by ring, rogersSzego_three_term, ih.2,
      show 2 * M + 1 + 1 = 2 * (M + 1) by ring]
    ring

theorem rogersSzego_neg_one_even (q : R) (M : ℕ) :
    rogersSzego q (2 * M) (-1) = (q; q ^ 2)_M := (rogersSzego_neg_one q M).1

theorem rogersSzego_neg_one_odd (q : R) (M : ℕ) : rogersSzego q (2 * M + 1) (-1) = 0 :=
  (rogersSzego_neg_one q M).2

/-- `Σ_j [N; j]_{x²} x^j = (−x; x)_N`: the Rogers–Szegő polynomial at `x = q^{1/2}`. -/
theorem rogersSzego_sq (x : R) (N : ℕ) : rogersSzego (x ^ 2) N x = (-x; x)_N := by
  have key : ∀ N, rogersSzego (x ^ 2) N x = (-x; x)_N ∧
      rogersSzego (x ^ 2) (N + 1) x = (-x; x)_(N + 1) := by
    intro N
    induction N with
    | zero => simp [rogersSzego_one, qPochhammer_one]
    | succ N ih =>
      refine ⟨ih.2, ?_⟩
      rw [rogersSzego_three_term, ih.1, ih.2, qPochhammer_succ' (n := N + 1),
        qPochhammer_succ' (n := N)]
      ring
  exact (key N).1

/-- `Σ_{j ≤ N} [N; j]_q x^{N−j} = H_N(x)`. -/
theorem rogersSzego_reflect (q x : R) (N : ℕ) :
    ∑ j ∈ range (N + 1), qChoose q N j * x ^ (N - j) = rogersSzego q N x := by
  rw [rogersSzego, ← sum_range_reflect]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ N := by have := mem_range.1 hj; omega
  rw [show N + 1 - 1 - j = N - j by omega, qChoose_symm hj', Nat.sub_sub_self hj']

end QSeries.Identities
