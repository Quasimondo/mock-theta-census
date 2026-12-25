module

public import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Rogers–Szegő and continuous q-Hermite polynomials

In any commutative ring `R`, with the Gaussian binomials `qChoose q n i` of RogersRamanujan:

* `rogersSzego q m x = H_m(x) = Σ_{i ≤ m} [m; i]_q xⁱ`, the Rogers–Szegő polynomials, with the
  recurrence `H_{m+1}(qx) = H_m(qx) + q^{m+1} x H_m(x)` (`rogersSzego_succ_mul`), and its form
  `H_{m+1}(x) = H_m(x) + x qᵐ H_m(x/q)` when `q` is invertible (`rogersSzego_succ`);
* `qHermite q ζ n = Σ_{i ≤ n} [n; i]_q ζ^{n−2i}` for a unit `ζ`, the continuous q-Hermite
  polynomials in the variable `z = ζ` (so `qHermite q ζ n = ζⁿ H_n(ζ⁻²)`), with the three-term
  recurrence `(ζ + ζ⁻¹) H_n = H_{n+1} + (1 − qⁿ) H_{n−1}` (`qHermite_rec`).

Two identities for Gaussian binomials used on the way are `qChoose_succ_mul_one_sub` and
`qChoose_hermite`.

References: G. Gasper, M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Exercise 1.28 and
§7.6; G. E. Andrews, *The Theory of Partitions*, Chapter 3, Examples 3–6.

Not covered here: the generating functions, which are in `QSeries.Identities.Mehler`.
-/

@[expose] public section

open Finset

namespace QSeries.Identities

variable {R : Type*} [CommRing R]

/-! ## Two identities for Gaussian binomials -/

/-- `[n+1; j+1]_q (1 − q^{j+1}) = (1 − q^{n+1}) [n; j]_q`. -/
theorem qChoose_succ_mul_one_sub (q : R) (n j : ℕ) :
    qChoose q (n + 1) (j + 1) * (1 - q ^ (j + 1)) = (1 - q ^ (n + 1)) * qChoose q n j := by
  rcases lt_or_ge n j with h | h
  · rw [qChoose_eq_zero_of_lt h, qChoose_eq_zero_of_lt (by omega)]; ring
  · have h1 : qChoose q (n + 1) (j + 1) = qChoose q n j + q ^ (j + 1) * qChoose q n (j + 1) :=
      qChoose_succ_succ
    have h2 : qChoose q (n + 1) (j + 1) = q ^ (n - j) * qChoose q n j + qChoose q n (j + 1) :=
      qChoose_succ_succ'
    have h3 : q ^ (j + 1) * q ^ (n - j) = q ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    linear_combination (1 - q ^ (j + 1)) * h1 + q ^ (j + 1) * h1 - q ^ (j + 1) * h2
      - qChoose q n j * h3

/-- `[n+1; j+1]_q + [n+1; j]_q = [n+2; j+1]_q + (1 − q^{n+1}) [n; j]_q`, the identity behind the
q-Hermite recurrence. -/
theorem qChoose_hermite (q : R) (n j : ℕ) :
    qChoose q (n + 1) (j + 1) + qChoose q (n + 1) j =
      qChoose q (n + 2) (j + 1) + (1 - q ^ (n + 1)) * qChoose q n j := by
  have h1 : qChoose q (n + 1 + 1) (j + 1) =
      qChoose q (n + 1) j + q ^ (j + 1) * qChoose q (n + 1) (j + 1) := qChoose_succ_succ
  linear_combination -h1 + qChoose_succ_mul_one_sub q n j

/-! ## Rogers–Szegő polynomials -/

/-- The Rogers–Szegő polynomial `H_m(x) = Σ_{i ≤ m} [m; i]_q xⁱ`. -/
def rogersSzego (q : R) (m : ℕ) (x : R) : R := ∑ i ∈ range (m + 1), qChoose q m i * x ^ i

@[simp] theorem rogersSzego_zero (q x : R) : rogersSzego q 0 x = 1 := by simp [rogersSzego]

theorem rogersSzego_one (q x : R) : rogersSzego q 1 x = 1 + x := by
  simp [rogersSzego, sum_range_succ, qChoose_self, qChoose_zero]

/-- `H_m(0) = 1`. -/
@[simp] theorem rogersSzego_at_zero (q : R) (m : ℕ) : rogersSzego q m 0 = 1 := by
  rw [rogersSzego, sum_range_succ']; simp [qChoose_zero]

/-- The recurrence of the Rogers–Szegő polynomials without inverses:
`H_{m+1}(qx) = H_m(qx) + q^{m+1} x H_m(x)`. -/
theorem rogersSzego_succ_mul (q : R) (m : ℕ) (x : R) :
    rogersSzego q (m + 1) (q * x) = rogersSzego q m (q * x) + q ^ (m + 1) * x *
      rogersSzego q m x := by
  have h1 : rogersSzego q m (q * x) =
      ∑ k ∈ range (m + 1), qChoose q m (k + 1) * (q * x) ^ (k + 1) + 1 := by
    rw [rogersSzego, sum_range_succ', sum_range_succ (fun k ↦ qChoose q m (k + 1) *
      (q * x) ^ (k + 1)) m, qChoose_eq_zero_of_lt (lt_add_one m)]
    simp [qChoose_zero]
  have h2 : q ^ (m + 1) * x * rogersSzego q m x =
      ∑ k ∈ range (m + 1), q ^ (m - k) * qChoose q m k * (q * x) ^ (k + 1) := by
    rw [rogersSzego, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by have := mem_range.mp hk; omega⟩
    rw [show k + r - k = r by omega]
    ring
  rw [h1, h2, rogersSzego, sum_range_succ' _ (m + 1)]
  simp only [qChoose_succ_succ', qChoose_zero, pow_zero, mul_one]
  simp only [add_mul, sum_add_distrib]
  ring

/-- The recurrence of the Rogers–Szegő polynomials, `H_{m+1}(x) = H_m(x) + x qᵐ H_m(x/q)`, for
`q` invertible with inverse `qi` (Gasper–Rahman, Ex. 1.28). -/
theorem rogersSzego_succ {q qi : R} (hq : q * qi = 1) (m : ℕ) (x : R) :
    rogersSzego q (m + 1) x = rogersSzego q m x + x * q ^ m * rogersSzego q m (x * qi) := by
  have h := rogersSzego_succ_mul q m (x * qi)
  have hx : q * (x * qi) = x := by linear_combination x * hq
  rw [hx] at h
  rw [h]
  linear_combination (q ^ m * x * rogersSzego q m (x * qi)) * hq

/-! ## Continuous q-Hermite polynomials -/

/-- The continuous q-Hermite polynomial `H_n(z) = Σ_{i ≤ n} [n; i]_q z^{n−2i}` in a unit `ζ = z`.
In terms of `rogersSzego`, `qHermite q ζ n = ζⁿ H_n(ζ⁻²)` (`qHermite_eq_rogersSzego`). -/
noncomputable def qHermite (q : R) (ζ : Rˣ) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), qChoose q n i * ((ζ ^ ((n : ℤ) - 2 * i) : Rˣ) : R)

theorem qHermite_eq_sum (q : R) (ζ : Rˣ) (m M : ℕ) (hM : m + 1 ≤ M) : qHermite q ζ m =
    ∑ i ∈ range M, qChoose q m i * ((ζ ^ ((m : ℤ) - 2 * i) : Rˣ) : R) := by
  rw [qHermite, ← sum_range_add_sum_Ico _ hM, left_eq_add]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [qChoose_eq_zero_of_lt (by simp at hi; omega), zero_mul]

@[simp] theorem qHermite_zero (q : R) (ζ : Rˣ) : qHermite q ζ 0 = 1 := by simp [qHermite]

theorem qHermite_one (q : R) (ζ : Rˣ) : qHermite q ζ 1 = ζ + ↑ζ⁻¹ := by
  simp [qHermite, sum_range_succ, qChoose_self, qChoose_zero]

theorem qHermite_eq_rogersSzego (q : R) (ζ : Rˣ) (n : ℕ) :
    qHermite q ζ n = (ζ : R) ^ n * rogersSzego q n (((ζ⁻¹ : Rˣ) : R) ^ 2) := by
  rw [qHermite, rogersSzego, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_left_comm, ← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, inv_zpow', ← zpow_add]
  congr 3

private lemma val_zpow_add (ζ : Rˣ) (m n : ℤ) :
    ((ζ ^ (m + n) : Rˣ) : R) = ((ζ ^ m : Rˣ) : R) * ((ζ ^ n : Rˣ) : R) := by
  rw [zpow_add, Units.val_mul]

private lemma qHermite_rec_succ (q : R) (ζ : Rˣ) (n : ℕ) :
    ((ζ : R) + ↑ζ⁻¹) * qHermite q ζ (n + 1) =
      qHermite q ζ (n + 2) + (1 - q ^ (n + 1)) * qHermite q ζ n := by
  set z : ℤ → R := fun m ↦ ((ζ ^ m : Rˣ) : R) with hz
  have z1 : (ζ : R) = z 1 := by simp [hz]
  have zm : ((ζ⁻¹ : Rˣ) : R) = z (-1) := by simp [hz]
  have zadd : ∀ a b, z (a + b) = z a * z b := fun a b ↦ val_zpow_add ζ a b
  rw [z1, zm, qHermite_eq_sum q ζ (n + 1) (n + 3) (by omega),
    qHermite_eq_sum q ζ (n + 2) (n + 3) (by omega), qHermite_eq_sum q ζ n (n + 2) (by omega),
    add_mul, mul_sum, mul_sum, mul_sum]
  have ea : ∀ i ∈ range (n + 3), z 1 * (qChoose q (n + 1) i * z (((n + 1 : ℕ) : ℤ) - 2 * i)) =
      qChoose q (n + 1) i * z ((n : ℤ) + 2 - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← zadd]; push_cast; ring_nf
  have eb : ∀ i ∈ range (n + 3), z (-1) * (qChoose q (n + 1) i *
      z (((n + 1 : ℕ) : ℤ) - 2 * i)) = qChoose q (n + 1) i * z ((n : ℤ) - 2 * i) := fun i _ ↦ by
    rw [mul_left_comm, ← zadd]; push_cast; ring_nf
  rw [sum_congr rfl ea, sum_congr rfl eb, sum_range_succ' _ (n + 2), sum_range_succ _ (n + 2),
    sum_range_succ' _ (n + 2)]
  simp only [qChoose_eq_zero_of_lt (show n + 1 < n + 2 by omega), zero_mul, add_zero,
    qChoose_zero, one_mul]
  have e : ∀ j ∈ range (n + 2),
      qChoose q (n + 1) (j + 1) * z ((n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ)) +
      qChoose q (n + 1) j * z ((n : ℤ) - 2 * j) =
      qChoose q (n + 2) (j + 1) * z (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) +
      (1 - q ^ (n + 1)) * (qChoose q n j * z ((n : ℤ) - 2 * j)) := fun j _ ↦ by
    have h1 : (n : ℤ) + 2 - 2 * ((j + 1 : ℕ) : ℤ) = n - 2 * j := by push_cast; ring
    have h2 : (((n + 2 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) = n - 2 * j := by push_cast; ring
    rw [h1, h2]
    linear_combination z ((n : ℤ) - 2 * j) * qChoose_hermite q n j
  rw [add_right_comm, ← sum_add_distrib, sum_congr rfl e, sum_add_distrib]
  simp only [hz]
  push_cast
  ring_nf

/-- The three-term recurrence of the continuous q-Hermite polynomials,
`(ζ + ζ⁻¹) H_n = H_{n+1} + (1 − qⁿ) H_{n−1}` (for `n = 0` the last term has the factor `0`);
Gasper–Rahman (7.6.4). -/
theorem qHermite_rec (q : R) (ζ : Rˣ) (n : ℕ) : ((ζ : R) + ↑ζ⁻¹) * qHermite q ζ n =
    qHermite q ζ (n + 1) + (1 - q ^ n) * qHermite q ζ (n - 1) := by
  rcases n with _ | n
  · rw [qHermite_zero, qHermite_one]; ring
  · rw [qHermite_rec_succ]; simp

end QSeries.Identities
