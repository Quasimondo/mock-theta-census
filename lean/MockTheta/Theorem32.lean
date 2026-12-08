module

public import MockTheta.Basic
import Mathlib.Tactic

/-!
# Theorem 32 (addendum v42): the single-sum formula for the family

Notation of `docs/addendum-v42.md`: for `|q| < 1`, `y ≠ 0`, `ζ ∈ ℂ`,

  𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ,   H(ζ) = Σ ζᵐ q^{m²/4}/(q;q)ₘ,
  Tₙ(y) = Σ_{m≤n} (q/y)ᵐ/(q;q)ₘ,          𝒯_y(ζ) = Σ (ζy)ⁿ q^{n(n−2)/4} Tₙ(y).

Here everything is formal: power series in `ζ` over a field `F`, with `q = p⁴` so that the
quarter powers are integer powers of `p`. The analytic statement for `|q| < 1` follows by
evaluating convergent series; that step is not done here.

This file first proves the finite identities behind (a) and (c) of Theorem 32.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta

variable {F : Type*} [Field F]

/-- `C(a + b, 2) = C(a, 2) + C(b, 2) + a·b`, as integers. -/
lemma choose_two_add (a b : ℕ) :
    (((a + b).choose 2 : ℕ) : ℤ) = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_succ_succ,
      Nat.choose_one_right]
    push_cast [ih]
    ring

/-- `(q^{-m}; q)_M = 0` for `m < M`: the factor with index `m` is `1 − q⁰`. -/
lemma qPochhammer_zpow_neg_eq_zero {q : F} (hq0 : q ≠ 0) {m M : ℕ} (h : m < M) :
    (q ^ (-(m : ℤ)); q)_M = 0 := by
  unfold qPochhammer
  refine prod_eq_zero (i := m) (mem_range.mpr h) ?_
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq0), sub_self]

/-- Reindexing a triangular double sum by `d = k − j`. -/
lemma sum_triangle {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → ℕ → M) :
    ∑ k ∈ range N, ∑ j ∈ range (k + 1), g k j = ∑ d ∈ range N, ∑ j ∈ range (N - d), g (d + j) j := by
  have h (k : ℕ) : ∑ j ∈ range (k + 1), g k j = ∑ d ∈ range (k + 1), g (d + (k - d)) (k - d) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [mem_range] at hd
    congr 1; omega
  rw [sum_congr rfl fun k _ ↦ h k]
  exact sum_range_diag_flip N fun d j ↦ g (d + j) j

/-- `qChoose` as a quotient of q-factorials, in a field where these do not vanish. -/
lemma qChoose_eq_div {q : F} (hq : ∀ m, (q; q)_m ≠ 0) {M j : ℕ} (hj : j ≤ M) :
    qChoose q M j = (q; q)_M / ((q; q)_j * (q; q)_(M - j)) := by
  rw [eq_div_iff (mul_ne_zero (hq _) (hq _)), ← mul_assoc]
  exact qChoose_mul_qPochhammer_mul_qPochhammer hj

/-- The exponent `n² − n·k + C(k, 2)` of the coefficient identity behind Theorem 32 (a). -/
def e32 (n k : ℕ) : ℤ := (n : ℤ) ^ 2 - n * k + k.choose 2

/-- Step 2 of the proof of (a): for fixed `d = k − j` the inner sum is a q-binomial sum,
`(q^{d+1−n}; q)_{2n−d}` up to a factor. -/
lemma inner_e32 {q : F} (y : F) (hq0 : q ≠ 0) (hq : ∀ m, (q; q)_m ≠ 0) {n d : ℕ}
    (hd : d ≤ 2 * n) :
    ∑ j ∈ range (2 * n + 1 - d), (-1) ^ (d + j) * q ^ e32 n (d + j) / (q; q)_(2 * n - (d + j)) *
        (y ^ (d + j - j) * q ^ j / (q; q)_j) =
      (-1) ^ d * y ^ d * q ^ e32 n d / (q; q)_(2 * n - d) *
        (q ^ ((d : ℤ) + 1 - n); q)_(2 * n - d) := by
  rw [qPochhammer_eq_sum_qChoose (a := q ^ ((d : ℤ) + 1 - n)), mul_sum]
  rw [show 2 * n + 1 - d = 2 * n - d + 1 by omega]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have hjM : j ≤ 2 * n - d := by omega
  rw [show 2 * n - (d + j) = 2 * n - d - j by omega, Nat.add_sub_cancel, qChoose_eq_div hq hjM]
  have hpow : q ^ e32 n (d + j) * q ^ j =
      q ^ e32 n d * ((q ^ ((d : ℤ) + 1 - n)) ^ j * q ^ j.choose 2) := by
    rw [← zpow_natCast (q ^ _), ← zpow_mul, ← zpow_natCast q j, ← zpow_natCast q (j.choose 2),
      ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    unfold e32
    push_cast [choose_two_add]
    ring
  have h1 := hq (2 * n - d - j)
  have h2 := hq j
  have h3 := hq (2 * n - d)
  rw [neg_pow, pow_add]
  field_simp
  linear_combination y ^ d * (-1) ^ j * hpow

/-- **The finite identity behind Theorem 32 (a)** (v42 §1, proof of (a)): the coefficient of
`ζ^{2n}` on both sides, with the quarter powers of `q` cancelled. -/
theorem sum_e32 {q : F} (y : F) (hq0 : q ≠ 0) (hq : ∀ m, (q; q)_m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * q ^ e32 n k / (q; q)_(2 * n - k) *
        ∑ j ∈ range (k + 1), y ^ (k - j) * q ^ j / (q; q)_j =
      (-1) ^ n * y ^ n * q ^ n.choose 2 * (y; q)_n := by
  rw [sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _, sum_triangle,
    sum_congr rfl fun d hd ↦ inner_e32 y hq0 hq (by rw [mem_range] at hd; omega),
    show 2 * n + 1 = n + (n + 1) by ring, sum_range_add]
  -- the terms with `d < n` vanish: `(q^{d+1−n}; q)_{2n−d}` contains the factor `1 − q⁰`
  rw [sum_eq_zero fun d hd ↦ ?_, zero_add]
  swap
  · rw [mem_range] at hd
    rw [show (d : ℤ) + 1 - n = -((n - d - 1 : ℕ) : ℤ) by omega,
      qPochhammer_zpow_neg_eq_zero hq0 (by omega), mul_zero]
  -- the terms with `d = n + i` are the q-binomial expansion of `(y; q)_n`
  rw [qPochhammer_eq_sum_qChoose (a := y), mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hin : i ≤ n := by omega
  rw [show 2 * n - (n + i) = n - i by omega,
    show ((n + i : ℕ) : ℤ) + 1 - n = ((i + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    qChoose_eq_div hq hin]
  have hsplit : (q ^ (i + 1); q)_(n - i) * (q; q)_i = (q; q)_n := by
    conv_rhs => rw [qPochhammer_split_of_le hin]
    rw [pow_succ', mul_comm]
  have hexp : q ^ e32 n (n + i) = q ^ n.choose 2 * q ^ i.choose 2 := by
    rw [← zpow_natCast q (n.choose 2), ← zpow_natCast q (i.choose 2), ← zpow_add₀ hq0]
    congr 1
    unfold e32
    push_cast [choose_two_add]
    ring
  have h1 := hq i
  have h2 := hq (n - i)
  rw [hexp, ← hsplit]
  field_simp
  ring

end MockTheta
