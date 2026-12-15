module

public import MockTheta.Theorem216
import Mathlib.Tactic
import RogersRamanujan.NumberTheory.QTheory.Basic
import RogersRamanujan.Algebra.BigOperators.Intervals
import RogersRamanujan.NumberTheory.QTheory.Bailey
import RogersRamanujan.NumberTheory.QTheory.RogersRamanujan
import RogersRamanujan.NumberTheory.QTheory.HypergeometricSeries
import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
import Mathlib.Algebra.DualNumber
import RogersRamanujan.Algebra.Group.Units.Hom

/-!
# Theorem 217 of v207: the companion of Lovejoy's series of ℚ(√3)

Lemma P231 (the polynomials `U_n`, `W_n`) in any commutative ring. Lemma P232: the Bailey pair of
the seventh order mock theta function `ℱ₀`, from a general inversion of Bailey pairs relative to `1`
(`isBaileyPair_invA`, proved here by orthogonality and triangularity). Lemma P233 in `K[[Q]]`
(`Q = X`, `K` a field, `p = Q²`): (i) by q-Gauss over the dual numbers `K[ε]` in place of the
derivative at `ρ = 1`, (ii) by pairing the double sum over `ℕ × ℕ` with its transpose, (iii) by
q-Gauss in base `p` for each `α_r`. Theorem 217: `N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}` in its
first form (the sum over `(a, b)`) and in its second form (the cone `|j| ≥ 3|n|` of `j² − 3n²`, with
integer weights). Corollary 70: `M₃ = ½𝒩⁺` given Lovejoy's (2.16), and the summands of `M₃` at
`q = 1/Q`.
-/

@[expose] public section

open Finset
open scoped QTheory

namespace MockTheta.V207

section Poly

variable {R : Type*} [CommRing R] (x : R)

/-- `σ_d = (−1)^d x^{C(d,2)}`. -/
def sg (d : ℕ) : R := (-1) ^ d * x ^ d.choose 2

lemma sg_succ (d : ℕ) : sg x (d + 1) = -(x ^ d * sg x d) := by
  rw [sg, sg, Nat.choose_succ_succ', Nat.choose_one_right, pow_succ, pow_add]; ring

/-- `U_n = Σ_{j=1}^{n} (−1)^{n−j}x^{C(n−j,2)}[n + j − 1; 2j − 1](x)_{j−1}`, `j` shifted by one. -/
def U (n : ℕ) : R :=
  ∑ j ∈ range n, sg x (n - 1 - j) * qChoose x (n + j) (2 * j + 1) * (x; x)_j

/-- `W_n = Σ_{j=0}^{n} (−1)^{n−j}x^{C(n−j,2)}[n + j; 2j](x)_j`. -/
def W (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), sg x (n - j) * qChoose x (n + j) (2 * j) * (x; x)_j

lemma U_zero : U x 0 = 0 := by simp [U]

lemma U_one : U x 1 = 1 := by simp [U, sg]

/-- (G3): `(1 − x^{N+1})[N; M] = (1 − x^{M+1})[N + 1; M + 1]`. -/
lemma qChoose_G3 (N M : ℕ) :
    (1 - x ^ (N + 1)) * qChoose x N M = (1 - x ^ (M + 1)) * qChoose x (N + 1) (M + 1) := by
  rcases lt_or_ge N M with h | h
  · rw [qChoose_eq_zero_of_lt h, qChoose_eq_zero_of_lt (by omega)]; ring
  have g1 := qChoose_succ_succ (q := x) (n := N) (k := M)
  have g2 := qChoose_succ_succ' (q := x) (n := N) (k := M)
  have e : x ^ (N + 1) = x ^ (N - M) * x ^ (M + 1) := by rw [← pow_add]; congr 1; omega
  rw [e]
  linear_combination x ^ (M + 1) * g2 - g1

/-- `x^n U_n = −Σ_{j≤n} σ_{n−j}x^{j+1}[n + j; 2j + 1](x)_j`. -/
lemma xU (n : ℕ) : x ^ n * U x n =
    -∑ j ∈ range (n + 1),
      sg x (n - j) * x ^ (j + 1) * qChoose x (n + j) (2 * j + 1) * (x; x)_j := by
  rw [sum_range_succ, qChoose_eq_zero_of_lt (by omega), U, mul_sum]
  simp only [mul_zero, zero_mul, add_zero, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  rw [show n - j = (n - 1 - j) + 1 by omega, sg_succ,
    show x ^ n = x ^ (j + 1) * x ^ (n - 1 - j) by rw [← pow_add]; congr 1; omega]
  ring

/-- `x^{2k}U_k = Σ_{j≤k+1} σ_{k+1−j}x^{2j+1}[k + j; 2j + 1](x)_j`. -/
lemma x2U (k : ℕ) : x ^ (2 * k) * U x k =
    ∑ j ∈ range (k + 2), sg x (k + 1 - j) * x ^ (2 * j + 1) * qChoose x (k + j) (2 * j + 1) *
      (x; x)_j := by
  rw [sum_range_succ, sum_range_succ, qChoose_eq_zero_of_lt (by omega),
    qChoose_eq_zero_of_lt (by omega), U, mul_sum]
  simp only [mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  rw [show k + 1 - j = (k - 1 - j) + 1 + 1 by omega, sg_succ, sg_succ,
    show x ^ (2 * k) = x ^ (2 * j + 1) * (x ^ (k - 1 - j + 1) * x ^ (k - 1 - j)) by
      rw [← pow_add, ← pow_add]; congr 1; omega]
  ring

/-- The bracket of (A). -/
lemma bracketA (n j : ℕ) (hn : 1 ≤ n) :
    qChoose x (n + j) (2 * j) - x ^ (j + 1) * qChoose x (n + j) (2 * j + 1) +
      x ^ (2 * j + 1) * qChoose x (n + j - 1) (2 * j + 1) =
    (1 - x ^ (j + 1)) * qChoose x (n + j) (2 * j + 1) +
      (if j = 0 then 0 else x ^ (n - j) * qChoose x (n + j - 1) (2 * j - 1)) := by
  obtain ⟨M, hM⟩ : ∃ M, n + j = M + 1 := ⟨n + j - 1, by omega⟩
  rw [hM, show M + 1 - 1 = M by omega, qChoose_succ_succ (n := M) (k := 2 * j)]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [mul_zero, qChoose_zero, ↓reduceIte, add_zero, zero_add, pow_one]
    ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show 2 * j = (2 * j - 1) + 1 by omega,
      qChoose_succ_succ' (n := M) (k := 2 * j - 1), show 2 * j - 1 + 1 + 1 = 2 * j + 1 by omega,
      show M - (2 * j - 1) = n - j by omega, show 2 * j - 1 + 1 = 2 * j by omega]
    rw [show (2 * j + 1) = (2 * j) + 1 from rfl] at *
    ring

/-- Telescoping: `Σ_{j≤n} (f_j + g_j) = g_0` when `g_{j+1} = −f_j` for `j < n` and `f_n = 0`. -/
lemma sum_tele (f g : ℕ → R) (n : ℕ) (h : ∀ j < n, g (j + 1) = -f j) (hn : f n = 0) :
    ∑ j ∈ range (n + 1), (f j + g j) = g 0 := by
  rw [sum_add_distrib, sum_range_succ, sum_range_succ', hn,
    sum_congr rfl fun j hj ↦ h j (mem_range.1 hj), sum_neg_distrib]
  ring

/-- **Lemma P231 (A)**: `W_n + xⁿU_n + x^{2n−2}U_{n−1} = 0` for `n ≥ 1`, here `n = m + 1`.

Scope: any commutative ring `R`, any `x : R`; `U_n`, `W_n` as in §0 of v207 (`U`, `W`), for
`n = m + 1 ≥ 1`.

[formalises: v207 Lemma P231 (A)] -/
lemma lemmaP231_A (m : ℕ) : W x (m + 1) + x ^ (m + 1) * U x (m + 1) + x ^ (2 * m) * U x m = 0 := by
  rw [xU, x2U, W, show m + 1 + 1 = (m + 1) + 1 from rfl]
  set n := m + 1 with hn
  have key : ∀ j ∈ range (n + 1),
      sg x (n - j) * qChoose x (n + j) (2 * j) * (x; x)_j +
        -(sg x (n - j) * x ^ (j + 1) * qChoose x (n + j) (2 * j + 1) * (x; x)_j) +
        sg x (m + 1 - j) * x ^ (2 * j + 1) * qChoose x (m + j) (2 * j + 1) * (x; x)_j =
      sg x (n - j) * (x; x)_(j + 1) * qChoose x (n + j) (2 * j + 1) +
        (if j = 0 then 0 else sg x (n - j) * x ^ (n - j) * (x; x)_j *
          qChoose x (n + j - 1) (2 * j - 1)) := by
    intro j _
    have b := bracketA x n j (by omega)
    rw [show n + j - 1 = m + j by omega] at b ⊢
    rw [hn, qPochhammer_succ']
    split_ifs at b ⊢ with hj
    · rw [← sub_eq_zero]; linear_combination sg x (m + 1 - j) * (x; x)_j * b
    · rw [← sub_eq_zero]; linear_combination sg x (m + 1 - j) * (x; x)_j * b
  rw [← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_congr rfl key]
  refine sum_tele _ _ _ (fun j hj ↦ ?_) (by rw [qChoose_eq_zero_of_lt (by omega)]; ring)
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show n - (j + 1) = n - 1 - j by omega,
    show n - j = (n - 1 - j) + 1 by omega,
    sg_succ, show n + (j + 1) - 1 = n + j by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  ring

/-- The bracket of (B): `xⁿ[n + j; 2j] − x^{n+j+1}[n + j; 2j + 1] + [n + j + 1; 2j + 1]`. -/
lemma bracketB (n j : ℕ) (hj : j ≤ n) :
    x ^ n * qChoose x (n + j) (2 * j) - x ^ (n + j + 1) * qChoose x (n + j) (2 * j + 1) +
      qChoose x (n + j + 1) (2 * j + 1) =
    (1 - x ^ (n + j + 1)) * qChoose x (n + j) (2 * j + 1) +
      x ^ (n - j) * (1 + x ^ j) * qChoose x (n + j) (2 * j) := by
  rw [qChoose_succ_succ', show n + j - 2 * j = n - j by omega,
    show x ^ n = x ^ (n - j) * x ^ j by rw [← pow_add]; congr 1; omega]
  ring

/-- **Lemma P231 (B)**: `xⁿW_n + x^{2n}U_n + U_{n+1} = 2(−1)ⁿx^{n(n+1)/2}`.

Scope: any commutative ring `R`, any `x : R`; `U_n`, `W_n` as in §0 of v207 (`U`, `W`), for
every `n ≥ 0`; `n(n+1)/2` as `(n + 1).choose 2`.

[formalises: v207 Lemma P231 (B)] -/
lemma lemmaP231_B (n : ℕ) : x ^ n * W x n + x ^ (2 * n) * U x n + U x (n + 1) =
    2 * (-1) ^ n * x ^ (n + 1).choose 2 := by
  have hU : U x (n + 1) = ∑ j ∈ range (n + 1),
      sg x (n - j) * qChoose x (n + j + 1) (2 * j + 1) * (x; x)_j := by
    rw [U, sum_congr rfl fun j hj ↦ ?_]
    rw [show n + 1 - 1 - j = n - j by omega, show n + 1 + j = n + j + 1 by omega]
  rw [show 2 * n = n + n by omega, pow_add, mul_assoc, xU, hU, W, mul_sum, mul_neg, mul_sum,
    ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
  rw [sum_congr rfl fun j hj ↦ (?_ : _ = (sg x (n - j) * (x; x)_j * (1 - x ^ (n + j + 1)) *
      qChoose x (n + j) (2 * j + 1)) + sg x (n - j) * (x; x)_j * x ^ (n - j) * (1 + x ^ j) *
      qChoose x (n + j) (2 * j))]
  · rw [sum_tele _ _ _ (fun j hj ↦ ?_) (by rw [qChoose_eq_zero_of_lt (by omega)]; ring)]
    · simp only [Nat.sub_zero, pow_zero, add_zero, mul_zero, qChoose_zero, qPochhammer_zero, sg]
      rw [Nat.choose_succ_succ', Nat.choose_one_right, pow_add]; ring
    · have g3 := qChoose_G3 x (n + j) (2 * j + 1)
      rw [show n - (j + 1) = n - j - 1 by omega, show n + (j + 1) = n + j + 1 by omega,
        show 2 * (j + 1) = 2 * j + 1 + 1 by omega, show n - j = (n - j - 1) + 1 by omega,
        sg_succ, qPochhammer_succ']
      rw [show n - j - 1 + 1 = n - j by omega] at *
      have e : (1 : R) - x ^ (2 * j + 1 + 1) = (1 - x ^ (j + 1)) * (1 + x ^ (j + 1)) := by
        rw [show 2 * j + 1 + 1 = (j + 1) + (j + 1) by omega, pow_add]; ring
      rw [e] at g3
      linear_combination (-(x ^ (n - j - 1) * sg x (n - j - 1) * (x; x)_j)) * g3
  · have b := bracketB x n j (by have := mem_range.1 hj; omega)
    rw [show x ^ n * (sg x (n - j) * x ^ (j + 1) * qChoose x (n + j) (2 * j + 1) * (x; x)_j) =
      sg x (n - j) * (x; x)_j * (x ^ (n + j + 1) * qChoose x (n + j) (2 * j + 1)) by
        rw [show n + j + 1 = n + (j + 1) by omega, pow_add]; ring]
    linear_combination sg x (n - j) * (x; x)_j * b

/-- **Lemma P231 (C)**: `U_{n+1} − x^{3n−2}U_{n−1} = 2(−1)ⁿx^{n(n+1)/2}` for `n ≥ 1` (`n = m + 1`).

Scope: any commutative ring `R`, any `x : R`; `U_n`, `W_n` as in §0 of v207 (`U`, `W`), for
`n = m + 1 ≥ 1`; `n(n+1)/2` as `(n + 1).choose 2`.

[formalises: v207 Lemma P231 (C)] -/
lemma lemmaP231_C (m : ℕ) : U x (m + 2) - x ^ (3 * m + 1) * U x m =
    2 * (-1) ^ (m + 1) * x ^ (m + 2).choose 2 := by
  have hA := lemmaP231_A x m
  have hB := lemmaP231_B x (m + 1)
  rw [← hB, show 3 * m + 1 = (m + 1) + 2 * m by omega, pow_add,
    show 2 * (m + 1) = (m + 1) + (m + 1) by omega, pow_add]
  linear_combination (-x ^ (m + 1)) * hA

lemma pow_mul_pow_sub (k A B C D : ℕ) (hB : B ≤ A) (h : k + A + D = C + B) :
    x ^ k * x ^ (A - B) = x ^ (C - D) := by
  rw [← pow_add]; congr 1; omega

lemma choose_two_even (n : ℕ) : (2 * n + 2).choose 2 = (n + 1) * (2 * n + 1) := by
  rw [Nat.choose_two_right, show 2 * n + 2 - 1 = 2 * n + 1 by omega,
    show (2 * n + 2) * (2 * n + 1) = 2 * ((n + 1) * (2 * n + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

lemma choose_two_odd (n : ℕ) : (2 * n + 3).choose 2 = (2 * n + 3) * (n + 1) := by
  rw [Nat.choose_two_right, show 2 * n + 3 - 1 = 2 * (n + 1) by omega, mul_left_comm,
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- **Lemma P231 (D)**: `U_{2n} = −2x^{3n²−2n}Σ_{j<n} x^{−j²−j}` and
`U_{2n+1} = x^{3n²+n}Σ_{|j|≤n} x^{−j²}`, with the exponents written as natural numbers.

Scope: any commutative ring `R`, any `x : R`; `U_n`, `W_n` as in §0 of v207 (`U`, `W`); the
negative exponents of the statement are absorbed: `x^{3n²−2n−j²−j}` and `x^{3n²+n−j²}` as natural
powers, and `Σ_{|j|≤n} x^{−j²}` as `1 + 2Σ_{j<n} x^{−(j+1)²}`.

[formalises: v207 Lemma P231 (D)] -/
lemma lemmaP231_D (n : ℕ) :
    U x (2 * n) = -2 * ∑ j ∈ range n, x ^ (3 * n ^ 2 - (2 * n + j ^ 2 + j)) ∧
    U x (2 * n + 1) = x ^ (3 * n ^ 2 + n) +
      2 * ∑ j ∈ range n, x ^ (3 * n ^ 2 + n - (j + 1) ^ 2) := by
  induction n with
  | zero => simp [U_zero, U_one]
  | succ n ih =>
    have c1 := lemmaP231_C x (2 * n)
    have c2 := lemmaP231_C x (2 * n + 1)
    rw [show 2 * n + 2 = 2 * (n + 1) by omega, ih.1, sub_eq_iff_eq_add] at c1
    rw [show 2 * n + 1 + 2 = 2 * (n + 1) + 1 by omega, ih.2, sub_eq_iff_eq_add] at c2
    have t0 : (-1 : R) ^ (2 * n + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have t0' : (-1 : R) ^ (2 * n + 1 + 1) = 1 := by rw [pow_succ, t0]; ring
    constructor
    · have t1 : x ^ (2 * (n + 1)).choose 2 =
          x ^ (3 * (n + 1) ^ 2 - (2 * (n + 1) + n ^ 2 + n)) := by
        congr 1; rw [show 2 * (n + 1) = 2 * n + 2 by ring, choose_two_even]
        refine (Nat.sub_eq_of_eq_add ?_).symm; ring
      have t2 : x ^ (3 * (2 * n) + 1) * ∑ j ∈ range n, x ^ (3 * n ^ 2 - (2 * n + j ^ 2 + j)) =
          ∑ j ∈ range n, x ^ (3 * (n + 1) ^ 2 - (2 * (n + 1) + j ^ 2 + j)) := by
        rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.1 hj
        exact pow_mul_pow_sub x _ _ _ _ _ (by nlinarith) (by ring)
      rw [c1, sum_range_succ, t0, t1, ← t2]; ring
    · have t1 : x ^ (2 * (n + 1) + 1).choose 2 = x ^ (3 * (n + 1) ^ 2 + (n + 1) - (n + 1) ^ 2) := by
        congr 1; rw [show 2 * (n + 1) + 1 = 2 * n + 3 by ring, choose_two_odd]
        refine (Nat.sub_eq_of_eq_add ?_).symm; ring
      have t2 : x ^ (3 * (2 * n + 1) + 1) * ∑ j ∈ range n, x ^ (3 * n ^ 2 + n - (j + 1) ^ 2) =
          ∑ j ∈ range n, x ^ (3 * (n + 1) ^ 2 + (n + 1) - (j + 1) ^ 2) := by
        rw [mul_sum]; refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.1 hj
        exact pow_mul_pow_sub x _ _ _ _ _ (by nlinarith) (by ring)
      have t3 : x ^ (3 * (2 * n + 1) + 1) * x ^ (3 * n ^ 2 + n) =
          x ^ (3 * (n + 1) ^ 2 + (n + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [c2, sum_range_succ, t0', t1, ← t2, ← t3]; ring

/-- **Lemma P231**, all four parts: (A) `W_n + xⁿU_n + x^{2n−2}U_{n−1} = 0` (`n ≥ 1`), (B)
`xⁿW_n + x^{2n}U_n + U_{n+1} = 2(−1)ⁿx^{n(n+1)/2}`, (C) `U_{n+1} − x^{3n−2}U_{n−1} =
2(−1)ⁿx^{n(n+1)/2}` (`n ≥ 1`) and (D) the closed forms of `U_{2n}`, `U_{2n+1}`.

Scope: any commutative ring `R`, any `x : R`; in (A) and (C) `n = m + 1`, `n(n+1)/2` as
`(n + 1).choose 2`, and in (D) the negative exponents absorbed into natural powers.

[formalises: v207 Lemma P231] -/
theorem lemmaP231 :
    (∀ m, W x (m + 1) + x ^ (m + 1) * U x (m + 1) + x ^ (2 * m) * U x m = 0) ∧
    (∀ n, x ^ n * W x n + x ^ (2 * n) * U x n + U x (n + 1) =
      2 * (-1) ^ n * x ^ (n + 1).choose 2) ∧
    (∀ m, U x (m + 2) - x ^ (3 * m + 1) * U x m = 2 * (-1) ^ (m + 1) * x ^ (m + 2).choose 2) ∧
    (∀ n, U x (2 * n) = -2 * ∑ j ∈ range n, x ^ (3 * n ^ 2 - (2 * n + j ^ 2 + j)) ∧
      U x (2 * n + 1) = x ^ (3 * n ^ 2 + n) +
        2 * ∑ j ∈ range n, x ^ (3 * n ^ 2 + n - (j + 1) ^ 2)) :=
  ⟨lemmaP231_A x, lemmaP231_B x, lemmaP231_C x, lemmaP231_D x⟩

/-! ## Lemma P232: the inversion of Bailey pairs and the pair of `ℱ₀` -/

/-- `Σ_{k≤m} [m; k]·(−1)^{m−k}x^{C(m−k,2)}·y^k = Π_{i<m} (y − x^i)`. -/
lemma sum_qChoose_sg (m : ℕ) (y : R) :
    ∑ k ∈ range (m + 1), qChoose x m k * sg x (m - k) * y ^ k = ∏ i ∈ range m, (y - x ^ i) := by
  induction m with
  | zero => simp [sg]
  | succ m ih =>
    rw [prod_range_succ, ← ih, sum_mul]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, sum_range_succ' (fun i ↦ qChoose x m i * sg x (m - i) * y ^ i * x ^ m),
      sum_range_succ']
    simp only [qChoose_succ_succ, add_mul, sum_add_distrib, qChoose_zero, pow_zero, mul_one,
      Nat.sub_zero, show ∀ k, m + 1 - (k + 1) = m - k from fun k ↦ by omega]
    rw [sum_range_succ (fun k ↦ x ^ (k + 1) * qChoose x m (k + 1) * sg x (m - k) * y ^ (k + 1)),
      qChoose_eq_zero_of_lt (by omega)]
    have e : ∀ k ∈ range m, x ^ (k + 1) * qChoose x m (k + 1) * sg x (m - k) * y ^ (k + 1) =
        -(qChoose x m (k + 1) * sg x (m - (k + 1)) * y ^ (k + 1) * x ^ m) := by
      intro k hk
      have := mem_range.1 hk
      rw [show m - k = (m - (k + 1)) + 1 by omega, sg_succ,
        show x ^ m = x ^ (k + 1) * x ^ (m - (k + 1)) by rw [← pow_add]; congr 1; omega]
      ring
    have e2 : ∑ k ∈ range (m + 1), qChoose x m k * sg x (m - k) * y ^ (k + 1) =
        ∑ k ∈ range (m + 1), qChoose x m k * sg x (m - k) * y ^ k * y :=
      sum_congr rfl fun k _ ↦ by ring
    rw [sum_congr rfl e, sum_neg_distrib, sg_succ, e2]
    ring

/-- The orthogonality: `Σ_{k≤m} (−1)^{m−k}x^{C(m−k,2)}[m; k](a x^k; x)_{m−1} = 0` for `m ≥ 1`. -/
lemma sum_orth (m : ℕ) (hm : 1 ≤ m) (a : R) :
    ∑ k ∈ range (m + 1), sg x (m - k) * qChoose x m k * (a * x ^ k; x)_(m - 1) = 0 := by
  simp_rw [qPochhammer_eq_sum_qChoose (a := a * x ^ _), mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun s hs ↦ ?_
  have hs' := mem_range.1 hs
  have h := sum_qChoose_sg x m (x ^ s)
  rw [prod_eq_zero (mem_range.2 (show s < m by omega)) (sub_self _)] at h
  rw [← mul_zero (qChoose x (m - 1) s * (-a) ^ s * x ^ s.choose 2), ← h, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← neg_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm k s]
  ring

/-- `β_n = (x)_n/(x)_{2n}`, the `β` of the pair of `ℱ₀`. -/
noncomputable def βP (n : ℕ) : R := (x; x)_n * bInv (x; x)_(2 * n)

/-- `α₀ = 1`, `α_n = 2(−1)ⁿx^{n(n+1)/2} − (1 − xⁿ)x^{2n−2}U_{n−1}`. -/
noncomputable def αP (n : ℕ) : R :=
  if n = 0 then 1 else
    2 * (-1) ^ n * x ^ (n + 1).choose 2 - (1 - x ^ n) * x ^ (2 * n - 2) * U x (n - 1)

lemma W_zero : W x 0 = 1 := by simp [W, sg]

lemma W_one : W x 1 = -x := by
  simp [W, sum_range_succ, sg, qPochhammer_succ]; ring

section Inversion

variable {x}
variable (hx : ∀ k, IsUnit (x; x)_k)
include hx

/-- The coefficient `(−1)^{n−j}x^{C(n−j,2)}(x)_{n+j−1}/(x)_{n−j}` of the inversion. -/
noncomputable def cA (n j : ℕ) : R := sg x (n - j) * (x; x)_(n + j - 1) * bInv (x; x)_(n - j)

omit hx in
/-- The inverse of the Bailey matrix relative to `1`. -/
noncomputable def invA (β : ℕ → R) (n : ℕ) : R :=
  if n = 0 then β 0 else (1 - x ^ (2 * n)) * ∑ j ∈ range (n + 1), cA (x := x) n j * β j

omit hx in
/-- The Bailey matrix relative to `1`. -/
noncomputable def bailB (α : ℕ → R) (n : ℕ) : R :=
  ∑ r ∈ range (n + 1), α r * bInv (x; x)_(n - r) * bInv (x; x)_(n + r)

lemma orth (r m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range (m + 1), cA (x := x) (r + m) (r + k) * bInv (x; x)_k * bInv (x; x)_(r + k + r) =
      0 := by
  refine (hx m).mul_left_cancel ?_
  rw [mul_zero, mul_sum, ← sum_orth x m hm (x ^ (2 * r + 1))]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) (show k ≤ m by omega)
  have q2 := qPochhammer_add' (a := x) (q := x) (r + k + r) (m - 1)
  rw [show r + k + r + (m - 1) = r + m + (r + k) - 1 by omega, ← pow_succ',
    show r + k + r + 1 = 2 * r + 1 + k by omega, pow_add] at q2
  rw [cA, show r + m - (r + k) = m - k by omega, q2]
  have u1 := (hx k).mul_bInv_cancel
  have u2 := (hx (m - k)).mul_bInv_cancel
  have u3 := (hx (r + k + r)).mul_bInv_cancel
  rw [← q1]
  linear_combination (sg x (m - k) * (x ^ (2 * r + 1) * x ^ k; x)_(m - 1) * qChoose x m k) *
    ((x; x)_(m - k) * bInv (x; x)_(m - k) * ((x; x)_k * bInv (x; x)_k) * u3 +
      (x; x)_(m - k) * bInv (x; x)_(m - k) * u1 + u2)

lemma diag (n : ℕ) (hn : 1 ≤ n) :
    (1 - x ^ (2 * n)) * (cA (x := x) n n * bInv (x; x)_0 * bInv (x; x)_(n + n)) = 1 := by
  have e : (x; x)_(n + n) = (x; x)_(n + n - 1) * (1 - x ^ (2 * n)) := by
    conv_lhs => rw [show n + n = (n + n - 1) + 1 by omega, qPochhammer_succ', ← pow_succ',
      show n + n - 1 + 1 = 2 * n by omega]
  rw [cA, Nat.sub_self, qPochhammer_zero, bInv_one, sg, pow_zero, Nat.choose_zero_succ, pow_zero]
  have u := (hx (n + n)).mul_bInv_cancel
  rw [e] at u ⊢
  linear_combination u

lemma invA_bailB (α : ℕ → R) (n : ℕ) : invA (x := x) (bailB (x := x) α) n = α n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invA, bailB]
  rw [invA, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hs : ∑ j ∈ range (n + 1), cA (x := x) n j * bailB (x := x) α j = ∑ j ∈ range (n + 1),
      ∑ r ∈ range (j + 1), cA (x := x) n j * (α r * bInv (x; x)_(j - r) * bInv (x; x)_(j + r)) := by
    simp only [bailB, mul_sum]
  rw [hs, sum_triangle_reindex n (fun r j ↦ cA (x := x) n j * (α r * bInv (x; x)_(j - r) *
    bInv (x; x)_(j + r))), mul_sum, sum_range_succ, sum_eq_zero, zero_add]
  · rw [Nat.sub_self, zero_add, sum_range_one, add_zero, Nat.sub_self]
    linear_combination α n * diag hx n hn
  · intro r hr
    have hr' := mem_range.1 hr
    have o := orth hx r (n - r) (by omega)
    rw [show r + (n - r) = n by omega] at o
    rw [← mul_zero ((1 - x ^ (2 * n)) * α r), ← o, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show r + k - r = k by omega, show r + k + r = r + k + r from rfl]
    ring

lemma invA_inj_aux (β β' : ℕ → R) (h : ∀ n, invA (x := x) β n = invA (x := x) β' n) :
    ∀ n, ∀ j ≤ n, β j = β' j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa [invA] using h 0
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · exact ih j (by omega)
    obtain rfl : j = n + 1 := by omega
    have := h (n + 1)
    rw [invA, invA, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), sum_range_succ,
      sum_range_succ (fun j ↦ cA (x := x) (n + 1) j * β' j) (n + 1),
      sum_congr rfl fun i hi ↦ by rw [ih i (by have := mem_range.1 hi; omega)]] at this
    have e := diag hx (n + 1) (by omega)
    have hu : IsUnit ((1 - x ^ (2 * (n + 1))) * cA (x := x) (n + 1) (n + 1)) :=
      IsUnit.of_mul_eq_one (bInv (x; x)_0 * bInv (x; x)_(n + 1 + (n + 1))) (by linear_combination e)
    refine hu.mul_left_cancel ?_
    linear_combination this

/-- **The inversion of Bailey pairs relative to `1`** (classical; Andrews):
`α₀ = β₀`, `α_n = (1 − x^{2n})Σ_{j≤n} (−1)^{n−j}x^{C(n−j,2)}(x)_{n+j−1}β_j/(x)_{n−j}` gives a
Bailey pair. -/
theorem isBaileyPair_invA (β : ℕ → R) : Bailey.IsBaileyPair 1 x (invA (x := x) β) β := by
  intro n
  have h := invA_inj_aux hx (bailB (x := x) (invA (x := x) β)) β
    (fun n ↦ invA_bailB hx (invA (x := x) β) n) n n le_rfl
  rw [← h, bailB, one_mul]

lemma key2 (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    (1 - x ^ (2 * n)) * (x; x)_(n + j - 1) * bInv (x; x)_(n - j) * bInv (x; x)_(2 * j) =
      qChoose x (n + j) (2 * j) + x ^ (n + j) * qChoose x (n + j - 1) (2 * j) := by
  refine ((hx (n - j)).mul (hx (2 * j))).mul_left_injective ?_
  dsimp only
  have u1 := (hx (n - j)).mul_bInv_cancel
  have u2 := (hx (2 * j)).mul_bInv_cancel
  have q1 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) (show 2 * j ≤ n + j by omega)
  rw [show n + j - 2 * j = n - j by omega] at q1
  have e1 : (x; x)_(n + j) = (x; x)_(n + j - 1) * (1 - x ^ (n + j)) := by
    conv_lhs => rw [show n + j = (n + j - 1) + 1 by omega, qPochhammer_succ', ← pow_succ',
      show n + j - 1 + 1 = n + j by omega]
  have e2 : qChoose x (n + j - 1) (2 * j) * ((x; x)_(n - j) * (x; x)_(2 * j)) =
      (x; x)_(n + j - 1) * (1 - x ^ (n - j)) := by
    rcases Nat.lt_or_ge j n with h | h
    · have q2 := qChoose_mul_qPochhammer_mul_qPochhammer (q := x) (show 2 * j ≤ n + j - 1 by omega)
      rw [show n + j - 1 - 2 * j = n - j - 1 by omega] at q2
      rw [show n - j = (n - j - 1) + 1 by omega, qPochhammer_succ', ← pow_succ',
        show n - j - 1 + 1 = n - j by omega, ← q2]
      ring
    · obtain rfl : j = n := by omega
      rw [qChoose_eq_zero_of_lt (by omega), Nat.sub_self, pow_zero]; ring
  have e3 : x ^ (2 * n) = x ^ (n + j) * x ^ (n - j) := by rw [← pow_add]; congr 1; omega
  linear_combination (1 - x ^ (2 * n)) * (x; x)_(n + j - 1) *
    ((x; x)_(2 * j) * bInv (x; x)_(2 * j) * u1 + u2) - q1 - e1 - x ^ (n + j) * e2 -
    (x; x)_(n + j - 1) * e3

/-- `V_n = W_n − x^{2n−1}W_{n−1}` for `n ≥ 1` (`n = m + 1`), `V = invA β`, `β_n = (x)_n/(x)_{2n}`.
-/
lemma invA_βP (m : ℕ) : invA (x := x) (βP x) (m + 1) = W x (m + 1) - x ^ (2 * m + 1) * W x m := by
  rw [invA, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_sum]
  have t : ∀ j ∈ range (m + 1 + 1), (1 - x ^ (2 * (m + 1))) * (cA (x := x) (m + 1) j * βP x j) =
      sg x (m + 1 - j) * qChoose x (m + 1 + j) (2 * j) * (x; x)_j +
        sg x (m + 1 - j) * (x; x)_j * x ^ (m + 1 + j) * qChoose x (m + 1 + j - 1) (2 * j) := by
    intro j hj
    have k := key2 hx (m + 1) j (by omega) (by have := mem_range.1 hj; omega)
    rw [cA, βP]
    linear_combination sg x (m + 1 - j) * (x; x)_j * k
  rw [sum_congr rfl t, sum_add_distrib, ← W, sum_range_succ, qChoose_eq_zero_of_lt (by omega),
    mul_zero, add_zero, sub_eq_add_neg]
  congr 1
  rw [W, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  have := mem_range.1 hj
  rw [show m + 1 - j = (m - j) + 1 by omega, sg_succ, show m + 1 + j - 1 = m + j by omega,
    show x ^ (2 * m + 1) = x ^ (m - j) * x ^ (m + 1 + j) by rw [← pow_add]; congr 1; omega]
  ring

/-- **Lemma P232**: `β_n = (x)_n/(x)_{2n}`, `α₀ = 1`, `α_n = 2(−1)ⁿx^{n(n+1)/2} −
(1 − xⁿ)x^{2n−2}U_{n−1}` is a Bailey pair relative to `1`.

Scope: any commutative ring `R` and `x : R` with `(x; x)_k` a unit for every `k` (so
`1/(x)_k` makes sense); Bailey pair relative to `1` in the sense of `Bailey.IsBaileyPair`. The
inversion of Bailey pairs is proved here (`isBaileyPair_invA`), not assumed.

[formalises: v207 Lemma P232] -/
theorem lemmaP232 : Bailey.IsBaileyPair 1 x (αP x) (βP x) := by
  have h : invA (x := x) (βP x) = αP x := by
    funext n
    rcases n with _ | m
    · simp [invA, αP, βP]
    rw [invA_βP hx, αP, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      show m + 1 - 1 = m by omega]
    rcases m with _ | k
    · rw [W_one, W_zero, U_zero]; norm_num; ring
    have a1 := lemmaP231_A x (k + 1)
    have a0 := lemmaP231_A x k
    have c := lemmaP231_C x k
    rw [show (k + 1 + 1 + 1).choose 2 = (k + 2).choose 2 + (k + 2) by
      rw [Nat.choose_succ_succ' (k + 2), Nat.choose_one_right]; ring]
    rw [show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega, show 2 * (k + 1) = 2 * k + 2 by ring] at *
    linear_combination a1 - x ^ (2 * (k + 1) + 1) * a0 - x ^ (k + 2) * c
  rw [← h]
  exact isBaileyPair_invA hx _

end Inversion

end Poly

/-! ## Lemma P233 (i): the derivative at `ρ = 1`, through the dual numbers -/

section Dual

open PowerSeries Filter Topology MockTheta.ZS MockTheta.V206
open scoped PowerSeries.DiscreteTopology

variable {K : Type*} [Field K]

/-- `ι : K⟦X⟧ → D⟦X⟧`, `D = K[ε]/(ε²)`. -/
noncomputable abbrev ιD : K⟦X⟧ →+* (DualNumber K)⟦X⟧ :=
  PowerSeries.map (algebraMap K (DualNumber K))

/-- `ε = 0`: `D⟦X⟧ → K⟦X⟧`. -/
noncomputable abbrev φD : (DualNumber K)⟦X⟧ →+* K⟦X⟧ :=
  PowerSeries.map (TrivSqZeroExt.fstHom K K K).toRingHom

/-- `ε` in `D⟦X⟧`. -/
noncomputable def εD : (DualNumber K)⟦X⟧ := C DualNumber.eps

lemma continuous_psmap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Continuous (PowerSeries.map f) := by
  refine continuous_iff_continuousAt.2 fun g ↦ ?_
  have h := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const id (𝓝 g) g).1
    tendsto_id
  refine (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).2 fun d ↦ ?_
  exact (h d).mono fun x hx ↦ by simp only [id] at hx; simp [coeff_map, hx]

lemma εD_sq : (εD (K := K)) * εD = 0 := by
  rw [εD, ← map_mul, DualNumber.eps_mul_eps, map_zero]

lemma εD_mul (u : (DualNumber K)⟦X⟧) : εD * u = εD * ιD (φD u) := by
  ext n <;> simp [εD, coeff_C_mul, coeff_map, TrivSqZeroExt.algebraMap_eq_inl]

lemma eq_zero_of_εD_mul {a : K⟦X⟧} (h : εD * ιD a = 0) : a = 0 := by
  ext n
  have := congrArg (fun w ↦ (coeff n w).snd) h
  simpa [εD, coeff_C_mul, coeff_map, TrivSqZeroExt.algebraMap_eq_inl] using this

lemma φD_ιD (a : K⟦X⟧) : φD (ιD a) = a := by ext; simp [coeff_map]

lemma φD_εD : φD (εD (K := K)) = 0 := by ext; simp [εD]

/-- `((1 − ε)a; q)_N = (a; q)_N·(1 + ε·Σ_{i<N} aqⁱ/(1 − aqⁱ))`. -/
lemma poch_ρ (a q : K⟦X⟧) (hu : ∀ i, IsUnit (1 - a * q ^ i)) (N : ℕ) :
    ((1 - εD (K := K)) * ιD a; ιD q)_N = ιD (a; q)_N *
      (1 + εD (K := K) * ιD (∑ i ∈ Finset.range N, a * q ^ i * bInv (1 - a * q ^ i))) := by
  induction N with
  | zero => simp [εD]
  | succ N ih =>
    rw [qPochhammer_succ', qPochhammer_succ', ih, Finset.sum_range_succ]
    have hc : (1 - a * q ^ N) * (a * q ^ N * bInv (1 - a * q ^ N)) = a * q ^ N := by
      rw [mul_comm (a * q ^ N), ← mul_assoc, (hu N).mul_bInv_cancel, one_mul]
    have hc' := congrArg ιD hc
    simp only [map_mul, map_sub, map_one, map_pow, map_add] at hc' ⊢
    linear_combination (-(ιD (a; q)_N * εD (K := K))) * hc' +
      (ιD (a; q)_N * ιD (∑ i ∈ Finset.range N, a * q ^ i * bInv (1 - a * q ^ i)) *
        ιD a * ιD q ^ N) * εD_sq (K := K)

lemma pochInf_ρ (a q : K⟦X⟧) (hq : IsTopologicallyNilpotent q)
    (hq' : IsTopologicallyNilpotent (ιD q)) (hu : ∀ i, IsUnit (1 - a * q ^ i)) (S : K⟦X⟧)
    (hS : HasSum (fun i ↦ a * q ^ i * bInv (1 - a * q ^ i)) S) :
    ((1 - εD (K := K)) * ιD a; ιD q)_∞ = ιD (a; q)_∞ * (1 + εD (K := K) * ιD S) := by
  have c := continuous_psmap (algebraMap K (DualNumber K))
  have h1 := tendsto_qPochhammer_qPochhammerInf (a := (1 - εD (K := K)) * ιD a) hq'
  have h2 : Tendsto (fun N ↦ ιD (a; q)_N *
      (1 + εD (K := K) * ιD (∑ i ∈ Finset.range N, a * q ^ i * bInv (1 - a * q ^ i)))) atTop
      (𝓝 (ιD (a; q)_∞ * (1 + εD (K := K) * ιD S))) :=
    ((c.tendsto _).comp (tendsto_qPochhammer_qPochhammerInf hq)).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul ((c.tendsto _).comp hS.tendsto_sum_nat)))
  exact tendsto_nhds_unique (h1.congr fun N ↦ poch_ρ a q hu N) h2

instance isLocalHom_fstHom : IsLocalHom (TrivSqZeroExt.fstHom K K K).toRingHom :=
  ⟨fun d h ↦ TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by simpa using h)⟩

/-- The terms `(Q; p)_n Qⁿ/((p; p)_n(1 − pⁿ))` of Lemma P233 (i), `p = Q²`, `n = m + 1`. -/
noncomputable def f1 (m : ℕ) : K⟦X⟧ := ((X : K⟦X⟧); X ^ 2)_(m + 1) * X ^ (m + 1) *
    bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) * bInv (1 - X ^ (2 * (m + 1)))

/-- The terms `Q^{2i+1}/(1 − Q^{2i+1}) − Q^{2i+2}/(1 − Q^{2i+2})` of `Λ`. -/
noncomputable def LamT (i : ℕ) : K⟦X⟧ :=
  X ^ (2 * i + 1) * bInv (1 - X ^ (2 * i + 1)) - X ^ (2 * i + 2) * bInv (1 - X ^ (2 * i + 2))

/-- `Λ = Σ_{i≥0} [Q^{2i+1}/(1 − Q^{2i+1}) − Q^{2i+2}/(1 − Q^{2i+2})]`. -/
noncomputable def Lam : K⟦X⟧ := ∑' i, LamT i

lemma hasSum_Lam : HasSum LamT (Lam (K := K)) :=
  (summable_of_dvd fun i ↦ dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)).hasSum

lemma isUnit_one_sub_X_pow {k : ℕ} (hk : 0 < k) : IsUnit (1 - (X : K⟦X⟧) ^ k) :=
  isUnit_of_cc (by simp [zero_pow hk.ne'])

/-- The sums `Σ_i aqⁱ/(1 − aqⁱ)`, `q = Q²`, `a = Q^j`. -/
noncomputable def cS (j : ℕ) : K⟦X⟧ :=
  ∑' i, X ^ j * ((X : K⟦X⟧) ^ 2) ^ i * bInv (1 - X ^ j * (X ^ 2) ^ i)

lemma hasSum_cS (j : ℕ) :
    HasSum (fun i ↦ X ^ j * ((X : K⟦X⟧) ^ 2) ^ i * bInv (1 - X ^ j * (X ^ 2) ^ i)) (cS j) :=
  (summable_of_dvd fun i ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by
    rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _) _).hasSum

lemma isUnit_cS {j : ℕ} (hj : 0 < j) (i : ℕ) : IsUnit (1 - (X : K⟦X⟧) ^ j * (X ^ 2) ^ i) := by
  rw [← pow_mul, ← pow_add]
  exact isUnit_one_sub_X_pow (by omega)

lemma Lam_eq : (Lam : K⟦X⟧) = cS 1 - cS 2 := by
  have h := (hasSum_cS (K := K) 1).sub (hasSum_cS 2)
  have h' : HasSum LamT (cS 1 - cS 2 : K⟦X⟧) := by
    convert h using 1
    funext i
    rw [LamT, ← pow_mul, ← pow_add, ← pow_add, show 1 + 2 * i = 2 * i + 1 by ring,
      show 2 + 2 * i = 2 * i + 2 by ring]
  exact hasSum_Lam.unique h' 

/-- **Lemma P233 (i)**: `Σ_{n≥1} (Q; p)_n·Qⁿ/((p; p)_n(1 − pⁿ)) = Λ`, `p = Q²`. Proof: q-Gauss
with `a = ρ`, `b = Q`, `c = ρp` over `K[ε]/(ε²)`, at `ρ = 1 − ε`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `Λ` is `Lam`; `1/…` as `bInv`. The
derivative at `ρ = 1` of the proof is replaced by dual numbers.

[formalises: v207 Lemma P233 (i)] -/
theorem lemmaP233_i : HasSum f1 (Lam (K := K)) := by
  have hs : Summable (f1 (K := K)) := summable_of_dvd fun m ↦ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _) _
  set L := ∑' m, (f1 (K := K) m) with hL
  set ρ : (DualNumber K)⟦X⟧ := 1 - εD with hρ
  set q : (DualNumber K)⟦X⟧ := ιD ((X : K⟦X⟧) ^ 2) with hq_def
  have hq : IsTopologicallyNilpotent q := by simp [q]
  have hX : IsTopologicallyNilpotent (ιD (X : K⟦X⟧)) := by simp
  have hρq : IsTopologicallyNilpotent (ρ * q) := by simp [q]
  have G := qHypergeometric_Gauss' (x := ρ) (y := ιD X) (t := ιD X) hq hX hX
    (isUnit_qPochhammerInf (by simp) hq) (isUnit_qPochhammerInf (by simp) hq)
  -- the terms of the left side
  have gm : ∀ m, qHypergeometricInner q ![ρ, ιD X] ![ρ * ιD X * ιD X] (ιD X) 0 (m + 1) =
      εD * ιD (f1 m) := by
    intro m
    have h1 : (ρ; q)_(m + 1) = εD * (ρ * q; q)_m := by
      rw [qPochhammer_succ, hρ]; ring_nf
    have h2 : (ρ * ιD X * ιD X; q)_(m + 1) = (ρ * q; q)_m * (1 - ρ * q * q ^ m) := by
      rw [show ρ * ιD X * ιD X = ρ * q by simp [q]; ring, qPochhammer_succ']
    have hu1 : IsUnit (ρ * q; q)_m := isUnit_qPochhammer hρq hq m
    have hu2 : IsUnit (1 - ρ * q * q ^ m) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp [q, ρ, εD]
    set u := (ιD (X : K⟦X⟧); q)_(m + 1) * bInv (q; q)_(m + 1) * bInv (1 - ρ * q * q ^ m) *
      ιD (X : K⟦X⟧) ^ (m + 1) with hu
    have e1 : qHypergeometricInner q ![ρ, ιD X] ![ρ * ιD X * ιD X] (ιD X) 0 (m + 1) =
        εD * u := by
      simp only [qHypergeometricInner, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, pow_zero, mul_one]
      rw [h1, h2, hu1.bInv_mul hu2, hu]
      linear_combination (εD * (ιD (X : K⟦X⟧); q)_(m + 1) * bInv (q; q)_(m + 1) *
        bInv (1 - ρ * q * q ^ m) * ιD (X : K⟦X⟧) ^ (m + 1)) * hu1.mul_bInv_cancel
    rw [e1, εD_mul]
    congr 2
    rw [hu]
    simp only [map_mul, map_bInv', map_qPochhammer, φD_ιD, map_sub, map_one, map_pow, hρ, φD_εD,
      q, sub_zero, one_mul, f1]
    rw [show ((X : K⟦X⟧) ^ 2 * (X ^ 2) ^ m) = X ^ (2 * (m + 1)) by ring]
    ring
  have h0 : qHypergeometricInner q ![ρ, ιD X] ![ρ * ιD X * ιD X] (ιD X) 0 0 = 1 := by
    simp [qHypergeometricInner]
  have hg : HasSum (fun n ↦ qHypergeometricInner q ![ρ, ιD X] ![ρ * ιD X * ιD X] (ιD X) 0 n)
      (1 + εD * ιD L) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, h0, add_sub_cancel_left]
    simp_rw [gm]
    exact (hs.hasSum.map ιD (continuous_psmap (algebraMap K (DualNumber K)))).mul_left εD
  have hX2 : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) := tn_X_pow (by norm_num)
  have P1 := pochInf_ρ ((X : K⟦X⟧) ^ 1) (X ^ 2) hX2 hq (isUnit_cS one_pos) (cS 1) (hasSum_cS 1)
  have P2 := pochInf_ρ ((X : K⟦X⟧) ^ 2) (X ^ 2) hX2 hq (isUnit_cS two_pos) (cS 2) (hasSum_cS 2)
  rw [pow_one] at P1
  have hU : IsUnit (ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (1 + εD * ιD (cS 2))) := by
    rw [← P2]; exact isUnit_qPochhammerInf (by simp) hq
  have hV : IsUnit (ιD ((X : K⟦X⟧); X ^ 2)_∞) := (isUnit_qPochhammerInf tn_X hX2).map ιD
  have E1 : (ρ * ιD X; q)_∞ = ιD ((X : K⟦X⟧); X ^ 2)_∞ * (1 + εD * ιD (cS 1)) := P1
  have E2 : (ιD X * ιD X; q)_∞ = ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ := by
    rw [map_qPochhammerInf ιD (continuous_psmap (algebraMap K (DualNumber K)))
      ((X : K⟦X⟧) ^ 2) hX2, hq_def, map_pow, sq]
  have E3 : (ρ * ιD X * ιD X; q)_∞ = ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (1 + εD * ιD (cS 2)) := by
    rw [← P2, mul_assoc, ← sq, ← map_pow]
  have E4 : (ιD X; q)_∞ = ιD ((X : K⟦X⟧); X ^ 2)_∞ :=
    (map_qPochhammerInf ιD (continuous_psmap (algebraMap K (DualNumber K))) (X : K⟦X⟧) hX2).symm
  have G1 : (∑' n, qHypergeometricInner q ![ρ, ιD X] ![ρ * ιD X * ιD X] (ιD X) 0 n) =
      (ρ * ιD X; q)_∞ * (ιD X * ιD X; q)_∞ * bInv (ρ * ιD X * ιD X; q)_∞ * bInv (ιD X; q)_∞ := G
  rw [hg.tsum_eq, E1, E2, E3, E4] at G1
  set A := ιD ((X : K⟦X⟧); X ^ 2)_∞ * (1 + εD * ιD (cS 1)) * ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞
  have e : (1 + εD * ιD L) * (ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * (1 + εD * ιD (cS 2))) *
      ιD ((X : K⟦X⟧); X ^ 2)_∞ = A := by
    rw [G1]
    linear_combination (A * ιD ((X : K⟦X⟧); X ^ 2)_∞ * bInv (ιD ((X : K⟦X⟧); X ^ 2)_∞)) *
      hU.bInv_mul_cancel + A * hV.bInv_mul_cancel
  have key : εD * ιD (((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * ((X : K⟦X⟧); X ^ 2)_∞ *
      (L + cS 2 - cS 1)) = 0 := by
    simp only [A, map_mul, map_add, map_sub] at e ⊢
    linear_combination e - (ιD ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ * ιD ((X : K⟦X⟧); X ^ 2)_∞ * ιD L *
      ιD (cS 2)) * εD_sq (K := K)
  have k2 := eq_zero_of_εD_mul key
  rcases mul_eq_zero.1 k2 with h | h
  · exact absurd h ((isUnit_qPochhammerInf hX2 hX2).mul (isUnit_qPochhammerInf tn_X hX2)).ne_zero
  · rw [Lam_eq, show cS 1 - cS 2 = L by linear_combination -h]
    exact hs.hasSum

/-! ## Lemma P233 (ii): the divisor count, as the pairing `(d, e) ↔ (e, d)` -/

/-- `(−1)ⁿQ^{n²+2n}/(1 − Q^{2n})`, `n = m + 1`. -/
noncomputable def S2T (m : ℕ) : K⟦X⟧ :=
  (-1) ^ (m + 1) * X ^ ((m + 1) ^ 2 + 2 * (m + 1)) * bInv (1 - X ^ (2 * (m + 1)))

/-- `Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n})`. -/
noncomputable def S2 : K⟦X⟧ := ∑' m, S2T m

lemma hasSum_S2 : HasSum S2T (S2 (K := K)) :=
  (summable_of_dvd fun m ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _
    (by nlinarith)) _) _).hasSum

/-- `(−1)^d Q^{(d+1)(e+1)}`. -/
noncomputable def Fde (p : ℕ × ℕ) : K⟦X⟧ := (-1) ^ p.1 * X ^ ((p.1 + 1) * (p.2 + 1))

lemma X_pow_dvd_Fde (p : ℕ × ℕ) : (X : K⟦X⟧) ^ (p.1 + p.2) ∣ Fde p :=
  dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _

lemma summable_ite (P : ℕ × ℕ → Prop) [DecidablePred P] (f : ℕ × ℕ → K⟦X⟧)
    (h : ∀ p, (X : K⟦X⟧) ^ (p.1 + p.2) ∣ f p) :
    Summable fun p ↦ if P p then f p else 0 :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦ by
    split_ifs
    · exact h p
    · exact dvd_zero _

lemma hasSum_geomX (c : K⟦X⟧) (k : ℕ) (hk : 0 < k) :
    HasSum (fun e : ℕ ↦ c * X ^ (k * (e + 1))) (c * X ^ k * bInv (1 - X ^ k)) := by
  have h := (hasSum_geom (K := K) (X ^ k) (by simp [zero_pow hk.ne'])).mul_left (c * X ^ k)
  convert h using 2 with e
  rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring

/-- `Λ = Σ_{d,e} (−1)^d Q^{(d+1)(e+1)}`. -/
lemma hasSum_Fde : HasSum Fde (Lam (K := K)) := by
  have hs : Summable (Fde (K := K)) := summable_of_dvd' tendsto_add_cofinite X_pow_dvd_Fde
  set g : ℕ → K⟦X⟧ := fun d ↦ (-1) ^ d * X ^ (d + 1) * bInv (1 - X ^ (d + 1)) with hg
  have h1 : HasSum g (∑' p, Fde p) := hs.hasSum.prod_fiberwise fun d ↦ by
    convert hasSum_geomX (K := K) ((-1) ^ d) (d + 1) (by omega) using 1
    funext e; rfl
  have he : Summable fun i ↦ g (2 * i) := summable_of_dvd fun i ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have ho : Summable fun i ↦ g (2 * i + 1) := summable_of_dvd fun i ↦
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have h2 := he.hasSum.even_add_odd ho.hasSum
  have h3 : HasSum LamT (∑' i, g (2 * i) + ∑' i, g (2 * i + 1)) := by
    convert he.hasSum.add ho.hasSum using 1
    funext i
    have a1 : (-1 : K⟦X⟧) ^ (2 * i) = 1 := by rw [pow_mul]; simp
    have a2 : (-1 : K⟦X⟧) ^ (2 * i + 1) = -1 := by rw [pow_succ, a1]; simp
    change LamT i = g (2 * i) + g (2 * i + 1)
    simp only [hg]
    rw [a1, a2, LamT, show 2 * i + 1 + 1 = 2 * i + 2 by ring]
    ring
  rw [hasSum_Lam.unique h3, ← h1.unique h2]
  exact hs.hasSum

/-- **Lemma P233 (ii)**: `Λ + 2Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ_{m≥1} (−1)^{m+1}Q^{m²}`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `Λ + 2·S₂` with `S₂` the sum over `n ≥ 1`
(`S2`), the right side indexed by `m + 1`.

[formalises: v207 Lemma P233 (ii)] -/
theorem lemmaP233_ii :
    HasSum (fun m : ℕ ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (Lam + 2 * S2) := by
  have dv := X_pow_dvd_Fde (K := K)
  set Fd : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 = p.2 then Fde p else 0
  set Flt : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 < p.2 then Fde p else 0
  set Fgt : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.2 < p.1 then Fde p else 0
  set Fl : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.1 < p.2 then Fde p + Fde p.swap else 0
  have sd : Summable Fd := summable_ite _ _ dv
  have sl : Summable Flt := summable_ite _ _ dv
  have sg : Summable Fgt := summable_ite _ _ dv
  have hsplit : HasSum Fde (∑' p, Fd p + ∑' p, Flt p + ∑' p, Fgt p) := by
    convert (sd.hasSum.add sl.hasSum).add sg.hasSum using 1
    funext p
    simp only [Fd, Flt, Fgt]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hgt : HasSum (fun p : ℕ × ℕ ↦ if p.1 < p.2 then Fde p.swap else 0) (∑' p, Fgt p) := by
    rw [← (Equiv.prodComm ℕ ℕ).hasSum_iff]
    convert sg.hasSum using 1
    funext p
    simp [Fgt]
  have hl : HasSum Fl (∑' p, Flt p + ∑' p, Fgt p) := by
    convert sl.hasSum.add hgt using 1
    funext p
    simp only [Fl, Flt]
    split_ifs <;> simp
  -- the diagonal
  have hd : HasSum (fun m : ℕ ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (∑' p, Fd p) := by
    have inj : Function.Injective fun m : ℕ ↦ (m, m) := fun a b h ↦ by simpa using h
    have hf : ∀ p ∉ Set.range (fun m : ℕ ↦ (m, m)), Fd p = 0 := fun p hp ↦ by
      simp only [Fd]
      rw [ite_eq_right_iff]
      intro h
      exact absurd ⟨p.1, by ext <;> simp [h]⟩ hp
    convert (inj.hasSum_iff hf).2 sd.hasSum using 1
    funext m
    simp [Fd, Fde, sq]
  -- the pairs `d < e` of the same parity
  have hpair : HasSum (fun p : ℕ × ℕ ↦ 2 * (-1) ^ p.1 * (X : K⟦X⟧) ^ ((p.1 + 1) *
      (p.1 + 2 * p.2 + 3))) (∑' p, Flt p + ∑' p, Fgt p) := by
    have inj : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.1 + 2 * p.2 + 2) := fun a b h ↦ by
      simp only [Prod.mk.injEq] at h
      ext <;> omega
    have hf : ∀ p ∉ Set.range (fun p : ℕ × ℕ ↦ (p.1, p.1 + 2 * p.2 + 2)), Fl p = 0 := by
      intro p hp
      simp only [Fl]
      rw [ite_eq_right_iff]
      intro h
      rcases Nat.even_or_odd (p.2 - p.1) with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd ⟨(p.1, j - 1), by ext <;> simp; omega⟩ hp
      · have e : (-1 : K⟦X⟧) ^ p.2 = -(-1) ^ p.1 := by
          rw [show p.2 = p.1 + 2 * j + 1 by omega, pow_add, pow_add, pow_mul]; simp
        simp only [Fde, Prod.fst_swap, Prod.snd_swap]
        rw [e, mul_comm (p.2 + 1)]
        ring
    convert (inj.hasSum_iff hf).2 hl using 1
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Function.comp, Fl, Fde, Prod.swap, show a < a + 2 * b + 2 by omega, ↓reduceIte]
    have e1 : (-1 : K⟦X⟧) ^ (a + 2 * b + 2) = (-1) ^ a := by
      rw [show a + 2 * b + 2 = a + 2 * (b + 1) by ring, pow_add, pow_mul]; simp
    rw [e1, show (a + 2 * b + 2 + 1) * (a + 1) = (a + 1) * (a + 2 * b + 3) by ring,
      show (a + 1) * (a + 2 * b + 2 + 1) = (a + 1) * (a + 2 * b + 3) by ring]
    ring
  have hS : HasSum (fun p : ℕ × ℕ ↦ 2 * (-1) ^ p.1 * (X : K⟦X⟧) ^ ((p.1 + 1) *
      (p.1 + 2 * p.2 + 3))) (-2 * S2) := by
    have h := hpair.prod_fiberwise fun d ↦ by
      convert hasSum_geomX (K := K) (2 * (-1) ^ d * X ^ ((d + 1) * (d + 1))) (2 * (d + 1))
        (by omega) using 1
      funext k
      dsimp only
      rw [show (d + 1) * (d + 2 * k + 3) = (d + 1) * (d + 1) + 2 * (d + 1) * (k + 1) by ring,
        pow_add]
      ring
    have h' : HasSum (fun d ↦ -2 * S2T (K := K) d) (∑' p, Flt p + ∑' p, Fgt p) := by
      convert h using 1
      funext d
      rw [S2T, show (d + 1) ^ 2 + 2 * (d + 1) = (d + 1) * (d + 1) + 2 * (d + 1) by ring,
        pow_add, pow_succ]
      ring
    have v : (-2 * S2 : K⟦X⟧) = ∑' p, Flt p + ∑' p, Fgt p :=
      (hasSum_S2 (K := K)).mul_left (-2) |>.unique h'
    rw [v]
    exact hpair
  have hT : ∑' p, Fd p + ∑' p, Flt p + ∑' p, Fgt p = (Lam : K⟦X⟧) := hsplit.unique hasSum_Fde
  have hv : (-2 * S2 : K⟦X⟧) = ∑' p, Flt p + ∑' p, Fgt p := hS.unique hpair
  rw [show (Lam : K⟦X⟧) + 2 * S2 = ∑' p, Fd p by linear_combination -hT - hv]
  exact hd

/-! ## Lemma P233 (iii): Bailey's lemma at `ρ₁ = Q`, `ρ₂ → 1`, in base `p = Q²` -/

lemma isUnit_pp (k : ℕ) : IsUnit ((X : K⟦X⟧) ^ 2; X ^ 2)_k :=
  isUnit_qPochhammer (tn_X_pow (K := K) (by norm_num)) (tn_X_pow (K := K) (by norm_num)) k

/-- The double family `(Q; p)_n(p; p)_{n−1}Qⁿ·α_r/((p; p)_{n−r}(p; p)_{n+r})`, `n = m + 1`. -/
noncomputable def Gmr (α : ℕ → K⟦X⟧) (q : ℕ × ℕ) : K⟦X⟧ :=
  if q.2 ≤ q.1 + 1 then ((X : K⟦X⟧); X ^ 2)_(q.1 + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_q.1 *
    X ^ (q.1 + 1) * (α q.2 * bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(q.1 + 1 - q.2) *
      bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(q.1 + 1 + q.2)) else 0

lemma summable_Gmr (α : ℕ → K⟦X⟧) : Summable (Gmr α) := by
  refine summable_of_dvd' (n := fun q ↦ (q.1 + q.2) / 2) ?_ fun q ↦ ?_
  · refine tendsto_atTop.2 fun b ↦ ?_
    exact ((tendsto_atTop.1 tendsto_add_cofinite) (2 * b)).mono fun q hq ↦ by omega
  · rw [Gmr]
    split_ifs with h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
    · exact dvd_zero _

/-- The `r`-th inner sum, `r = s + 1`: `Σ_n (Q; p)_n(p; p)_{n−1}Qⁿ/((p; p)_{n−r}(p; p)_{n+r}) =
Q^r/(1 − p^r)`, by the q-Gauss sum. -/
lemma hasSum_Gmr_succ (α : ℕ → K⟦X⟧) (s : ℕ) :
    HasSum (fun m ↦ Gmr α (m, s + 1))
      (X ^ (s + 1) * α (s + 1) * bInv (1 - X ^ (2 * (s + 1)))) := by
  set r := s + 1 with hr
  have hp : IsTopologicallyNilpotent ((X : K⟦X⟧) ^ 2) := tn_X_pow (by norm_num)
  have tnr : ∀ {k : ℕ}, 0 < k → ∀ c : K⟦X⟧, IsTopologicallyNilpotent (c * ((X : K⟦X⟧) ^ 2) ^ k) :=
    fun hk c ↦ by rw [← pow_mul]; exact tn_mul_X_pow c (by omega)
  have hy : IsTopologicallyNilpotent (((X : K⟦X⟧) ^ 2) ^ r) := by simp
  set x : K⟦X⟧ := X * (X ^ 2) ^ r
  set y : K⟦X⟧ := (X ^ 2) ^ r
  have ex : x * X = X ^ 2 * (X ^ 2) ^ r := by simp only [x]; ring
  have ez : x * y * X = X ^ 2 * (X ^ 2) ^ (2 * r) := by simp only [x, y]; ring
  have hxt : IsUnit (x * X; X ^ 2)_∞ :=
    isUnit_qPochhammerInf (by rw [ex]; exact tnr (by omega) _) hp
  have hxyt : IsUnit (x * y * X; X ^ 2)_∞ :=
    isUnit_qPochhammerInf (by rw [ez]; exact tnr (by omega) _) hp
  have G := qHypergeometric_Gauss' hp tn_X hy hxt hxyt
  set gT : ℕ → K⟦X⟧ := fun i ↦ qHypergeometricInner (X ^ 2) ![x, y] ![x * y * X] X 0 i
  have hgT : HasSum gT ((x * X; X ^ 2)_∞ * (y * X; X ^ 2)_∞ * bInv (x * y * X; X ^ 2)_∞ *
      bInv ((X : K⟦X⟧); X ^ 2)_∞) := by
    rw [← G]
    refine (summable_of_dvd fun i ↦ ?_).hasSum
    simp only [gT, qHypergeometricInner]
    exact dvd_mul_left _ _
  set C : K⟦X⟧ := ((X : K⟦X⟧); X ^ 2)_r * ((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r *
    bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(2 * r)
  have hz : ∀ i, IsUnit (x * y * X; X ^ 2)_i := fun i ↦
    isUnit_qPochhammer (by rw [ez]; exact tnr (by omega) _) hp i
  have term : ∀ i, Gmr α (i + s, r) = C * gT i := by
    intro i
    have a1 := qPochhammer_add' (a := (X : K⟦X⟧)) (q := X ^ 2) r i
    have a2 := qPochhammer_add' (a := (X : K⟦X⟧) ^ 2) (q := X ^ 2) s i
    have a3 := qPochhammer_add' (a := (X : K⟦X⟧) ^ 2) (q := X ^ 2) (2 * r) i
    rw [show X ^ 2 * (X ^ 2) ^ (2 * r) = x * y * X by rw [ez]] at a3
    rw [show (X : K⟦X⟧) * (X ^ 2) ^ r = x from rfl] at a1
    rw [show (X : K⟦X⟧) ^ 2 * (X ^ 2) ^ s = y by simp only [y, hr]; ring] at a2
    simp only [Gmr, gT, qHypergeometricInner, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one]
    rw [ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h), show i + s + 1 = r + i by omega,
      show r + i - r = i by omega,
      show r + i + r = 2 * r + i by omega, show i + s = s + i by omega, a1, a2, a3,
      (isUnit_pp (2 * r)).bInv_mul (hz i), pow_add]
    simp only [C]
    ring
  have h1 : HasSum (fun i ↦ Gmr α (i + s, r)) (C * ((x * X; X ^ 2)_∞ * (y * X; X ^ 2)_∞ *
      bInv (x * y * X; X ^ 2)_∞ * bInv ((X : K⟦X⟧); X ^ 2)_∞)) := by
    simp_rw [term]; exact hgT.mul_left C
  rw [← hasSum_nat_add_iff' s]
  rw [Finset.sum_eq_zero (fun i hi ↦ by
    rw [Gmr, ite_eq_right_iff.2 (fun h ↦ absurd h (by have := Finset.mem_range.1 hi; omega))]),
    sub_zero]
  convert h1 using 1
  -- the value
  set A := (x; X ^ 2)_∞
  set B := (X ^ 2 * (X ^ 2) ^ r; (X : K⟦X⟧) ^ 2)_∞
  set Z := (X ^ 2 * (X ^ 2) ^ (2 * r); (X : K⟦X⟧) ^ 2)_∞
  have uA : IsUnit A := isUnit_qPochhammerInf (tnr (by omega) _) hp
  have uB : IsUnit B := isUnit_qPochhammerInf (tnr (by omega) _) hp
  have uZ : IsUnit Z := isUnit_qPochhammerInf (tnr (by omega) _) hp
  have uP := isUnit_qPochhammer (a := (X : K⟦X⟧)) tn_X hp r
  have F1 : ((X : K⟦X⟧); X ^ 2)_∞ = ((X : K⟦X⟧); X ^ 2)_r * A :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf r hp
  have F2 : ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ = ((X : K⟦X⟧) ^ 2; X ^ 2)_r * B :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf r hp
  have F3 : ((X : K⟦X⟧) ^ 2; X ^ 2)_∞ = ((X : K⟦X⟧) ^ 2; X ^ 2)_(2 * r) * Z :=
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (2 * r) hp
  have F4 : ((X : K⟦X⟧) ^ 2; X ^ 2)_r = ((X : K⟦X⟧) ^ 2; X ^ 2)_s * (1 - X ^ (2 * r)) := by
    rw [hr, qPochhammer_succ', ← pow_succ', ← pow_mul]
  have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (2 * r)) := isUnit_one_sub_X_pow (by omega)
  have eZ : bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(2 * r) * bInv Z =
      bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_r * bInv B := by
    rw [← (isUnit_pp (2 * r)).bInv_mul uZ, ← (isUnit_pp r).bInv_mul uB, ← F2, ← F3]
  have eX : bInv ((X : K⟦X⟧); X ^ 2)_∞ = bInv ((X : K⟦X⟧); X ^ 2)_r * bInv A := by
    rw [F1, uP.bInv_mul uA]
  have ep : bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_r =
      bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_s * bInv (1 - X ^ (2 * r)) := by
    rw [F4, (isUnit_pp s).bInv_mul u1]
  rw [ex, ez, show y * X = x by simp only [x, y]; ring, eX]
  simp only [C]
  linear_combination -(
    (((X : K⟦X⟧); X ^ 2)_r * ((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r * B * A *
      bInv ((X : K⟦X⟧); X ^ 2)_r * bInv A) * eZ +
    (((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r * B * A * bInv A *
      bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_r * bInv B) * uP.mul_bInv_cancel +
    (((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r * B * bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_r * bInv B) *
      uA.mul_bInv_cancel +
    (((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r * bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_r) *
      uB.mul_bInv_cancel +
    (((X : K⟦X⟧) ^ 2; X ^ 2)_s * X ^ r * α r) * ep +
    (X ^ r * α r * bInv (1 - (X : K⟦X⟧) ^ (2 * r))) * (isUnit_pp (K := K) s).mul_bInv_cancel)

lemma hasSum_Gmr_zero (α : ℕ → K⟦X⟧) (h0 : α 0 = 1) :
    HasSum (fun m ↦ Gmr α (m, 0)) (Lam (K := K)) := by
  convert lemmaP233_i (K := K) using 1
  funext m
  have e : ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) =
      ((X : K⟦X⟧) ^ 2; X ^ 2)_m * (1 - X ^ (2 * (m + 1))) := by
    rw [qPochhammer_succ', ← pow_succ', ← pow_mul]
  have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (2 * (m + 1))) := isUnit_one_sub_X_pow (by omega)
  have eb : bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) =
      bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_m * bInv (1 - X ^ (2 * (m + 1))) := by
    rw [e, (isUnit_pp m).bInv_mul u1]
  simp only [Gmr, f1, h0, Nat.sub_zero, add_zero, one_mul]
  rw [ite_eq_left_iff.2 (fun h ↦ absurd (by omega) h)]
  nth_rw 2 [eb]
  linear_combination (((X : K⟦X⟧); X ^ 2)_(m + 1) * X ^ (m + 1) *
    bInv ((X : K⟦X⟧) ^ 2; X ^ 2)_(m + 1) * bInv (1 - X ^ (2 * (m + 1)))) *
    (isUnit_pp (K := K) m).mul_bInv_cancel

/-- **Lemma P233 (iii)**: for a Bailey pair `(α, β)` relative to `1` in base `p = Q²` with `α₀ = 1`,
`Σ_{n≥1} (Q; p)_n(p; p)_{n−1}Qⁿβ_n = Λ + Σ_{n≥1} Qⁿα_n/(1 − Q^{2n})`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field, for any Bailey pair relative to `1` in base
`Q²` with members in `K[[Q]]` and `α₀ = 1` (`β₀ = α₀` follows); the hypothesis `ord α_n → ∞` of
the statement is not needed, since the factor `Qⁿ` alone makes both sides converge.

[formalises: v207 Lemma P233 (iii)] -/
theorem lemmaP233_iii (α β : ℕ → K⟦X⟧) (h : Bailey.IsBaileyPair 1 ((X : K⟦X⟧) ^ 2) α β)
    (h0 : α 0 = 1) :
    HasSum (fun m ↦ ((X : K⟦X⟧); X ^ 2)_(m + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m * X ^ (m + 1) *
      β (m + 1)) (Lam + ∑' s, X ^ (s + 1) * α (s + 1) * bInv (1 - X ^ (2 * (s + 1)))) := by
  have hs := summable_Gmr α
  have hA : ∀ m, HasSum (fun r ↦ Gmr α (m, r)) (((X : K⟦X⟧); X ^ 2)_(m + 1) *
      ((X : K⟦X⟧) ^ 2; X ^ 2)_m * X ^ (m + 1) * β (m + 1)) := fun m ↦ by
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (m + 2))
      (f := fun r ↦ Gmr α (m, r)) (fun r hr ↦ by
        rw [Gmr, ite_eq_right_iff.2 (fun h ↦ absurd h (by
          have := Finset.mem_range.not.1 hr; omega))])
    convert this using 1
    rw [h (m + 1), one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Gmr, ite_eq_left_iff.2 (fun h ↦ absurd (by have := Finset.mem_range.1 hr; omega) h)]
  have h1 := hs.hasSum.prod_fiberwise hA
  have hB : ∀ r, HasSum (fun m ↦ Gmr α (m, r)) (∑' m, Gmr α (m, r)) := fun r ↦ by
    rcases r with _ | s
    · exact (hasSum_Gmr_zero α h0).summable.hasSum
    · exact (hasSum_Gmr_succ α s).summable.hasSum
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hs.hasSum).prod_fiberwise hB
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, (hasSum_Gmr_zero α h0).tsum_eq] at h2
  simp_rw [(hasSum_Gmr_succ α _).tsum_eq] at h2
  rw [show (Lam : K⟦X⟧) + ∑' s, X ^ (s + 1) * α (s + 1) * bInv (1 - X ^ (2 * (s + 1))) =
    ∑' q, Gmr α q by rw [h2.tsum_eq]; ring]
  exact h1

/-- **Lemma P233**, all three parts: (i) `Σ_{n≥1} (Q; p)_nQⁿ/((p; p)_n(1 − pⁿ)) = Λ`, (ii)
`Λ + 2Σ_{n≥1} (−1)ⁿQ^{n²+2n}/(1 − Q^{2n}) = Σ_{m≥1} (−1)^{m+1}Q^{m²}` and (iii) the Bailey sum
`Σ_{n≥1} (Q; p)_n(p; p)_{n−1}Qⁿβ_n = Λ + Σ_{n≥1} Qⁿα_n/(1 − Q^{2n})`, `p = Q²`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; in (iii) every Bailey pair relative to `1` in base
`Q²` with members in `K[[Q]]` and `α₀ = 1`, without the hypothesis `ord α_n → ∞` (not needed).

[formalises: v207 Lemma P233] -/
theorem lemmaP233 :
    HasSum f1 (Lam (K := K)) ∧
    HasSum (fun m : ℕ ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (Lam + 2 * S2) ∧
    ∀ (α β : ℕ → K⟦X⟧), Bailey.IsBaileyPair 1 ((X : K⟦X⟧) ^ 2) α β → α 0 = 1 →
      HasSum (fun m ↦ ((X : K⟦X⟧); X ^ 2)_(m + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m * X ^ (m + 1) *
        β (m + 1)) (Lam + ∑' s, X ^ (s + 1) * α (s + 1) * bInv (1 - X ^ (2 * (s + 1)))) :=
  ⟨lemmaP233_i, lemmaP233_ii, fun α β h h0 ↦ lemmaP233_iii α β h h0⟩

end Dual

/-! ## Theorem 217: `N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} − Σ_{n≥1} Q^{5n−4}U_{n−1}(Q²)` -/

section T217

open PowerSeries Filter Topology MockTheta.ZS MockTheta.V206
open scoped PowerSeries.DiscreteTopology

variable {K : Type*} [Field K]

/-- The terms `Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}` of `N₃`, `n = m + 1`. -/
noncomputable def N3T (m : ℕ) : K⟦X⟧ :=
  X ^ (m + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m * bInv (-(X : K⟦X⟧); X)_(2 * (m + 1))

/-- `N₃(Q) = Σ_{n≥1} Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}` (v206). -/
noncomputable def N3 : K⟦X⟧ := ∑' m, N3T m

/-- `Σ_{n≥1} Q^{5n−4}U_{n−1}(Q²)`. -/
noncomputable def DU : K⟦X⟧ := ∑' s, X ^ (5 * s + 1) * U ((X : K⟦X⟧) ^ 2) s

lemma hasSum_DU : HasSum (fun s ↦ X ^ (5 * s + 1) * U ((X : K⟦X⟧) ^ 2) s) (DU (K := K)) :=
  (summable_of_dvd fun s ↦ dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).hasSum

lemma poch_odd_even (n : ℕ) : ((X : K⟦X⟧); X ^ 2)_n * ((X : K⟦X⟧) ^ 2; X ^ 2)_n =
    ((X : K⟦X⟧); X)_(2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      qPochhammer_succ', qPochhammer_succ', ← ih]
    ring

lemma poch_sq (k : ℕ) : ((X : K⟦X⟧) ^ 2; X ^ 2)_k = ((X : K⟦X⟧); X)_k * (-(X : K⟦X⟧); X)_k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih]
    ring

lemma N3T_eq (m : ℕ) : ((X : K⟦X⟧); X ^ 2)_(m + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m * X ^ (m + 1) *
    βP ((X : K⟦X⟧) ^ 2) (m + 1) = N3T m := by
  have u1 : IsUnit ((X : K⟦X⟧); X)_(2 * (m + 1)) := isUnit_PX (K := K) _
  have u2 : IsUnit (-(X : K⟦X⟧); X)_(2 * (m + 1)) :=
    isUnit_qPochhammer (tn_of_cc (K := K) (by simp)) (tn_X (K := K)) _
  rw [βP, poch_sq (K := K) (2 * (m + 1)), u1.bInv_mul u2, N3T]
  have e := poch_odd_even (K := K) (m + 1)
  linear_combination (X ^ (m + 1) * ((X : K⟦X⟧) ^ 2; X ^ 2)_m *
    bInv (-(X : K⟦X⟧); X)_(2 * (m + 1))) * (bInv ((X : K⟦X⟧); X)_(2 * (m + 1)) * e +
      u1.mul_bInv_cancel)

lemma two_mul_choose (s : ℕ) : 2 * (s + 2).choose 2 = (s + 2) * (s + 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  rfl

lemma rhs_term (s : ℕ) : X ^ (s + 1) * αP ((X : K⟦X⟧) ^ 2) (s + 1) * bInv (1 - X ^ (2 * (s + 1))) =
    2 * S2T s - X ^ (5 * s + 1) * U ((X : K⟦X⟧) ^ 2) s := by
  have u1 : IsUnit (1 - (X : K⟦X⟧) ^ (2 * (s + 1))) := isUnit_one_sub_X_pow (by omega)
  have e2 : (X : K⟦X⟧) ^ (s + 1) * (X ^ 2) ^ (s + 1 + 1).choose 2 =
      X ^ ((s + 1) ^ 2 + 2 * (s + 1)) := by
    rw [← pow_mul, ← pow_add, two_mul_choose]; congr 1; ring
  rw [αP, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), S2T, show s + 1 - 1 = s by omega,
    show 2 * (s + 1) - 2 = 2 * s by omega]
  linear_combination (2 * (-1) ^ (s + 1) * bInv (1 - (X : K⟦X⟧) ^ (2 * (s + 1)))) * e2 -
    ((X : K⟦X⟧) ^ (s + 1) * (X ^ 2) ^ (2 * s) * U ((X : K⟦X⟧) ^ 2) s) * u1.mul_bInv_cancel

/-- **Theorem 217**, the step from Bailey's lemma: `N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} −
Σ_{n≥1} Q^{5n−4}U_{n−1}(Q²)`; the theta series is `Λ + 2S₂` by Lemma P233 (ii). -/
theorem N3_eq : HasSum N3T ((Lam : K⟦X⟧) + 2 * S2 - DU) := by
  have pair := lemmaP232 (x := (X : K⟦X⟧) ^ 2) (isUnit_pp (K := K))
  have h3 := lemmaP233_iii (K := K) (αP ((X : K⟦X⟧) ^ 2)) (βP ((X : K⟦X⟧) ^ 2)) pair
    (by simp [αP])
  simp only [N3T_eq, rhs_term] at h3
  rwa [(((hasSum_S2 (K := K)).mul_left 2).sub hasSum_DU).tsum_eq, ← add_sub_assoc] at h3

/-! ## The canonical form `Σ_{n≥1} [Q^{6n²} + 2Σ_{c>3n} (−1)^{c+n}Q^{c²−3n²}]` -/

/-- The term at `n = p.1 + 1`, `c = 3n + p.2`: `Q^{6n²}` for `c = 3n`, and
`2(−1)^{c+n}Q^{c²−3n²} = 2(−1)^{p.2}Q^{6n²+6n·p.2+p.2²}` for `c > 3n`. -/
noncomputable def Hc (p : ℕ × ℕ) : K⟦X⟧ :=
  if p.2 = 0 then X ^ (6 * (p.1 + 1) ^ 2) else
    2 * (-1) ^ p.2 * X ^ (6 * (p.1 + 1) ^ 2 + 6 * (p.1 + 1) * p.2 + p.2 ^ 2)

/-- `Hc` grouped by `s = 2n − 1 + (c − 3n)`, `j = ⌊(c − 3n)/2⌋`. -/
noncomputable def Wc (q : ℕ × ℕ) : K⟦X⟧ :=
  if q.1 % 2 = 0 then (if q.2 < q.1 / 2 then Hc (q.1 / 2 - q.2 - 1, 2 * q.2 + 1) else 0)
  else (if q.2 ≤ q.1 / 2 then Hc (q.1 / 2 - q.2, 2 * q.2) else 0)

lemma pow_sub_helper (k A B C : ℕ) (hB : B ≤ A) (h : k + 2 * A = C + 2 * B) :
    (X : K⟦X⟧) ^ k * ((X : K⟦X⟧) ^ 2) ^ (A - B) = X ^ C := by
  rw [← pow_mul, ← pow_add]; congr 1; omega

lemma hasSum_Wc_even (k : ℕ) : HasSum (fun j ↦ Wc (2 * k, j))
    (X ^ (5 * (2 * k) + 1) * U ((X : K⟦X⟧) ^ 2) (2 * k)) := by
  have h2 : 2 * k / 2 = k := by omega
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range k)
    (f := fun j ↦ (Wc (2 * k, j) : K⟦X⟧)) (fun j hj ↦ by
      simp only [Wc, Nat.mul_mod_right, ↓reduceIte, h2]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by simpa using hj))])
  convert this using 1
  rw [(lemmaP231_D _ k).1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨n, rfl⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
  simp only [Wc, Nat.mul_mod_right, ↓reduceIte, h2, Hc, show 2 * j + 1 ≠ 0 by omega, hj',
    show n + j + 1 - j - 1 = n by omega]
  rw [show (-1 : K⟦X⟧) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; simp, mul_left_comm,
    pow_sub_helper _ _ _ (6 * (n + 1) ^ 2 + 6 * (n + 1) * (2 * j + 1) + (2 * j + 1) ^ 2)
      (by nlinarith) (by ring)]
  ring

lemma hasSum_Wc_odd (k : ℕ) : HasSum (fun j ↦ Wc (2 * k + 1, j))
    (X ^ (5 * (2 * k + 1) + 1) * U ((X : K⟦X⟧) ^ 2) (2 * k + 1)) := by
  have h2 : (2 * k + 1) / 2 = k := by omega
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := Finset.range (k + 1))
    (f := fun j ↦ (Wc (2 * k + 1, j) : K⟦X⟧)) (fun j hj ↦ by
      simp only [Wc, h1, h2, one_ne_zero, ↓reduceIte]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h (by simp at hj; omega))])
  convert this using 1
  rw [(lemmaP231_D _ k).2, Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum,
    add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    obtain ⟨n, rfl⟩ : ∃ n, k = n + j + 1 := ⟨k - j - 1, by omega⟩
    simp only [Wc, h1, h2, one_ne_zero, ↓reduceIte, Hc, show 2 * (j + 1) ≠ 0 by omega,
      show j + 1 ≤ n + j + 1 by omega, show n + j + 1 - (j + 1) = n by omega]
    rw [show (-1 : K⟦X⟧) ^ (2 * (j + 1)) = 1 by rw [pow_mul]; simp, mul_left_comm,
      pow_sub_helper _ _ _ (6 * (n + 1) ^ 2 + 6 * (n + 1) * (2 * (j + 1)) + (2 * (j + 1)) ^ 2)
        (by nlinarith) (by ring)]
    ring
  · simp only [Wc, h1, h2, one_ne_zero, ↓reduceIte, zero_le, Hc, mul_zero, Nat.sub_zero]
    rw [← pow_mul, ← pow_add]; congr 1; ring

lemma hasSum_Wc_fiber (s : ℕ) :
    HasSum (fun j ↦ Wc (s, j)) (X ^ (5 * s + 1) * U ((X : K⟦X⟧) ^ 2) s) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' s
  · exact hasSum_Wc_even k
  · exact hasSum_Wc_odd k

lemma X_pow_dvd_Hc (p : ℕ × ℕ) : (X : K⟦X⟧) ^ (2 * p.1 + 1 + p.2) ∣ Hc p := by
  rw [Hc]
  split_ifs with h
  · exact pow_dvd_pow _ (by rw [h]; nlinarith)
  · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _

lemma summable_Wc : Summable (Wc (K := K)) := by
  refine summable_of_dvd' (n := fun q ↦ (q.1 + q.2) / 2) ?_ fun q ↦ ?_
  · exact tendsto_atTop.2 fun b ↦
      ((tendsto_atTop.1 tendsto_add_cofinite) (2 * b)).mono fun q hq ↦ by omega
  · rw [Wc]
    split_ifs with h1 h2 h3
    · exact (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_Hc (K := K) _)
    · exact dvd_zero _
    · exact (pow_dvd_pow _ (by omega)).trans (X_pow_dvd_Hc (K := K) _)
    · exact dvd_zero _

/-- `Σ_{n≥1} Q^{5n−4}U_{n−1}(Q²) = Σ_{n≥1} [Q^{6n²} + 2Σ_{c>3n} (−1)^{c+n}Q^{c²−3n²}]`. -/
theorem hasSum_Hc : HasSum Hc (DU (K := K)) := by
  have hW : HasSum (Wc (K := K)) DU := by
    have h := (summable_Wc (K := K)).hasSum.prod_fiberwise fun s ↦ hasSum_Wc_fiber s
    rw [(hasSum_DU (K := K)).unique h]
    exact (summable_Wc (K := K)).hasSum
  have inj : Function.Injective fun p : ℕ × ℕ ↦ (2 * p.1 + 1 + p.2, p.2 / 2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hf : ∀ q ∉ Set.range (fun p : ℕ × ℕ ↦ (2 * p.1 + 1 + p.2, p.2 / 2)), Wc (K := K) q = 0 := by
    intro q hq
    rw [Wc]
    split_ifs with h1 h2 h3
    · exact absurd ⟨(q.1 / 2 - q.2 - 1, 2 * q.2 + 1), by ext <;> simp <;> omega⟩ hq
    · rfl
    · exact absurd ⟨(q.1 / 2 - q.2, 2 * q.2), by ext <;> simp; omega⟩ hq
    · rfl
  convert (inj.hasSum_iff hf).2 hW using 1
  funext p
  obtain ⟨a, t⟩ := p
  simp only [Function.comp, Wc]
  rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩ <;> split_ifs with h1 h2 h3 <;>
    first | omega | (congr 2 <;> omega)

/-! ## Theorem 217, first form: the sum over `(a, b)`, `|b| ≤ a − 2`, `b ≡ a (2)` -/

/-- `(−1)^a Q^{(3a²−b²)/2}` for `|b| ≤ a − 2`, `b ≡ a (2)`, and `0` otherwise. -/
noncomputable def Eab (q : ℕ × ℤ) : K⟦X⟧ :=
  if q.2.natAbs + 2 ≤ q.1 ∧ Even ((q.1 : ℤ) - q.2) then
    (-1) ^ q.1 * X ^ ((3 * q.1 ^ 2 - q.2.natAbs ^ 2) / 2) else 0

/-- `(−1)^{t+1}Q^{6n²+6n(t+1)+(t+1)²}`, half of `Hc (n − 1, t + 1)`. -/
noncomputable def H1 (p : ℕ × ℕ) : K⟦X⟧ :=
  (-1) ^ (p.2 + 1) * X ^ (6 * (p.1 + 1) ^ 2 + 6 * (p.1 + 1) * (p.2 + 1) + (p.2 + 1) ^ 2)

lemma summable_H1 : Summable (H1 (K := K)) :=
  summable_of_dvd' tendsto_add_cofinite fun p ↦ dvd_mul_of_dvd_right (pow_dvd_pow _
    (by nlinarith)) _

lemma summable_H0 : Summable fun n : ℕ ↦ (X : K⟦X⟧) ^ (6 * (n + 1) ^ 2) :=
  summable_of_dvd fun n ↦ pow_dvd_pow _ (by nlinarith)

/-- `Σ Hc = S₀ + 2S₁`, split at `c = 3n`. -/
lemma hasSum_Hc_split : HasSum (Hc (K := K))
    (∑' n : ℕ, (X : K⟦X⟧) ^ (6 * (n + 1) ^ 2) + 2 * ∑' p, H1 p) := by
  have i0 : Function.Injective fun n : ℕ ↦ (n, 0) := fun a b h ↦ by simpa using h
  have i1 : Function.Injective fun p : ℕ × ℕ ↦ (p.1, p.2 + 1) := fun a b h ↦ by
    simp only [Prod.mk.injEq] at h; ext <;> omega
  set H0 : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.2 = 0 then Hc p else 0
  set H1' : ℕ × ℕ → K⟦X⟧ := fun p ↦ if p.2 = 0 then 0 else Hc p
  have h0 : HasSum H0 (∑' n : ℕ, (X : K⟦X⟧) ^ (6 * (n + 1) ^ 2)) := by
    refine (i0.hasSum_iff fun p hp ↦ ?_).1 ?_
    · simp only [H0]
      rw [ite_eq_right_iff]
      intro h
      exact absurd ⟨p.1, by ext <;> simp [h]⟩ hp
    · convert summable_H0.hasSum using 1
      funext n
      simp [H0, Hc]
  have h1 : HasSum H1' (2 * ∑' p, H1 p) := by
    refine (i1.hasSum_iff fun p hp ↦ ?_).1 ?_
    · simp only [H1']
      rw [ite_eq_left_iff]
      intro h
      exact absurd ⟨(p.1, p.2 - 1), by ext <;> simp; omega⟩ hp
    · convert (summable_H1 (K := K)).hasSum.mul_left 2 using 1
      funext p
      simp [H1', Hc, H1, mul_assoc]
  convert h0.add h1 using 1
  funext p
  simp only [H0, H1']
  split_ifs <;> simp


/-- `Σ_{a,b} (−1)^a Q^{(3a²−b²)/2} = S₀ + 2S₁`: `b = 0`, `b < 0` and `b > 0`. -/
lemma hasSum_Eab_split : HasSum (Eab (K := K))
    (∑' n : ℕ, (X : K⟦X⟧) ^ (6 * (n + 1) ^ 2) + 2 * ∑' p, H1 p) := by
  have i0 : Function.Injective fun n : ℕ ↦ (2 * n + 2, (0 : ℤ)) := fun a b h ↦ by
    simp only [Prod.mk.injEq] at h; omega
  have im : Function.Injective fun p : ℕ × ℕ ↦ (2 * p.1 + 3 + p.2, -((p.2 : ℤ) + 1)) :=
    fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega
  have ip : Function.Injective fun p : ℕ × ℕ ↦ (2 * p.1 + 3 + p.2, ((p.2 : ℤ) + 1)) :=
    fun a b h ↦ by simp only [Prod.mk.injEq] at h; ext <;> omega
  set E0 : ℕ × ℤ → K⟦X⟧ := fun q ↦ if q.2 = 0 then Eab q else 0
  set Em : ℕ × ℤ → K⟦X⟧ := fun q ↦ if q.2 < 0 then Eab q else 0
  set Ep : ℕ × ℤ → K⟦X⟧ := fun q ↦ if 0 < q.2 then Eab q else 0
  -- the value on the image of `(n − 1, t) ↦ (2n + 1 + t, ∓(t + 1))`
  have val : ∀ p : ℕ × ℕ, ∀ b : ℤ, b.natAbs = p.2 + 1 →
      Eab (2 * p.1 + 3 + p.2, b) = (H1 p : K⟦X⟧) := by
    intro p b hb
    obtain ⟨n, t⟩ := p
    have hev : Even (((2 * n + 3 + t : ℕ) : ℤ) - b) := by
      rcases Int.natAbs_eq b with h | h <;> rw [h, hb]
      · exact ⟨n + 1, by push_cast; ring⟩
      · exact ⟨n + t + 2, by push_cast; ring⟩
    simp only [Eab, hb, show t + 1 + 2 ≤ 2 * n + 3 + t by omega, hev, and_self, ↓reduceIte, H1]
    congr 1
    · rw [show 2 * n + 3 + t = (t + 1) + 2 * (n + 1) by ring, pow_add, pow_mul]; simp
    · congr 1
      refine Nat.div_eq_of_eq_mul_left (by norm_num) ?_
      refine Nat.sub_eq_of_eq_add ?_
      ring
  have h0 : HasSum E0 (∑' n : ℕ, (X : K⟦X⟧) ^ (6 * (n + 1) ^ 2)) := by
    refine (i0.hasSum_iff fun q hq ↦ ?_).1 ?_
    · simp only [E0, Eab]
      split_ifs with h1 h2 <;> try rfl
      obtain ⟨k, hk⟩ := h2.2
      exact absurd ⟨q.1 / 2 - 1, by ext <;> simp [h1] at hk ⊢; omega⟩ hq
    · convert summable_H0.hasSum using 1
      funext n
      have hev : Even (((2 * n + 2 : ℕ) : ℤ) - 0) := ⟨n + 1, by push_cast; ring⟩
      simp only [Function.comp, E0, ↓reduceIte, Eab, Int.natAbs_zero, zero_add,
        show 2 ≤ 2 * n + 2 by omega, hev, and_self]
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, pow_mul]
      simp only [neg_one_sq, one_pow, one_mul]
      congr 1
      refine Nat.div_eq_of_eq_mul_left (by norm_num) ?_
      rw [zero_pow two_ne_zero, Nat.sub_zero]
      ring
  have hm : HasSum Em (∑' p, H1 p) := by
    refine (im.hasSum_iff fun q hq ↦ ?_).1 ?_
    · simp only [Em, Eab]
      split_ifs with h1 h2 <;> try rfl
      obtain ⟨k, hk⟩ := h2.2
      exact absurd ⟨((q.1 - q.2.natAbs - 2) / 2, q.2.natAbs - 1), by
        ext <;> simp <;> omega⟩ hq
    · convert (summable_H1 (K := K)).hasSum using 1
      funext p
      simp only [Function.comp, Em, show -((p.2 : ℤ) + 1) < 0 by omega, ↓reduceIte]
      exact val p _ (by omega)
  have hp : HasSum Ep (∑' p, H1 p) := by
    refine (ip.hasSum_iff fun q hq ↦ ?_).1 ?_
    · simp only [Ep, Eab]
      split_ifs with h1 h2 <;> try rfl
      obtain ⟨k, hk⟩ := h2.2
      exact absurd ⟨((q.1 - q.2.natAbs - 2) / 2, q.2.natAbs - 1), by
        ext <;> simp <;> omega⟩ hq
    · convert (summable_H1 (K := K)).hasSum using 1
      funext p
      simp only [Function.comp, Ep, show (0 : ℤ) < (p.2 : ℤ) + 1 by omega, ↓reduceIte]
      exact val p _ (by omega)
  convert (h0.add hm).add hp using 1
  · funext q
    simp only [E0, Em, Ep]
    rcases lt_trichotomy q.2 0 with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  · ring

/-- **Theorem 217 (first form)**: `N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} −
Σ_{a≥1} Σ_{|b|≤a−2, b≡a (2)} (−1)^a Q^{(3a²−b²)/2}`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; `N₃` is `N3`, the double sum is the sum over
`(a, b) ∈ ℕ × ℤ` of `Eab` (zero off `|b| ≤ a − 2`, `b ≡ a (2)`), stated as `θ = N₃ + Σ Eab`
together with `Σ Eab = Σ_{n≥1} Q^{5n−4}U_{n−1}(Q²)` (`DU`).

[formalises: v207 Theorem 217 (first form)] -/
theorem theorem217_first :
    HasSum (fun m : ℕ ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (N3 + ∑' q, Eab q) ∧
      HasSum (Eab (K := K)) DU := by
  have hE : HasSum (Eab (K := K)) DU := by
    rw [hasSum_Hc.unique hasSum_Hc_split]
    exact hasSum_Eab_split
  refine ⟨?_, hE⟩
  rw [hE.tsum_eq, N3, N3_eq.tsum_eq, sub_add_cancel]
  exact lemmaP233_ii

/-! ## Theorem 217, second form: the cone `|j| ≥ 3|n|` of the form `j² − 3n²` -/

/-- Twice the weight of the statement: `2` for `|j| > 3|n|`, `1` for `|j| = 3|n|, n ≠ 0`. -/
noncomputable def wCone (q : ℤ × ℤ) : K⟦X⟧ :=
  if 3 * q.1.natAbs < q.2.natAbs then 2 else
    if 3 * q.1.natAbs = q.2.natAbs ∧ q.1 ≠ 0 then 1 else 0

/-- `2w·(−1)^{n+j+1}Q^{j²−3n²}` at `(n, j)`. -/
noncomputable def coneN (q : ℤ × ℤ) : K⟦X⟧ :=
  wCone q * ((q.1 + q.2 + 1).negOnePow : K⟦X⟧) * X ^ (q.2.natAbs ^ 2 - 3 * q.1.natAbs ^ 2)

lemma ite_of_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by simp [h]

lemma ite_of_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b := by simp [h]

lemma negOnePow_cast_eq (z : ℤ) (k : ℕ) (h : Even (z - k)) :
    ((z.negOnePow : ℤ) : K⟦X⟧) = (-1) ^ k := by
  rw [(Int.negOnePow_eq_iff z k).2 h, Int.cast_negOnePow_natCast]

lemma hasSum_quad (σ τ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    HasSum (fun q : ℤ × ℤ ↦ if 0 < σ * q.1 ∧ 0 < τ * q.2 then coneN q else 0)
      (-DU : K⟦X⟧) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have inj : Function.Injective fun p : ℕ × ℕ ↦
      (σ * ((p.1 : ℤ) + 1), τ * (3 * ((p.1 : ℤ) + 1) + p.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    have h1 := mul_left_cancel₀ hσ0 h.1
    have h2 := mul_left_cancel₀ hτ0 h.2
    ext <;> omega
  have hf : ∀ q ∉ Set.range fun p : ℕ × ℕ ↦
      (σ * ((p.1 : ℤ) + 1), τ * (3 * ((p.1 : ℤ) + 1) + p.2)),
      (if 0 < σ * q.1 ∧ 0 < τ * q.2 then coneN q else (0 : K⟦X⟧)) = 0 := by
    intro q hq
    rw [ite_eq_right_iff]
    intro hc
    have pre : 3 * q.1.natAbs ≤ q.2.natAbs → False := fun hle ↦ hq ⟨(q.1.natAbs - 1,
      q.2.natAbs - 3 * q.1.natAbs), by
        rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> ext <;> simp <;> omega⟩
    rw [coneN, wCone]
    split_ifs with h1 h2
    · exact absurd (pre h1.le) id
    · exact absurd (pre h2.1.le) id
    · simp
  refine (inj.hasSum_iff hf).1 ?_
  convert (hasSum_Hc (K := K)).neg using 1
  funext p
  obtain ⟨n, t⟩ := p
  have a1 : (σ * ((n : ℤ) + 1)).natAbs = n + 1 := by
    rcases hσ with rfl | rfl <;> omega
  have a2 : (τ * (3 * ((n : ℤ) + 1) + t)).natAbs = 3 * (n + 1) + t := by
    rcases hτ with rfl | rfl <;> omega
  have c1 : 0 < σ * (σ * ((n : ℤ) + 1)) := by rcases hσ with rfl | rfl <;> omega
  have c2 : 0 < τ * (τ * (3 * ((n : ℤ) + 1) + t)) := by rcases hτ with rfl | rfl <;> omega
  have e : ((σ * ((n : ℤ) + 1) + τ * (3 * ((n : ℤ) + 1) + t) + 1).negOnePow : K⟦X⟧) =
      (-1) ^ (t + 1) := by
    refine negOnePow_cast_eq _ _ (even_iff_two_dvd.2 ?_)
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> push_cast <;> omega
  have ex : (3 * (n + 1) + t) ^ 2 - 3 * (n + 1) ^ 2 = 6 * (n + 1) ^ 2 + 6 * (n + 1) * t + t ^ 2 :=
    Nat.sub_eq_of_eq_add (by ring)
  simp only [Function.comp, c1, c2, and_self, ↓reduceIte, coneN, wCone, a1, a2, e, ex, Hc]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [add_zero, lt_self_iff_false, ↓reduceIte, true_and, mul_zero]
    rw [ite_of_pos (by rcases hσ with rfl | rfl <;> omega)]
    ring
  · rw [ite_of_pos (by omega), ite_of_neg (by omega)]
    ring

lemma hasSum_row (τ : ℤ) (hτ : τ = 1 ∨ τ = -1) :
    HasSum (fun q : ℤ × ℤ ↦ if q.1 = 0 ∧ 0 < τ * q.2 then coneN q else 0)
      (2 * (Lam + 2 * S2) : K⟦X⟧) := by
  have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
  have inj : Function.Injective fun k : ℕ ↦ ((0 : ℤ), τ * ((k : ℤ) + 1)) := by
    intro a b h
    simp only [Prod.mk.injEq, true_and] at h
    have := mul_left_cancel₀ hτ0 h
    omega
  have hf : ∀ q ∉ Set.range fun k : ℕ ↦ ((0 : ℤ), τ * ((k : ℤ) + 1)),
      (if q.1 = 0 ∧ 0 < τ * q.2 then coneN q else (0 : K⟦X⟧)) = 0 := by
    intro q hq
    rw [ite_eq_right_iff]
    intro hc
    exact absurd ⟨q.2.natAbs - 1, by
      rcases hτ with rfl | rfl <;> ext <;> simp [hc.1] <;> omega⟩ hq
  refine (inj.hasSum_iff hf).1 ?_
  convert (lemmaP233_ii (K := K)).mul_left 2 using 1
  funext k
  have a2 : (τ * ((k : ℤ) + 1)).natAbs = k + 1 := by rcases hτ with rfl | rfl <;> omega
  have c2 : 0 < τ * (τ * ((k : ℤ) + 1)) := by rcases hτ with rfl | rfl <;> omega
  have e : ((0 + τ * ((k : ℤ) + 1) + 1).negOnePow : K⟦X⟧) = (-1) ^ k := by
    refine negOnePow_cast_eq _ _ (even_iff_two_dvd.2 ?_)
    rcases hτ with rfl | rfl <;> omega
  simp only [Function.comp, c2, and_self, ↓reduceIte, coneN, wCone, a2, e, Int.natAbs_zero,
    mul_zero, show 0 < k + 1 by omega, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Nat.sub_zero]
  ring

/-- **Theorem 217 (second form)**:
`N₃(Q) = ½·[Σ_{|j|>3|n|} + ½·Σ_{|j|=3|n|, n≠0}] (−1)^{n+j+1}Q^{j²−3n²}`, stated with the weights
doubled and twice over: `Σ_{(n,j)∈ℤ²} 2w(n, j)(−1)^{n+j+1}Q^{j²−3n²} = 4N₃(Q)`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; the sum over `(n, j) ∈ ℤ²` with integer weights
`2`, `1`, `0` (`wCone`), so no `½` is needed; it equals `4N₃`.

[formalises: v207 Theorem 217 (second form)] -/
theorem theorem217_second : HasSum (coneN (K := K)) (4 * N3) := by
  have h := ((((hasSum_row (K := K) 1 (by norm_num)).add (hasSum_row (-1) (by norm_num))).add
    (hasSum_quad 1 1 (by norm_num) (by norm_num))).add
    (hasSum_quad 1 (-1) (by norm_num) (by norm_num))).add
    ((hasSum_quad (-1) 1 (by norm_num) (by norm_num)).add
      (hasSum_quad (-1) (-1) (by norm_num) (by norm_num)))
  rw [N3, (N3_eq (K := K)).tsum_eq]
  convert h using 1
  · funext q
    obtain ⟨n, j⟩ := q
    have z : ∀ n : ℤ, coneN (n, 0) = (0 : K⟦X⟧) := fun n ↦ by
      simp only [coneN, wCone]
      rw [ite_of_neg (by omega), ite_of_neg (by omega)]
      ring
    dsimp only
    split_ifs
    all_goals first
      | (exfalso; omega)
      | (simp; done)
      | (obtain rfl : j = 0 := by omega
         simp [z])
  · ring

/-! ## Corollary 70 -/

/-- The terms `(q²; q²)_{n−1}(−1)ⁿq^{n²+n}/(−q)_{2n}` of Lovejoy's series `M₃`, `n = m + 1`. -/
noncomputable def M3T (m : ℕ) : K⟦X⟧ :=
  ((X : K⟦X⟧) ^ 2; X ^ 2)_m * (-1) ^ (m + 1) * X ^ ((m + 1) ^ 2 + (m + 1)) *
    bInv (-(X : K⟦X⟧); X)_(2 * (m + 1))

/-- Lovejoy's series of `ℚ(√3)`, `M₃(q) = Σ_{n≥1} (q²; q²)_{n−1}(−1)ⁿq^{n²+n}/(−q)_{2n}` (v206). -/
noncomputable def M3 : K⟦X⟧ := ∑' m, M3T m

/-- The term `(−1)^{n+j+1}q^{3n²−j²}` at `(n, j)` (for `|j| ≤ |n|`). -/
noncomputable def tP (q : ℤ × ℤ) : K⟦X⟧ :=
  ((q.1 + q.2 + 1).negOnePow : K⟦X⟧) * X ^ (3 * q.1.natAbs ^ 2 - q.2.natAbs ^ 2)

/-- The terms of Lovejoy's (2.16): `n ≥ 1`, `−n < j ≤ n`. -/
noncomputable def L216 (q : ℤ × ℤ) : K⟦X⟧ :=
  if 1 ≤ q.1 ∧ -q.1 < q.2 ∧ q.2 ≤ q.1 then tP q else 0

/-- Twice the weight of `½𝒩⁺`: `2` for `|j| < |n|`, `1` for `|j| = |n|, n ≠ 0`. -/
noncomputable def conePlus (q : ℤ × ℤ) : K⟦X⟧ :=
  (if q.2.natAbs < q.1.natAbs then 2 else
    if q.2.natAbs = q.1.natAbs ∧ q.1 ≠ 0 then 1 else 0) * tP q

lemma tendsto_natAbs_add : Tendsto (fun q : ℤ × ℤ ↦ q.1.natAbs + q.2.natAbs) cofinite atTop :=
  tendsto_atTop.2 fun b ↦ eventually_cofinite.2
    (((Set.finite_Icc (-(b : ℤ)) b).prod (Set.finite_Icc (-(b : ℤ)) b)).subset fun q hq ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc] at hq ⊢; omega)

lemma tP_neg (q : ℤ × ℤ) : tP (-q) = (tP q : K⟦X⟧) := by
  unfold tP
  rw [Prod.fst_neg, Prod.snd_neg, Int.natAbs_neg, Int.natAbs_neg,
    (Int.negOnePow_eq_iff (-q.1 + -q.2 + 1) (q.1 + q.2 + 1)).2 ⟨-(q.1 + q.2), by ring⟩]

lemma tP_neg2 (n j : ℤ) : tP (n, -j) = (tP (n, j) : K⟦X⟧) := by
  unfold tP
  rw [Int.natAbs_neg, (Int.negOnePow_eq_iff (n + -j + 1) (n + j + 1)).2 ⟨-j, by ring⟩]

lemma tP_neg1 (n j : ℤ) : tP (-n, j) = (tP (n, j) : K⟦X⟧) := by
  unfold tP
  rw [Int.natAbs_neg, (Int.negOnePow_eq_iff (-n + j + 1) (n + j + 1)).2 ⟨-n, by ring⟩]

lemma summable_tP_ite (P : ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ q, P q → q.2.natAbs ≤ q.1.natAbs) :
    Summable fun q ↦ if P q then (tP q : K⟦X⟧) else 0 :=
  summable_of_dvd' tendsto_natAbs_add fun q ↦ by
    split_ifs with h
    · have h1 := hP q h
      have h2 : q.1.natAbs ≤ q.1.natAbs ^ 2 := Nat.le_self_pow two_ne_zero _
      have h3 : q.2.natAbs ^ 2 ≤ q.1.natAbs ^ 2 := Nat.pow_le_pow_left h1 2
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _

/-- **Corollary 70 (first statement)**, given Lovejoy's identity (2.16)
`M₃(q) = Σ_{n≥1} Σ_{−n<j≤n} (−1)^{n+j+1}q^{3n²−j²}`:
`M₃(q) = ½·[Σ_{|j|<|n|} + ½Σ_{|j|=|n|, n≠0}] (−1)^{n+j+1}q^{3n²−j²}`, stated with the weights
doubled and twice over.

Scope: in `K[[q]]` (`q = X`), `K` any field, with `M₃` the series of v206 (`M3`) and Lovejoy's
(2.16) as the hypothesis `h216` (literature, not proved here); the cone sum over `ℤ²` with integer
weights `2`, `1`, `0` equals `4M₃`.

[formalises: v207 Corollary 70 (M₃ = ½𝒩⁺, given Lovejoy 2.16)] -/
theorem corollary70_plus (h216 : HasSum L216 (M3 : K⟦X⟧)) : HasSum conePlus (4 * M3 : K⟦X⟧) := by
  set A : ℤ × ℤ → K⟦X⟧ := fun q ↦ if 1 ≤ q.1 ∧ q.2.natAbs < q.1 then tP q else 0
  set E : ℤ × ℤ → K⟦X⟧ := fun q ↦ if 1 ≤ q.1 ∧ q.2 = q.1 then tP q else 0
  have sA : Summable A := summable_tP_ite _ fun q h ↦ by omega
  have sE : Summable E := summable_tP_ite _ fun q h ↦ by omega
  have hM : (M3 : K⟦X⟧) = ∑' q, A q + ∑' q, E q := by
    refine h216.unique ((sA.hasSum.add sE.hasSum).congr_fun fun q ↦ ?_)
    simp only [A, E, L216]
    split_ifs <;> first | (exfalso; omega) | simp
  set e1 := Equiv.neg (ℤ × ℤ)
  set e2 := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  set e3 := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  have h := (((((sA.hasSum.mul_left 2).add ((e1.hasSum_iff.2 sA.hasSum).mul_left 2)).add
    sE.hasSum).add (e2.hasSum_iff.2 sE.hasSum)).add (e3.hasSum_iff.2 sE.hasSum)).add
    (e1.hasSum_iff.2 sE.hasSum)
  rw [hM]
  convert h using 1
  · funext q
    obtain ⟨n, j⟩ := q
    simp only [Function.comp, A, E, e1, e2, e3, Equiv.neg_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, Prod.map, id, Prod.neg_mk, tP_neg1, tP_neg2, conePlus]
    split_ifs <;> first | (exfalso; omega) | ring
  · ring

lemma poch_recip_sq {F : Type*} [Field F] {q Q : F} (hqQ : q * Q = 1) (m : ℕ) :
    (q ^ 2; q ^ 2)_m = (-1) ^ m * q ^ (m * (m + 1)) * (Q ^ 2; Q ^ 2)_m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : q ^ (2 * (m + 1)) * Q ^ (2 * (m + 1)) = 1 := by
      rw [← mul_pow, hqQ, one_pow]
    rw [qPochhammer_succ', qPochhammer_succ', ih,
      show (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) by ring, pow_add,
      show (q ^ 2) * (q ^ 2) ^ m = q ^ (2 * (m + 1)) by ring,
      show (Q ^ 2) * (Q ^ 2) ^ m = Q ^ (2 * (m + 1)) by ring]
    linear_combination -((-1) ^ m * q ^ (m * (m + 1)) * (Q ^ 2; Q ^ 2)_m) * e

lemma poch_recip_neg {F : Type*} [Field F] {q Q : F} (hqQ : q * Q = 1) (k : ℕ) :
    (-q; q)_k = q ^ ((k + 1).choose 2) * (-Q; Q)_k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : q ^ (k + 1) * Q ^ (k + 1) = 1 := by rw [← mul_pow, hqQ, one_pow]
    rw [qPochhammer_succ', qPochhammer_succ', ih, Nat.choose_succ_succ (k + 1),
      Nat.choose_one_right,
      pow_add, show -q * q ^ k = -q ^ (k + 1) by ring, show -Q * Q ^ k = -Q ^ (k + 1) by ring]
    linear_combination -(q ^ ((k + 1).choose 2) * (-Q; Q)_k) * e

/-- **Corollary 70 (second statement), term by term**: in any field, the summand of `M₃` read at
`q = 1/Q` is `−Qⁿ(Q²; Q²)_{n−1}/(−Q)_{2n}`, the summand of `−N₃(Q)` (`n = m + 1`, `q·Q = 1`).

Scope: in any field `F`, for `q`, `Q` with `qQ = 1` and `(−Q; Q)_{2n} ≠ 0`, one term at a
time; with `theorem217_second` this gives `−N₃ = −½𝒩⁻` for the series so obtained.

[formalises: v207 Corollary 70 (M₃ at q = 1/Q, term by term)] -/
theorem corollary70_term {F : Type*} [Field F] (q Q : F) (hqQ : q * Q = 1) (m : ℕ)
    (hN : (-Q; Q)_(2 * (m + 1)) ≠ 0) :
    (q ^ 2; q ^ 2)_m * (-1) ^ (m + 1) * q ^ ((m + 1) ^ 2 + (m + 1)) / (-q; q)_(2 * (m + 1)) =
      -(Q ^ (m + 1) * (Q ^ 2; Q ^ 2)_m / (-Q; Q)_(2 * (m + 1))) := by
  have hq : q ≠ 0 := left_ne_zero_of_mul_eq_one hqQ
  have e : q ^ (m + 1) * Q ^ (m + 1) = 1 := by rw [← mul_pow, hqQ, one_pow]
  have s : (-1 : F) ^ m * (-1) ^ (m + 1) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨m, by ring⟩
  have c : (2 * (m + 1) + 1).choose 2 = m * (m + 1) + ((m + 1) ^ 2 + (m + 1)) + (m + 1) := by
    rw [Nat.choose_two_right, show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega]
    refine Nat.div_eq_of_eq_mul_left (by norm_num) ?_
    ring
  rw [poch_recip_sq hqQ, poch_recip_neg hqQ, c, pow_add (a := q) (m * (m + 1) + _),
    pow_add (a := q) (m * (m + 1))]
  have hA : q ^ (m * (m + 1)) ≠ 0 := pow_ne_zero _ hq
  have hB : q ^ ((m + 1) ^ 2 + (m + 1)) ≠ 0 := pow_ne_zero _ hq
  have hC : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq
  field_simp
  linear_combination (Q ^ 2; Q ^ 2)_m * s + (Q ^ 2; Q ^ 2)_m * e

/-- **Theorem 217**, both forms: `N₃(Q) = Σ_{m≥1} (−1)^{m+1}Q^{m²} − Σ_{a,b} (−1)^aQ^{(3a²−b²)/2}
= ½·[Σ_{|j|>3|n|} + ½Σ_{|j|=3|n|, n≠0}] (−1)^{n+j+1}Q^{j²−3n²}`.

Scope: in `K[[Q]]` (`Q = X`), `K` any field; the first form as `θ = N₃ + Σ Eab`, the second with
integer weights over `ℤ²` (sum `4N₃`), so `2 ≠ 0` is not needed.

[formalises: v207 Theorem 217] -/
theorem theorem217 :
    HasSum (fun m : ℕ ↦ (-1) ^ m * (X : K⟦X⟧) ^ ((m + 1) ^ 2)) (N3 + ∑' q, Eab q) ∧
      HasSum (coneN (K := K)) (4 * N3) :=
  ⟨theorem217_first.1, theorem217_second⟩

/-- **Corollary 70**, both statements: given Lovejoy's (2.16), `M₃ = ½𝒩⁺`; and term by term
`M₃` at `q = 1/Q` is `−N₃(Q) = −½𝒩⁻(Q)`.

Scope: in `K[[q]]` (`q = X`), `K` any field, with Lovejoy's (2.16) as the hypothesis `h216`
(literature, as in the addendum); the cone sums with integer weights (`4M₃`, `4N₃`); the
reading at `q = 1/Q` is the identity of the summands in any field with `qQ = 1`.

[formalises: v207 Corollary 70] -/
theorem corollary70 (h216 : HasSum L216 (M3 : K⟦X⟧)) :
    HasSum conePlus (4 * M3 : K⟦X⟧) ∧
    (∀ {F : Type*} [Field F] (q Q : F), q * Q = 1 → ∀ m : ℕ, (-Q; Q)_(2 * (m + 1)) ≠ 0 →
      (q ^ 2; q ^ 2)_m * (-1) ^ (m + 1) * q ^ ((m + 1) ^ 2 + (m + 1)) / (-q; q)_(2 * (m + 1)) =
        -(Q ^ (m + 1) * (Q ^ 2; Q ^ 2)_m / (-Q; Q)_(2 * (m + 1)))) ∧
    HasSum (coneN (K := K)) (4 * N3) :=
  ⟨corollary70_plus h216, fun q Q h m hN ↦ corollary70_term q Q h m hN, theorem217_second⟩

end T217

end MockTheta.V207
