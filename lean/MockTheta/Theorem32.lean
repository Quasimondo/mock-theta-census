module

public import MockTheta.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

/-!
# Theorem 32 (addendum v42): the single-sum formula for the family

Notation of `docs/addendum-v42.md`: for `|q| < 1`, `y ≠ 0`, `ζ ∈ ℂ`,

  𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ,   H(ζ) = Σ ζᵐ q^{m²/4}/(q;q)ₘ,
  Tₙ(y) = Σ_{m≤n} (q/y)ᵐ/(q;q)ₘ,          𝒯_y(ζ) = Σ (ζy)ⁿ q^{n(n−2)/4} Tₙ(y).

## What is proved here

All four parts of Theorem 32, as identities of formal power series in `ζ` over any field `F`
in which `p ≠ 0` and `(q;q)ₘ ≠ 0` for all `m`, with `q = p⁴` (`p` stands for `q^{1/4}`), and
for (b) also `2 ≠ 0`. `ζ ↦ −ζ` is `rescale (-1)`, `ζ ↦ ζ′ = ζq^{1/2}` is `rescale (p ^ 2)`,
and `c = ζ·y·q^{−1/4}` is `C (y * p⁻¹) * X`.

* `theorem32_a`: `2·𝔉(z, y; q) = H(−ζ)·𝒯_y(ζ) + H(ζ)·𝒯_y(−ζ)` at `z = −ζ²y/q`
  (`famZeta`; `coeff_famZeta` checks that it is `𝔉` at that point).
* `theorem32_b`: `H(ζ′)·𝔉(z) + c·H(ζ)·𝔉(zq) = 𝒯_y(ζ)`.
* `theorem32_c`: `H(ζ)·H(−ζ′) + H(ζ′)·H(−ζ) = 2`.
* `theorem32_d`: `𝒯_y(ζ) − c·𝒯_y(ζ′) = H(ζ′)`.

The proofs follow v42, with one change: in (c), v42 shows that `V_j` is constant and takes
the limit `j → ∞`; here the coefficient of `ζ^{2n}` is computed directly
(`sum_c32`), and it is `q^{n²}/(q;q)_{2n}·(q^{1−n}; q)_{2n} = 0` for `n ≥ 1`, by the factor
`1 − q⁰`, the same mechanism as in (a) (`sum_e32`). No limit and no analysis is used.

Not done here: the analytic statement for complex `|q| < 1` (evaluation of the convergent
series) and the classical points of v42 §3.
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
    ∑ k ∈ range N, ∑ j ∈ range (k + 1), g k j =
      ∑ d ∈ range N, ∑ j ∈ range (N - d), g (d + j) j := by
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

/-- `C(k, 2)·2 = k(k − 1)`, as integers. -/
lemma choose_two_mul_two (k : ℕ) : ((k.choose 2 : ℕ) : ℤ) * 2 = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linear_combination ih

/-- `(−1)^{N−k} = (−1)^N·(−1)^k` for `k ≤ N`. -/
lemma neg_one_pow_sub {R : Type*} [Ring R] {N k : ℕ} (h : k ≤ N) :
    (-1 : R) ^ (N - k) = (-1) ^ N * (-1) ^ k := by
  conv_rhs => rw [← Nat.sub_add_cancel h, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, mul_one]

/-! ## The series

Power series in `ζ` over a field `F`; `p` plays the role of `q^{1/4}`, so `q = p⁴`. -/

open PowerSeries

/-- `H(ζ) = Σ ζᵐ q^{m²/4}/(q;q)ₘ`, with `q = p⁴`. -/
noncomputable def nahmH (p : F) : F⟦X⟧ :=
  PowerSeries.mk fun m ↦ p ^ (m ^ 2) / (p ^ 4; p ^ 4)_m

/-- `(y^n·Tₙ(y))` with `Tₙ(y) = Σ_{j≤n} (q/y)ʲ/(q;q)ⱼ`, written without division by `y`. -/
def partialT (p y : F) (n : ℕ) : F :=
  ∑ j ∈ range (n + 1), y ^ (n - j) * (p ^ 4) ^ j / (p ^ 4; p ^ 4)_j

/-- `𝒯_y(ζ) = Σ (ζy)ⁿ q^{n(n−2)/4} Tₙ(y)`, with `q = p⁴`; the factor `q^{n(n−2)/4} = p^{n(n−2)}`
is written `p^{n²}/(p²)ⁿ` (see `zpow_calT`). -/
noncomputable def calT (p y : F) : F⟦X⟧ :=
  PowerSeries.mk fun n ↦ p ^ (n ^ 2) / (p ^ 2) ^ n * partialT p y n

/-- The factor in `calT` is `p^{n(n−2)}`. -/
lemma zpow_calT {p : F} (hp : p ≠ 0) (n : ℕ) :
    p ^ (n ^ 2) / (p ^ 2) ^ n = p ^ ((n : ℤ) * (n - 2)) := by
  rw [← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hp]
  congr 1
  push_cast
  ring

/-- The family `𝔉(z, y; q) = Σ zⁿ q^{n(n+1)/2} (y;q)ₙ` as a power series in `z`, `q = p⁴`. -/
noncomputable def fam (p y : F) : F⟦X⟧ :=
  PowerSeries.mk fun n ↦ (p ^ 4) ^ ((n + 1).choose 2) * (y; p ^ 4)_n

/-- `𝔉(z, y; q)` at `z = −ζ²y/q`, as a power series in `ζ` (see `coeff_famZeta`). -/
noncomputable def famZeta (p y : F) : F⟦X⟧ :=
  PowerSeries.mk fun N ↦
    if Even N then (-1) ^ (N / 2) * y ^ (N / 2) * (p ^ 4) ^ ((N / 2).choose 2) * (y; p ^ 4)_(N / 2)
    else 0

/-- `famZeta` is `fam` at `z = −ζ²y/q`: its coefficient of `ζ^{2n}` is `(−y/q)ⁿ` times the
coefficient of `zⁿ` of `fam`, and its odd coefficients vanish. -/
lemma coeff_famZeta (p y : F) (hp : p ≠ 0) (n : ℕ) :
    coeff (2 * n) (famZeta p y) = (-y / p ^ 4) ^ n * coeff n (fam p y) ∧
      coeff (2 * n + 1) (famZeta p y) = 0 := by
  refine ⟨?_, by simp [famZeta]⟩
  have h4 : p ^ 4 ≠ 0 := pow_ne_zero _ hp
  have hc : (n + 1).choose 2 = n.choose 2 + n := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  simp only [famZeta, fam, coeff_mk, even_two_mul, ite_true, Nat.mul_div_cancel_left _ two_pos]
  rw [hc, pow_add, div_pow, neg_pow y]
  field_simp

/-! ## Theorem 32 (d) -/

lemma partialT_succ (p y : F) (n : ℕ) :
    partialT p y (n + 1) = y * partialT p y n + (p ^ 4) ^ (n + 1) / (p ^ 4; p ^ 4)_(n + 1) := by
  unfold partialT
  rw [sum_range_succ _ (n + 1), Nat.sub_self, pow_zero, one_mul, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [show n + 1 - j = n - j + 1 by omega, pow_succ]
  ring

/-- **Theorem 32 (d)** (v42): `𝒯_y(ζ) − c·𝒯_y(ζ′) = H(ζ′)` with `ζ′ = ζq^{1/2}`,
`c = ζ·y·q^{−1/4}`.

[formalises: v42 Theorem 32 (d)] -/
theorem theorem32_d (p y : F) (hp : p ≠ 0) :
    calT p y - C (y * p⁻¹) * X * rescale (p ^ 2) (calT p y) = rescale (p ^ 2) (nahmH p) := by
  ext n
  rcases n with _ | n
  · simp [calT, nahmH, partialT]
  rw [map_sub, mul_comm (C _), mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_rescale,
    coeff_rescale]
  simp only [calT, nahmH, coeff_mk, partialT_succ]
  have h4 := pow_ne_zero 4 hp
  field_simp
  ring

/-! ## Theorem 32 (c) -/

/-- **The finite identity behind Theorem 32 (c)**: the coefficient of `ζ^{2n}`, which is
`q^{n²}/(q;q)_{2n}·(q^{1−n}; q)_{2n}`, so `0` for `n ≥ 1` (this replaces the limit
`V_j → 2` of v42 by the factor `1 − q⁰`). -/
theorem sum_c32 {q : F} (hq0 : q ≠ 0) (hq : ∀ m, (q; q)_m ≠ 0) (n : ℕ) :
    ∑ k ∈ range (2 * n + 1), (-1) ^ k * q ^ (e32 n k + k) / ((q; q)_k * (q; q)_(2 * n - k)) =
      if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [e32]
  simp only [hn.ne', ↓reduceIte]
  have key : ∀ k ∈ range (2 * n + 1),
      (-1) ^ k * q ^ (e32 n k + k) / ((q; q)_k * (q; q)_(2 * n - k)) =
        q ^ (n ^ 2) / (q; q)_(2 * n) *
          (qChoose q (2 * n) k * (-(q ^ (-((n - 1 : ℕ) : ℤ)))) ^ k * q ^ k.choose 2) := by
    intro k hk
    rw [mem_range] at hk
    rw [qChoose_eq_div hq (by omega)]
    have hpow : q ^ (e32 n k + k) =
        q ^ (n ^ 2) * ((q ^ (-((n - 1 : ℕ) : ℤ))) ^ k * q ^ k.choose 2) := by
      rw [← zpow_natCast (q ^ _), ← zpow_mul, ← zpow_natCast q (k.choose 2),
        ← zpow_natCast q (n ^ 2), ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      unfold e32
      push_cast [Nat.cast_sub (show 1 ≤ n from hn)]
      ring
    have h1 := hq k
    have h2 := hq (2 * n - k)
    have h3 := hq (2 * n)
    rw [hpow, neg_pow]
    field_simp
    ring
  rw [sum_congr rfl key, ← mul_sum, ← qPochhammer_eq_sum_qChoose,
    qPochhammer_zpow_neg_eq_zero hq0 (by omega), mul_zero]

/-- The powers of `p` in the coefficients of `H·𝒯` and `H·H` are powers of `q = p⁴`. -/
lemma p_pow_bridge {p : F} (hp : p ≠ 0) {n k : ℕ} (hk : k ≤ 2 * n) :
    p ^ ((2 * n - k) ^ 2) * (p ^ (k ^ 2) / (p ^ 2) ^ k) = (p ^ 4) ^ e32 n k := by
  rw [← pow_mul, mul_div_assoc', ← pow_add, ← zpow_natCast, ← zpow_natCast p (2 * k),
    ← zpow_sub₀ hp, ← zpow_natCast p 4, ← zpow_mul]
  congr 1
  have := choose_two_mul_two k
  unfold e32
  push_cast [Nat.cast_sub hk]
  linear_combination (-2) * this

/-- Splitting a sum over the antidiagonal of `N` as a sum over the second index. -/
lemma sum_antidiagonal_snd {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ × ℕ → M) :
    ∑ x ∈ Finset.antidiagonal N, g x = ∑ k ∈ range (N + 1), g (N - k, k) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  congr 2; omega

/-- **Theorem 32 (c)** (v42): `H(ζ)·H(−ζ′) + H(ζ′)·H(−ζ) = 2`, `ζ′ = ζq^{1/2}`.

[formalises: v42 Theorem 32 (c)] -/
theorem theorem32_c (p : F) (hp : p ≠ 0) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) :
    nahmH p * rescale (-1) (rescale (p ^ 2) (nahmH p)) +
        rescale (p ^ 2) (nahmH p) * rescale (-1) (nahmH p) = C 2 := by
  ext N
  rw [map_add, coeff_mul, coeff_mul, ← sum_add_distrib, sum_antidiagonal_snd, coeff_C]
  simp only [coeff_rescale, nahmH, coeff_mk]
  set t : ℕ → F := fun k ↦
    (-1) ^ k * (p ^ (k ^ 2) / (p ^ 4; p ^ 4)_k) * (p ^ ((N - k) ^ 2) / (p ^ 4; p ^ 4)_(N - k)) *
      (p ^ 2) ^ k with ht
  have h1 : ∀ k ∈ range (N + 1),
      p ^ ((N - k) ^ 2) / (p ^ 4; p ^ 4)_(N - k) *
          ((-1) ^ k * ((p ^ 2) ^ k * (p ^ (k ^ 2) / (p ^ 4; p ^ 4)_k))) +
        (p ^ 2) ^ (N - k) * (p ^ ((N - k) ^ 2) / (p ^ 4; p ^ 4)_(N - k)) *
          ((-1) ^ k * (p ^ (k ^ 2) / (p ^ 4; p ^ 4)_k)) =
      t k + (-1) ^ N * t (N - k) := by
    intro k hk
    rw [mem_range] at hk
    simp only [ht, show N - (N - k) = k by omega, neg_one_pow_sub (R := F) (show k ≤ N by omega)]
    have : ((-1 : F) ^ N) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination -((p ^ 2) ^ (N - k) * (p ^ ((N - k) ^ 2) / (p ^ 4; p ^ 4)_(N - k)) *
      ((-1) ^ k * (p ^ (k ^ 2) / (p ^ 4; p ^ 4)_k))) * this
  have hr : ∑ k ∈ range (N + 1), t (N - k) = ∑ k ∈ range (N + 1), t k := by
    simpa using sum_range_reflect t (N + 1)
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, hr]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · -- `N = 2n`: twice the sum of `sum_c32`
    rw [pow_mul, neg_one_sq, one_pow, one_mul, ← two_mul]
    have h4 : p ^ 4 ≠ 0 := pow_ne_zero 4 hp
    have hterm : ∀ k ∈ range (2 * n + 1), t k =
        (-1) ^ k * (p ^ 4) ^ (e32 n k + k) / ((p ^ 4; p ^ 4)_k * (p ^ 4; p ^ 4)_(2 * n - k)) := by
      intro k hk
      rw [mem_range] at hk
      rw [zpow_add₀ h4, zpow_natCast, ← p_pow_bridge hp (by omega : k ≤ 2 * n)]
      have := hq k
      have := hq (2 * n - k)
      simp only [ht]
      field_simp
      ring
    rw [sum_congr rfl hterm, sum_c32 h4 hq n]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · -- `N = 2n + 1`: the two halves cancel
    rw [pow_succ, pow_mul, neg_one_sq, one_pow]
    simp

/-! ## Theorem 32 (a) -/

/-- **Theorem 32 (a)** (v42): `𝔉(z, y; q) = ½·[H(−ζ)·𝒯_y(ζ) + H(ζ)·𝒯_y(−ζ)]` for
`z = −ζ²y/q`, stated without the `½`.

[formalises: v42 Theorem 32 (a)] -/
theorem theorem32_a (p y : F) (hp : p ≠ 0) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) :
    C 2 * famZeta p y = rescale (-1) (nahmH p) * calT p y + nahmH p * rescale (-1) (calT p y) := by
  ext N
  rw [coeff_C_mul, map_add, coeff_mul, coeff_mul, ← sum_add_distrib, sum_antidiagonal_snd]
  simp only [coeff_rescale, nahmH, calT, famZeta, coeff_mk]
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · -- `N = 2n`: twice the finite identity `sum_e32`
    have h4 : p ^ 4 ≠ 0 := pow_ne_zero 4 hp
    simp only [even_two_mul, ite_true, Nat.mul_div_cancel_left _ two_pos]
    rw [← sum_e32 y h4 hq n, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    rw [neg_one_pow_sub (show k ≤ 2 * n by omega), pow_mul, neg_one_sq, one_pow, one_mul,
      ← p_pow_bridge hp (by omega : k ≤ 2 * n)]
    unfold partialT
    have := hq (2 * n - k)
    field_simp
    ring
  · -- `N = 2n + 1`: the two products cancel
    simp only [Nat.not_even_bit1, ite_false, mul_zero]
    refine (sum_eq_zero fun k hk ↦ ?_).symm
    rw [mem_range] at hk
    rw [neg_one_pow_sub (show k ≤ 2 * n + 1 by omega), pow_succ, pow_mul, neg_one_sq, one_pow]
    ring

/-! ## Theorem 32 (b) -/

/-- `rescale a` and `rescale b` commute. -/
lemma rescale_comm (a b : F) (f : F⟦X⟧) : rescale a (rescale b f) = rescale b (rescale a f) := by
  rw [rescale_rescale, rescale_rescale, mul_comm]

/-- `rescale` fixes constants. -/
lemma rescale_C' (a c : F) : rescale a (C c) = C c := by
  ext n
  rcases n with _ | n <;> simp [coeff_rescale, coeff_C]

/-- **Theorem 32 (b)** (v42): `H(ζ′)·𝔉(z, y; q) + c·H(ζ)·𝔉(zq, y; q) = 𝒯_y(ζ)`, with
`ζ′ = ζq^{1/2}`, `c = ζ·y·q^{−1/4}` and `z = −ζ²y/q` (so `zq` is the value at `ζ′`).
As in v42 it follows from (a) at `ζ` and `ζ′`, (d) at `ζ` and `−ζ`, and (c).

[formalises: v42 Theorem 32 (b)] -/
theorem theorem32_b (p y : F) (hp : p ≠ 0) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) (h2 : (2 : F) ≠ 0) :
    rescale (p ^ 2) (nahmH p) * famZeta p y +
        C (y * p⁻¹) * X * nahmH p * rescale (p ^ 2) (famZeta p y) = calT p y := by
  have ha := theorem32_a p y hp hq
  have ha' := congrArg (rescale (p ^ 2)) ha
  have hd := theorem32_d p y hp
  have hdm := congrArg (rescale (-1)) hd
  have hc := theorem32_c p hp hq
  simp only [map_add, map_mul, map_sub, rescale_C', rescale_X] at ha' hdm
  rw [rescale_comm (p ^ 2) (-1), rescale_comm (p ^ 2) (-1) (calT p y)] at ha'
  -- `(2 : F⟦X⟧)` is not a zero divisor
  have h2' : (C 2 : F⟦X⟧) ≠ 0 := by rwa [Ne, map_eq_zero_iff _ (C_injective)]
  refine mul_left_cancel₀ h2' ?_
  simp only [map_mul, map_neg, map_one] at hd hdm ⊢
  linear_combination rescale (p ^ 2) (nahmH p) * ha + C y * C p⁻¹ * X * nahmH p * ha' +
    calT p y * hc - nahmH p * rescale (-1) (rescale (p ^ 2) (nahmH p)) * hd +
    nahmH p * rescale (p ^ 2) (nahmH p) * hdm

/-! ## The whole statement -/

/-- **Theorem 32** (v42), all four parts, as identities of formal power series in `ζ`.

[formalises: v42 Theorem 32] -/
theorem theorem32 (p y : F) (hp : p ≠ 0) (hq : ∀ m, (p ^ 4; p ^ 4)_m ≠ 0) (h2 : (2 : F) ≠ 0) :
    C 2 * famZeta p y = rescale (-1) (nahmH p) * calT p y + nahmH p * rescale (-1) (calT p y) ∧
    rescale (p ^ 2) (nahmH p) * famZeta p y +
        C (y * p⁻¹) * X * nahmH p * rescale (p ^ 2) (famZeta p y) = calT p y ∧
    nahmH p * rescale (-1) (rescale (p ^ 2) (nahmH p)) +
        rescale (p ^ 2) (nahmH p) * rescale (-1) (nahmH p) = C 2 ∧
    calT p y - C (y * p⁻¹) * X * rescale (p ^ 2) (calT p y) = rescale (p ^ 2) (nahmH p) :=
  ⟨theorem32_a p y hp hq, theorem32_b p y hp hq h2, theorem32_c p hp hq, theorem32_d p y hp⟩

end MockTheta
