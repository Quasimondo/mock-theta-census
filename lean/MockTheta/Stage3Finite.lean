module

public import MockTheta.Theorem32
import Mathlib.Tactic

/-!
# Stage 3, finite pieces: Lemmas P16 (v61), P68 and P69 (v92)

* `lemmaP16_step`, `lemmaP16_finite`: **Lemma P16** (v61), the recursion of the Casoratian
  `W_i = Y_i·Ψ_{i+1} − Y_{i+1}·Ψ_i` of two solutions of `L(Y)_i = Y_i − Y_{i+1} − p^{2i+3}Y_{i+2}`
  with sources `r`, `σ`, and its iteration to any `I` (a finite identity in any commutative
  ring). The limit `I → ∞` for bounded `Y` is not done.
* `lemmaP68`: **Lemma P68** (v92), `Σ_{m+j≤L} (−1)ʲ Q^{m(N+1)+j(j+1)/2}/((Q)_m(Q)_j) = (Q)_N`
  for `L ≥ N`, over a field with `(Q)_m ≠ 0`.
* `lemmaP69`: **Lemma P69** (v92), the involutions `R₁`, `R₂` of `ℤ²`.
-/

open Finset
open scoped QTheory

@[expose] public section

namespace MockTheta

/-! ## Lemma P16 -/

section P16

variable {R : Type*} [CommRing R]

/-- **Lemma P16** (v61), first statement: if `Y_i = Y_{i+1} + p^{2i+3}Y_{i+2} + r_i` and
`Ψ_i = Ψ_{i+1} + p^{2i+3}Ψ_{i+2} + σ_i`, then `W_i = −p^{2i+3}W_{i+1} + r_iΨ_{i+1} − σ_iY_{i+1}`. -/
theorem lemmaP16_step (p : R) (Y Ψ r σ : ℕ → R)
    (hY : ∀ i, Y i = Y (i + 1) + p ^ (2 * i + 3) * Y (i + 2) + r i)
    (hΨ : ∀ i, Ψ i = Ψ (i + 1) + p ^ (2 * i + 3) * Ψ (i + 2) + σ i) (i : ℕ) :
    Y i * Ψ (i + 1) - Y (i + 1) * Ψ i =
      -p ^ (2 * i + 3) * (Y (i + 1) * Ψ (i + 2) - Y (i + 2) * Ψ (i + 1)) +
        r i * Ψ (i + 1) - σ i * Y (i + 1) := by
  rw [hY i, hΨ i]
  ring

/-- **Lemma P16** (v61), the iterated identity: for every `I`,
`W₀ = Σ_{i<I} (−1)ⁱ p^{i²+2i} [r_iΨ_{i+1} − σ_iY_{i+1}] + (−1)ᴵ p^{I²+2I} W_I`.

[formalises: v61 Lemma P16 (finite identity)] -/
theorem lemmaP16_finite (p : R) (Y Ψ r σ : ℕ → R)
    (hY : ∀ i, Y i = Y (i + 1) + p ^ (2 * i + 3) * Y (i + 2) + r i)
    (hΨ : ∀ i, Ψ i = Ψ (i + 1) + p ^ (2 * i + 3) * Ψ (i + 2) + σ i) (I : ℕ) :
    Y 0 * Ψ 1 - Y 1 * Ψ 0 =
      ∑ i ∈ range I, (-1) ^ i * p ^ (i ^ 2 + 2 * i) * (r i * Ψ (i + 1) - σ i * Y (i + 1)) +
        (-1) ^ I * p ^ (I ^ 2 + 2 * I) * (Y I * Ψ (I + 1) - Y (I + 1) * Ψ I) := by
  induction I with
  | zero => simp
  | succ I ih =>
    rw [ih, sum_range_succ, lemmaP16_step p Y Ψ r σ hY hΨ I]
    have e : p ^ ((I + 1) ^ 2 + 2 * (I + 1)) = p ^ (I ^ 2 + 2 * I) * p ^ (2 * I + 3) := by
      rw [← pow_add]; congr 1; ring
    rw [e, pow_succ]
    ring

end P16

/-! ## Lemma P68 -/

section P68

variable {F : Type*} [Field F]

/-- The inner sum of Lemma P68 at `m + j = n`: `Q^{n(N+1)}·(Q^{−N};Q)_n/(Q)_n`, by the
`q`-binomial theorem. -/
lemma P68_antidiag {Q : F} (hQ0 : Q ≠ 0) (hQ : ∀ m, (Q; Q)_m ≠ 0) (N n : ℕ) :
    ∑ x ∈ antidiagonal n, (-1) ^ x.2 * Q ^ (x.1 * (N + 1) + (x.2 + 1).choose 2) /
        ((Q; Q)_x.1 * (Q; Q)_x.2) =
      Q ^ (n * (N + 1)) * (Q ^ (-(N : ℤ)); Q)_n / (Q; Q)_n := by
  rw [qPochhammer_eq_sum_qChoose, mul_sum, sum_div, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j m ↦ (-1) ^ j * Q ^ (m * (N + 1) + (j + 1).choose 2) / ((Q; Q)_m * (Q; Q)_j))]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have hkn : k ≤ n := by omega
  rw [qChoose_eq_div hQ hkn]
  have h1 := hQ (n - k)
  have h2 := hQ k
  have h3 := hQ n
  have e1 : (Q ^ (-(N : ℤ))) ^ k = (Q ^ k)⁻¹ ^ N := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul]
    ring_nf
  have e2 : Q ^ (n * (N + 1)) = Q ^ ((n - k) * (N + 1)) * (Q ^ k) ^ N * Q ^ k := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
    rw [Nat.add_sub_cancel_left]
    ring
  have e3 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  rw [neg_pow (Q ^ (-(N : ℤ))) k, e1, e2, e3, pow_add]
  have hk0 : (Q ^ k) ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hQ0)
  rw [inv_pow]
  field_simp
  ring

/-- `(Q^{−N};Q)_n·(Q)_{N−n}·Q^{nN} = (−1)ⁿ Q^{n(n−1)/2} (Q)_N` for `n ≤ N`. -/
lemma qPoch_neg_N {Q : F} (hQ0 : Q ≠ 0) {N : ℕ} :
    ∀ n ≤ N, ((Q ^ N)⁻¹; Q)_n * (Q; Q)_(N - n) * (Q ^ n) ^ N =
      (-1) ^ n * Q ^ n.choose 2 * (Q; Q)_N := by
  intro n
  induction n with
  | zero => intro _; simp [qPochhammer_zero]
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    obtain ⟨d, hd⟩ : ∃ d, N - n = d + 1 := ⟨N - n - 1, by omega⟩
    have hd' : N - (n + 1) = d := by omega
    rw [hd, qPochhammer_succ'] at ih
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [qPochhammer_succ', hd', hc]
    have hN : Q ^ N = Q ^ n * Q ^ (d + 1) := by rw [← pow_add]; congr 1; omega
    have hQN : Q ^ N ≠ 0 := pow_ne_zero _ hQ0
    have key : (1 - (Q ^ N)⁻¹ * Q ^ n) * Q ^ N = -Q ^ n * (1 - Q * Q ^ d) := by
      rw [sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hQN, one_mul, hN]
      ring
    calc ((Q ^ N)⁻¹; Q)_n * (1 - (Q ^ N)⁻¹ * Q ^ n) * (Q; Q)_d * (Q ^ (n + 1)) ^ N
        = ((Q ^ N)⁻¹; Q)_n * ((1 - (Q ^ N)⁻¹ * Q ^ n) * Q ^ N) * (Q; Q)_d * (Q ^ n) ^ N := by
          rw [pow_succ, mul_pow]; ring
      _ = -Q ^ n * (((Q ^ N)⁻¹; Q)_n * ((Q; Q)_d * (1 - Q * Q ^ d)) * (Q ^ n) ^ N) := by
          rw [key]; ring
      _ = (-1) ^ (n + 1) * Q ^ (n.choose 2 + n) * (Q; Q)_N := by
          rw [ih]; ring

/-- **Lemma P68** (v92): for `L ≥ N`,
`Σ_{m,j≥0, m+j≤L} (−1)ʲ Q^{m(N+1)+j(j+1)/2}/((Q)_m(Q)_j) = (Q)_N`.

[formalises: v92 Lemma P68] -/
theorem lemmaP68 {Q : F} (hQ0 : Q ≠ 0) (hQ : ∀ m, (Q; Q)_m ≠ 0) {N L : ℕ} (hL : N ≤ L) :
    ∑ n ∈ range (L + 1), ∑ x ∈ antidiagonal n,
        (-1) ^ x.2 * Q ^ (x.1 * (N + 1) + (x.2 + 1).choose 2) / ((Q; Q)_x.1 * (Q; Q)_x.2) =
      (Q; Q)_N := by
  simp_rw [P68_antidiag hQ0 hQ N]
  -- the terms with `n > N` vanish
  rw [← sum_range_add_sum_Ico _ (by omega : N + 1 ≤ L + 1),
    sum_eq_zero (s := Ico (N + 1) (L + 1)) fun n hn ↦ by
      rw [mem_Ico] at hn
      rw [qPochhammer_zpow_neg_eq_zero hQ0 (by omega : N < n)]
      simp,
    add_zero]
  -- the remaining sum is `(Q;Q)_N` by the `q`-binomial theorem at `a = Q`
  rw [qPochhammer_eq_sum_qChoose (a := Q)]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [mem_range] at hn
  have hnN : n ≤ N := by omega
  have h := qPoch_neg_N hQ0 n hnN
  rw [show Q ^ (-(N : ℤ)) = (Q ^ N)⁻¹ by rw [zpow_neg, zpow_natCast], qChoose_eq_div hQ hnN]
  have h1 := hQ n
  have h2 := hQ (N - n)
  have h3 : (Q ^ n) ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hQ0)
  have hA : ((Q ^ N)⁻¹; Q)_n =
      (-1) ^ n * Q ^ n.choose 2 * (Q; Q)_N / ((Q; Q)_(N - n) * (Q ^ n) ^ N) := by
    rw [eq_div_iff (mul_ne_zero h2 h3), ← mul_assoc, h]
  rw [hA, show Q ^ (n * (N + 1)) = (Q ^ n) ^ N * Q ^ n by rw [← pow_mul, ← pow_add]; ring_nf]
  field_simp
  ring

end P68

/-! ## Lemma P69 -/

/-- `R₁(n, ν) = (−4n − 3ν − 2, 5n + 4ν + 2)`. -/
def R1 (v : ℤ × ℤ) : ℤ × ℤ := (-4 * v.1 - 3 * v.2 - 2, 5 * v.1 + 4 * v.2 + 2)

/-- `R₂(n, ν) = (−4n + 3ν − 1, −5n + 4ν − 1)`. -/
def R2 (v : ℤ × ℤ) : ℤ × ℤ := (-4 * v.1 + 3 * v.2 - 1, -5 * v.1 + 4 * v.2 - 1)

/-- `X = 10n + 3`. -/
def PX (v : ℤ × ℤ) : ℤ := 10 * v.1 + 3

/-- `Y = 6ν + 1`. -/
def PY (v : ℤ × ℤ) : ℤ := 6 * v.2 + 1

/-- **Lemma P69** (v92). `R₁`, `R₂` are involutions of `ℤ²`; they act on `(X, Y)` by
`(−4X − 5Y, 3X + 4Y)` and `(−4X + 5Y, −3X + 4Y)`; they preserve `3X² − 5Y²` and the parity of
`n + ν`; the fixed points are `X = −Y` and `X = Y`; on `5Y² > 3X²` they preserve the sign of `Y`;
and they map the open cone `|X| < |Y|` into its complement (`|X′| > |Y′|`).

[formalises: v92 Lemma P69] -/
theorem lemmaP69 :
    (∀ v, R1 (R1 v) = v) ∧ (∀ v, R2 (R2 v) = v) ∧
    (∀ v, PX (R1 v) = -4 * PX v - 5 * PY v ∧ PY (R1 v) = 3 * PX v + 4 * PY v) ∧
    (∀ v, PX (R2 v) = -4 * PX v + 5 * PY v ∧ PY (R2 v) = -3 * PX v + 4 * PY v) ∧
    (∀ v, 3 * PX (R1 v) ^ 2 - 5 * PY (R1 v) ^ 2 = 3 * PX v ^ 2 - 5 * PY v ^ 2) ∧
    (∀ v, 3 * PX (R2 v) ^ 2 - 5 * PY (R2 v) ^ 2 = 3 * PX v ^ 2 - 5 * PY v ^ 2) ∧
    (∀ v, Even ((R1 v).1 + (R1 v).2) ↔ Even (v.1 + v.2)) ∧
    (∀ v, Even ((R2 v).1 + (R2 v).2) ↔ Even (v.1 + v.2)) ∧
    (∀ v, R1 v = v ↔ PX v = -PY v) ∧ (∀ v, R2 v = v ↔ PX v = PY v) ∧
    (∀ v, 3 * PX v ^ 2 < 5 * PY v ^ 2 →
      (0 < PY (R1 v) ↔ 0 < PY v) ∧ (0 < PY (R2 v) ↔ 0 < PY v)) ∧
    (∀ v, |PX v| < |PY v| → |PY (R1 v)| < |PX (R1 v)| ∧ |PY (R2 v)| < |PX (R2 v)|) := by
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_,
    fun v ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun v h ↦ ?_, fun v h ↦ ?_⟩
  · simp only [R1]; ext <;> ring
  · simp only [R2]; ext <;> ring
  · simp only [PX, PY, R1]; constructor <;> ring
  · simp only [PX, PY, R2]; constructor <;> ring
  · simp only [PX, PY, R1]; ring
  · simp only [PX, PY, R2]; ring
  · simp only [R1]
    rw [show -4 * v.1 - 3 * v.2 - 2 + (5 * v.1 + 4 * v.2 + 2) = v.1 + v.2 by ring]
  · simp only [R2]
    rw [show -4 * v.1 + 3 * v.2 - 1 + (-5 * v.1 + 4 * v.2 - 1) =
      v.1 + v.2 + 2 * (-5 * v.1 + 3 * v.2 - 1) by ring]
    simp [Int.even_add, parity_simps]
  · simp only [R1, PX, PY, Prod.ext_iff]
    constructor
    · rintro ⟨h1, -⟩; omega
    · intro h; constructor <;> omega
  · simp only [R2, PX, PY, Prod.ext_iff]
    constructor
    · rintro ⟨h1, -⟩; omega
    · intro h; constructor <;> omega
  · simp only [PX, PY, R1, R2] at h ⊢
    set X := 10 * v.1 + 3
    set Y := 6 * v.2 + 1
    have hX : 10 * (-4 * v.1 - 3 * v.2 - 2) + 3 = -4 * X - 5 * Y := by simp only [X, Y]; ring
    have hY1 : 6 * (5 * v.1 + 4 * v.2 + 2) + 1 = 3 * X + 4 * Y := by simp only [X, Y]; ring
    have hY2 : 6 * (-5 * v.1 + 4 * v.2 - 1) + 1 = -3 * X + 4 * Y := by simp only [X, Y]; ring
    rw [hY1, hY2]
    have h9 : 9 * X ^ 2 < 16 * Y ^ 2 := by nlinarith [sq_nonneg Y]
    constructor <;> constructor <;> intro hp <;> nlinarith [sq_nonneg X, sq_nonneg Y, sq_abs X]
  · simp only [PX, PY, R1, R2] at h ⊢
    set X := 10 * v.1 + 3
    set Y := 6 * v.2 + 1
    have e1 : 10 * (-4 * v.1 - 3 * v.2 - 2) + 3 = -4 * X - 5 * Y := by simp only [X, Y]; ring
    have e2 : 6 * (5 * v.1 + 4 * v.2 + 2) + 1 = 3 * X + 4 * Y := by simp only [X, Y]; ring
    have e3 : 10 * (-4 * v.1 + 3 * v.2 - 1) + 3 = -4 * X + 5 * Y := by simp only [X, Y]; ring
    have e4 : 6 * (-5 * v.1 + 4 * v.2 - 1) + 1 = -3 * X + 4 * Y := by simp only [X, Y]; ring
    rw [e1, e2, e3, e4]
    have hsq : X ^ 2 < Y ^ 2 := sq_lt_sq.mpr h
    constructor <;> apply sq_lt_sq.mp <;> nlinarith [sq_nonneg (X - Y), sq_nonneg (X + Y)]

end MockTheta
