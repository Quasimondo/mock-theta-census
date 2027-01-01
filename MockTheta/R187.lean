module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# v187 Lemma P183: the single sum on all integers

`a_m` and `V_e^{(m)}` continued to all integers by their recurrences
`a_m(1 + q^m) = −a_{m−1}q^m` and `V^{(m)} − V^{(m−1)} = 2c_m`, with
`c_n = (−1)^n q^{n² + kn}/(1 + q^n)` (`k = (e + 1)/2`; `−e` corresponds to `1 − k`).
Everything is over an arbitrary field `F` with `q ∈ F`.
-/

@[expose] public section

open Finset

namespace MockTheta.RK

variable {F : Type*} [Field F]

/-- `c_n(e) = (−1)^n q^{n² + (e+1)n/2}/(1 + q^n)` with `k = (e + 1)/2`, for every integer `n`. -/
noncomputable def rk_cz (q : F) (k n : ℤ) : F := (-1) ^ n * q ^ (n ^ 2 + k * n) / (1 + q ^ n)

lemma rk_neg_one_zpow_neg (n : ℤ) : ((-1 : F) ^ (-n)) = (-1) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

lemma rk_cz_neg {q : F} (hq : q ≠ 0) (hq1 : ∀ m : ℤ, 1 + q ^ m ≠ 0) (k n : ℤ) :
    rk_cz q k (-n) = rk_cz q (1 - k) n := by
  have h1 := hq1 n
  have h2 := hq1 (-n)
  have hn : q ^ n ≠ 0 := zpow_ne_zero _ hq
  rw [rk_cz, rk_cz, rk_neg_one_zpow_neg, zpow_neg,
    show (-n) ^ 2 + k * -n = (n ^ 2 + (1 - k) * n) - n by ring, zpow_sub₀ hq,
    show 1 + (q ^ n)⁻¹ = (1 + q ^ n) / q ^ n by rw [add_div, div_self hn, one_div, add_comm]]
  field_simp

/-- **Lemma P183 (a)**, first part: `a_{−1−i} = −2(−1)^i(−q)_i`. -/
lemma rk_P183a_a {q : F} (hq : q ≠ 0) (hq1 : ∀ m : ℤ, 1 + q ^ m ≠ 0) {a : ℤ → F}
    (ha0 : a 0 = 1) (ha : ∀ m ≤ 0, a m * (1 + q ^ m) = -a (m - 1) * q ^ m) (i : ℕ) :
    a (-1 - i) = -2 * (-1) ^ i * ∏ j ∈ range i, (1 + q ^ (j + 1)) := by
  induction i with
  | zero =>
    have e1 := ha 0 le_rfl
    simp only [zpow_zero, ha0, one_add_one_eq_two, zero_sub] at e1
    simp only [CharP.cast_eq_zero, sub_zero, range_zero, prod_empty, pow_zero]
    linear_combination e1
  | succ i ih =>
    have e1 := ha (-1 - i) (by omega)
    rw [show -1 - ((i + 1 : ℕ) : ℤ) = -1 - (i : ℤ) - 1 by push_cast; ring]
    have hz : q ^ ((i : ℤ) + 1) ≠ 0 := zpow_ne_zero _ hq
    have hn := hq1 ((i : ℤ) + 1)
    rw [prod_range_succ]
    rw [ih, show -1 - (i : ℤ) = -((i : ℤ) + 1) by ring, zpow_neg,
      show 1 + (q ^ ((i : ℤ) + 1))⁻¹ = (1 + q ^ ((i : ℤ) + 1)) / q ^ ((i : ℤ) + 1) by
        rw [add_div, div_self hz, one_div, add_comm]] at e1
    have : (q ^ (i + 1) : F) = q ^ ((i : ℤ) + 1) := by
      rw [← zpow_natCast]; push_cast; rfl
    rw [this]
    field_simp at e1
    rw [show -((i : ℤ) + 1) - 1 = -1 - (i : ℤ) - 1 by ring] at e1
    linear_combination e1

/-- **Lemma P183 (a)**, second part: `V_e^{(−1−i)} = 1 − V_{−e}^{(i)}`. -/
lemma rk_P183a_V {q : F} (hq : q ≠ 0) (hq1 : ∀ m : ℤ, 1 + q ^ m ≠ 0) (k : ℤ) {V W : ℤ → F}
    (hV0 : V 0 = 1) (hV : ∀ m, V m - V (m - 1) = 2 * rk_cz q k m)
    (hW0 : W 0 = 1) (hW : ∀ m, W m - W (m - 1) = 2 * rk_cz q (1 - k) m) (i : ℕ) :
    V (-1 - i) = 1 - W i := by
  induction i with
  | zero =>
    have e2 := hV 0
    simp only [zpow_zero, one_add_one_eq_two, zero_sub, rk_cz] at e2
    simp only [CharP.cast_eq_zero, sub_zero, hW0]
    rw [hV0] at e2
    have h2 : (2 : F) ≠ 0 := by have := hq1 0; rwa [zpow_zero, one_add_one_eq_two] at this
    field_simp at e2
    simp at e2
    linear_combination e2
  | succ i ih =>
    have e2 := hV (-1 - i)
    have e3 := hW (i + 1)
    have hc := rk_cz_neg hq hq1 k (i + 1)
    rw [show -1 - ((i + 1 : ℕ) : ℤ) = -1 - (i : ℤ) - 1 by push_cast; ring]
    rw [show ((i : ℤ) + 1 - 1) = i by ring] at e3
    rw [show -((i : ℤ) + 1) = -1 - (i : ℤ) by ring] at hc
    rw [hc] at e2
    push_cast
    linear_combination ih - e2 + e3

/-- **Lemma P183 (a)**: `a_{−1−i} = −2(−1)^i(−q)_i` and `V_e^{(−1−i)} = 1 − V_{−e}^{(i)}`. -/
lemma rk_P183a {q : F} (hq : q ≠ 0) (hq1 : ∀ m : ℤ, 1 + q ^ m ≠ 0) (k : ℤ) {a V W : ℤ → F}
    (ha0 : a 0 = 1) (ha : ∀ m ≤ 0, a m * (1 + q ^ m) = -a (m - 1) * q ^ m)
    (hV0 : V 0 = 1) (hV : ∀ m, V m - V (m - 1) = 2 * rk_cz q k m)
    (hW0 : W 0 = 1) (hW : ∀ m, W m - W (m - 1) = 2 * rk_cz q (1 - k) m) (i : ℕ) :
    a (-1 - i) = -2 * (-1) ^ i * ∏ j ∈ range i, (1 + q ^ (j + 1)) ∧
      V (-1 - i) = 1 - W i :=
  ⟨rk_P183a_a hq hq1 ha0 ha i, rk_P183a_V hq hq1 k hV0 hV hW0 hW i⟩

/-! ## Roots of odd order -/

section Odd

variable {ζ : F} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : Odd N) (h2 : (2 : F) ≠ 0)
include hζ hN

lemma rk_zeta_ne : ζ ≠ 0 := hζ.ne_zero (by rintro rfl; simp at hN)

include h2 in
lemma rk_one_add_zeta_ne (m : ℤ) : 1 + ζ ^ m ≠ 0 := by
  intro h
  have h1 : ζ ^ m = -1 := by linear_combination h
  have h2m : ζ ^ (2 * m) = 1 := by rw [mul_comm, zpow_mul, h1]; norm_num
  rw [hζ.zpow_eq_one_iff_dvd] at h2m
  have hc : IsCoprime (N : ℤ) 2 := by
    obtain ⟨t, rfl⟩ := hN
    exact ⟨1, -t, by push_cast; ring⟩
  have hm := hc.dvd_of_dvd_mul_left h2m
  rw [← hζ.zpow_eq_one_iff_dvd, h1] at hm
  apply h2
  linear_combination -hm

lemma rk_zeta_zpow_add (m : ℤ) : ζ ^ (m + N) = ζ ^ m := by
  rw [zpow_add₀ (rk_zeta_ne hζ hN), hζ.zpow_eq_one, mul_one]

/-- `Π_{k<N} (1 + ζ^k) = 2`. -/
lemma rk_prod_one_add_zeta : ∏ j ∈ range N, (1 + ζ ^ j) = 2 := by
  have hN0 : 0 < N := hN.pos
  have h := congrArg (Polynomial.eval (-1 : F))
    (X_pow_sub_C_eq_prod hζ (α := 1) (a := 1) hN0 (one_pow N))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, mul_one, hN.neg_one_pow] at h
  have h' : ∏ i ∈ range N, (-1 - ζ ^ i) = (-1) ^ N * ∏ i ∈ range N, (1 + ζ ^ i) := by
    have : ∀ i : ℕ, -1 - ζ ^ i = (-1) * (1 + ζ ^ i) := fun i ↦ by ring
    simp_rw [this]
    rw [prod_mul_distrib, prod_const, card_range]
  rw [h', hN.neg_one_pow] at h
  linear_combination h

omit hζ hN in
/-- `a_n·Π_{j<n}(1 + ζ^{j+1}) = (−1)^n Π_{j<n} ζ^{j+1}` for `n ≥ 0`. -/
lemma rk_a_nat {a : ℤ → F} (ha0 : a 0 = 1) (ha : ∀ m, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m)
    (n : ℕ) : a n * ∏ j ∈ range n, (1 + ζ ^ (j + 1)) = (-1) ^ n * ∏ j ∈ range n, ζ ^ (j + 1) := by
  induction n with
  | zero => simp [ha0]
  | succ n ih =>
    have e := ha ((n + 1 : ℕ) : ℤ)
    rw [zpow_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at e
    rw [prod_range_succ, prod_range_succ, pow_succ]
    linear_combination (∏ j ∈ range n, (1 + ζ ^ (j + 1))) * e - ζ ^ (n + 1) * ih

lemma rk_a_N {a : ℤ → F} (ha0 : a 0 = 1) (ha : ∀ m, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) :
    a N * 2 = -1 := by
  have h := rk_a_nat ha0 ha N
  have hp : ∏ j ∈ range N, (1 + ζ ^ (j + 1)) = 2 := by
    rw [← rk_prod_one_add_zeta hζ hN]
    obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hN.pos; omega⟩
    rw [hM, prod_range_succ, prod_range_succ', ← hM, hζ.pow_eq_one, pow_zero, mul_comm]
  have hz : ∏ j ∈ range N, ζ ^ (j + 1) = 1 := by
    rw [prod_pow_eq_pow_sum]
    obtain ⟨t, ht⟩ := hN
    have hg := sum_range_id_mul_two N
    have hs : ∑ i ∈ range N, (i + 1) = N * (t + 1) := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
      have : (∑ i ∈ range N, i) * 2 = N * (2 * t) := by rw [hg]; congr 1; omega
      nlinarith
    rw [hs, pow_mul, hζ.pow_eq_one, one_pow]
  rw [hp, hz, hN.neg_one_pow, mul_one] at h
  exact h

include h2 in
/-- **Lemma P183 (b)**, first part: `a_{m+N} = −a_m/2` for all integers `m`. -/
lemma rk_P183b_a {a : ℤ → F} (ha0 : a 0 = 1)
    (ha : ∀ m, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) (m : ℤ) : a (m + N) * 2 = -a m := by
  have hz := rk_zeta_ne hζ hN
  induction m using Int.induction_on with
  | zero => rw [zero_add, ha0]; exact rk_a_N hζ hN ha0 ha
  | succ i ih =>
    have e1 := ha (i + 1 + N)
    have e2 := ha (i + 1)
    have hne := rk_one_add_zeta_ne hζ hN h2 (i + 1)
    rw [rk_zeta_zpow_add hζ hN, show (i : ℤ) + 1 + N - 1 = i + N by ring] at e1
    rw [show (i : ℤ) + 1 - 1 = i by ring] at e2
    refine mul_right_cancel₀ hne ?_
    linear_combination 2 * e1 + e2 - ζ ^ ((i : ℤ) + 1) * ih
  | pred i ih =>
    have e1 := ha (-i + N)
    have e2 := ha (-i)
    have hne : ζ ^ (-(i : ℤ)) ≠ 0 := zpow_ne_zero _ hz
    rw [show -(i : ℤ) + N = -i + N by rfl, rk_zeta_zpow_add hζ hN,
      show -(i : ℤ) + N - 1 = -i - 1 + N by ring] at e1
    refine mul_right_cancel₀ hne ?_
    linear_combination 2 * e1 + e2 - (1 + ζ ^ (-(i : ℤ))) * ih

lemma rk_cz_add_N (k n : ℤ) : rk_cz ζ k (n + N) = -rk_cz ζ k n := by
  have hz := rk_zeta_ne hζ hN
  rw [rk_cz, rk_cz, rk_zeta_zpow_add hζ hN, zpow_add₀ (by norm_num : (-1 : F) ≠ 0),
    zpow_natCast, hN.neg_one_pow,
    show (n + N) ^ 2 + k * (n + N) = (n ^ 2 + k * n) + N * (2 * n + N + k) by ring,
    zpow_add₀ hz, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]
  ring

/-- `V_e° = 1 + Σ_{r=1}^{N} c_r(e)`. -/
noncomputable def rk_Vo (ζ : F) (N : ℕ) (k : ℤ) : F := 1 + ∑ r ∈ range N, rk_cz ζ k (r + 1)

omit hζ hN in
lemma rk_V_nat {k : ℤ} {V : ℤ → F} (hV0 : V 0 = 1) (hV : ∀ m, V m - V (m - 1) = 2 * rk_cz ζ k m)
    (n : ℕ) : V n = 1 + 2 * ∑ r ∈ range n, rk_cz ζ k (r + 1) := by
  induction n with
  | zero => simp [hV0]
  | succ n ih =>
    have e := hV ((n + 1 : ℕ) : ℤ)
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih] at e
    rw [sum_range_succ]
    push_cast at e ⊢
    linear_combination e

/-- **Lemma P183 (b)**, second part: `V^{(m+N)} + V^{(m)} = 2V_e°` for all integers `m`. -/
lemma rk_P183b_V {k : ℤ} {V : ℤ → F} (hV0 : V 0 = 1)
    (hV : ∀ m, V m - V (m - 1) = 2 * rk_cz ζ k m) (m : ℤ) :
    V (m + N) + V m = 2 * rk_Vo ζ N k := by
  induction m using Int.induction_on with
  | zero =>
    rw [zero_add, hV0, rk_V_nat hV0 hV, rk_Vo]; ring
  | succ i ih =>
    have e1 := hV (i + 1 + N)
    have e2 := hV (i + 1)
    have hc := rk_cz_add_N hζ hN k (i + 1)
    rw [show (i : ℤ) + 1 + N - 1 = i + N by ring, show (i : ℤ) + 1 + N = i + 1 + N by rfl,
      hc] at e1
    rw [show (i : ℤ) + 1 - 1 = i by ring] at e2
    linear_combination ih + e1 + e2
  | pred i ih =>
    have e1 := hV (-i + N)
    have e2 := hV (-i)
    have hc := rk_cz_add_N hζ hN k (-i)
    rw [show -(i : ℤ) + N - 1 = -i - 1 + N by ring, hc] at e1
    linear_combination ih - e1 - e2

include h2 in
/-- `(−ζ; ζ)_{N−1} = Π_{j<N−1}(1 + ζ^{j+1}) = 1`. -/
lemma rk_poch_zeta_N : ∏ j ∈ range (N - 1), (1 + ζ ^ (j + 1)) = 1 := by
  have h := rk_prod_one_add_zeta hζ hN
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hN.pos; omega⟩
  rw [hM, prod_range_succ'] at h
  simp only [pow_zero, one_add_one_eq_two] at h
  rw [hM, Nat.add_sub_cancel]
  exact mul_right_cancel₀ h2 (by rw [h, one_mul])

include h2 in
/-- **Lemma P183 (b)**, the reflection: `V_e° + V_{−e}° = 1`. -/
lemma rk_P183b_sum {k : ℤ} {V W : ℤ → F} (hV0 : V 0 = 1)
    (hV : ∀ m, V m - V (m - 1) = 2 * rk_cz ζ k m) (hW0 : W 0 = 1)
    (hW : ∀ m, W m - W (m - 1) = 2 * rk_cz ζ (1 - k) m) :
    rk_Vo ζ N k + rk_Vo ζ N (1 - k) = 1 := by
  have hz := rk_zeta_ne hζ hN
  have hq1 := rk_one_add_zeta_ne hζ hN h2
  have hA0 := rk_P183a_V hz hq1 k hV0 hV hW0 hW 0
  have hAN := rk_P183a_V hz hq1 k hV0 hV hW0 hW N
  have s1 := rk_P183b_V hζ hN hV0 hV (-1 - N)
  have s2 := rk_P183b_V hζ hN hW0 hW 0
  rw [show -1 - (N : ℤ) + N = -1 by ring] at s1
  simp only [Nat.cast_zero, sub_zero, hW0] at hA0
  rw [zero_add, hW0] at s2
  rw [hA0, hAN] at s1
  refine mul_left_cancel₀ h2 ?_
  linear_combination -(s1 + s2)

end Odd

/-! ## Roots of even order -/

/-- **Lemma P183 (c)**, first part: at a primitive root of even order `2M`, the continuation of
`a_m` to negative `m` by `a_{m−1}ζ^m = −a_m(1 + ζ^m)` vanishes for `m < −M`. -/
lemma rk_P183c_a {ζ : F} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {a : ℤ → F}
    (ha : ∀ m ≤ 0, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) (m : ℤ) (hm : m < -M) : a m = 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hζM : ζ ^ M = -1 := by
    have := hζ.pow_of_dvd (by omega : M ≠ 0) (dvd_mul_left M 2)
    rw [Nat.mul_div_cancel _ hM] at this
    exact this.eq_neg_one_of_two_right
  have base : a (-M - 1) = 0 := by
    have e := ha (-M) (by omega)
    rw [zpow_neg, zpow_natCast, hζM] at e
    have : (-1 : F)⁻¹ ≠ 0 := by norm_num
    norm_num at e
    exact e.symm
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = -M - 1 - t := ⟨(-M - 1 - m).toNat, by omega⟩
  induction t with
  | zero => simpa using base
  | succ t ih =>
    have e := ha (-M - 1 - t) (by omega)
    rw [ih (by omega), zero_mul, eq_comm, neg_mul, neg_eq_zero, mul_eq_zero] at e
    rcases e with e | e
    · rw [show (-(M : ℤ) - 1 - ((t + 1 : ℕ) : ℤ)) = -M - 1 - t - 1 by push_cast; ring]; exact e
    · exact absurd e (zpow_ne_zero _ hz)

/-- **Lemma P183** (v187), parts (a) and (b), and the first statement of (c): continue `a_m`
and `V_e^{(m)}` to all integers `m` by `a_m(1 + q^m) = −a_{m−1}q^m` and
`V_e^{(m)} − V_e^{(m−1)} = 2c_m(e)`, `c_n(e) = (−1)^n q^{n² + (e+1)n/2}/(1 + q^n)`.
(a) For `i ≥ 0`: `a_{−1−i} = −2(−1)^i(−q)_i` and `V_e^{(−1−i)} = 1 − V_{−e}^{(i)}`.
(b) At a primitive root `ζ` of odd order `N`: `a_{m+N} = −a_m/2` and
`V_e^{(m+N)} − V_e° = −(V_e^{(m)} − V_e°)` for all integers `m`, `(−ζ; ζ)_{N−1} = 1` and
`V_e° + V_{−e}° = 1`. (c) At a primitive root of even order `N = 2M`: `a_m = 0` for `m < −M`.

Scope: over any field `F`; the sequences are any `a, V, W : ℤ → F` satisfying the recurrences
with `a₀ = V₀ = W₀ = 1` (`W` is `V_{−e}`); `e = 2k − 1` and `−e = 2(1 − k) − 1`;
`V_e° = 1 + Σ_{r=1}^{N} c_r(e)`. In (a), `q ≠ 0` and `1 + q^m ≠ 0` for all integers `m`;
in (b), `2 ≠ 0` in `F`; in (c), only the downward recurrence (`m ≤ 0`) is assumed. The parts
are labelled as in the proof. The rest of (c), `|(−ζ; ζ)_{M−1}|² = M` and the value
`M^{1/2}e(−(M−1)/8)` at `ζ = e(−1/N)`, is not formalised.

[formalises: v187 Lemma P183 (a and b, first claim of c)] -/
theorem lemmaP183_ab :
    (∀ {q : F}, q ≠ 0 → (∀ m : ℤ, 1 + q ^ m ≠ 0) → ∀ (k : ℤ) {a V W : ℤ → F}, a 0 = 1 →
      (∀ m ≤ 0, a m * (1 + q ^ m) = -a (m - 1) * q ^ m) → V 0 = 1 →
      (∀ m, V m - V (m - 1) = 2 * rk_cz q k m) → W 0 = 1 →
      (∀ m, W m - W (m - 1) = 2 * rk_cz q (1 - k) m) → ∀ i : ℕ,
      a (-1 - i) = -2 * (-1) ^ i * ∏ j ∈ range i, (1 + q ^ (j + 1)) ∧ V (-1 - i) = 1 - W i) ∧
    (∀ {ζ : F} {N : ℕ}, IsPrimitiveRoot ζ N → Odd N → (2 : F) ≠ 0 → ∀ (k : ℤ) {a V W : ℤ → F},
      a 0 = 1 → (∀ m, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) → V 0 = 1 →
      (∀ m, V m - V (m - 1) = 2 * rk_cz ζ k m) → W 0 = 1 →
      (∀ m, W m - W (m - 1) = 2 * rk_cz ζ (1 - k) m) →
      (∀ m : ℤ, a (m + N) = -a m / 2) ∧
      (∀ m : ℤ, V (m + N) - rk_Vo ζ N k = -(V m - rk_Vo ζ N k)) ∧
      ∏ j ∈ range (N - 1), (1 + ζ ^ (j + 1)) = 1 ∧ rk_Vo ζ N k + rk_Vo ζ N (1 - k) = 1) ∧
    (∀ {ζ : F} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M → ∀ {a : ℤ → F},
      (∀ m ≤ 0, a m * (1 + ζ ^ m) = -a (m - 1) * ζ ^ m) → ∀ m : ℤ, m < -M → a m = 0) := by
  refine ⟨fun hq hq1 k _ _ _ ha0 ha hV0 hV hW0 hW i ↦
    rk_P183a hq hq1 k ha0 ha hV0 hV hW0 hW i, ?_, fun hζ hM _ ha m hm ↦ rk_P183c_a hζ hM ha m hm⟩
  intro ζ N hζ hN h2 k a V W ha0 ha hV0 hV hW0 hW
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, rk_poch_zeta_N hζ hN h2,
    rk_P183b_sum hζ hN h2 hV0 hV hW0 hW⟩
  · have := rk_P183b_a hζ hN h2 ha0 ha m
    field_simp
    linear_combination this
  · have := rk_P183b_V hζ hN hV0 hV m
    linear_combination this

end MockTheta.RK
