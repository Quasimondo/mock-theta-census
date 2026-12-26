module

public import MockTheta.N77D9Delta
public import MockTheta.N55DP196
import Mathlib.Tactic

/-!
# v277 Lemma P378: Cohen's `σ` at a root of even order splits at its middle

For a primitive root `ζ` of even order `N = 2M`, with `S = Σ_{m<M}(−1)^m(ζ; ζ)_m`,
`B = Σ_{i<M}(−1)^i(−ζ; ζ)_i`, `A = Σ_{i<M}(−ζ; ζ)_i`, `R = Σ_{k<M} a_k(ζ)`,
`a_k(q) = (−1)^k q^{k(k+1)/2}/(−q; q)_k` (`N55.n55d_am`), and Cohen's terminating sum
`σ(ζ) = 1 + Σ_{n<N}(−1)^n ζ^{n+1}(ζ; ζ)_n` (`N6.n6_sigM ζ N`):

* (a) `σ(ζ) = 2Σ_{n<N}(−1)^n(ζ; ζ)_n`;
* (b) `σ(ζ) = 2S + 2(−1)^M(ζ; ζ)_M·B`;
* (c) `(ζ; ζ)_M = 2(ζ; ζ)_{M−1}`, `(ζ; ζ)_{M−1−k} = (ζ; ζ)_{M−1}ζ^{k(k+1)/2}/(−ζ; ζ)_k` for
  `k < M`, and `S = Σ_{m<M−K}(−1)^m(ζ; ζ)_m + (−1)^{M−1}(ζ; ζ)_{M−1}Σ_{k<K} a_k(ζ)` for `K ≤ M`;
* (d) at `ζ = e(−1/N)`: `(ζ; ζ)_{M−1} = M^{1/2}e((M − 1)/8)`;
* (e) `σ(ζ) = −2A` and `A = (−1)^M ζ^{−M(M+1)/2}(−ζ; ζ)_{M−1}(2B − R)`.
-/

@[expose] public section

open Finset Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N6 MockTheta.N55 MockTheta.RK QSeries.Identities.RootPochSum

variable {ζ : ℂ} {M : ℕ}

lemma n77_n9_half (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) : ζ ^ M = -1 :=
  pow_half_eq_neg_one hζ hM

lemma n77_n9_ne_zero (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) : ζ ≠ 0 :=
  hζ.ne_zero (by omega)

/-- `(ζ; ζ)_N = 0`. -/
lemma n77_n9_poch_top (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (ζ; ζ)_(2 * M) = 0 := by
  unfold qPochhammer
  refine prod_eq_zero (i := 2 * M - 1) (mem_range.2 (by omega)) ?_
  rw [← pow_succ', show 2 * M - 1 + 1 = 2 * M by omega, hζ.pow_eq_one, sub_self]

/-- **Lemma P378 (a)**: `σ(ζ) = 2Σ_{n<N}(−1)^n(ζ; ζ)_n`. -/
theorem n77_n9_P378a (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n6_sigM ζ (2 * M) = 2 * ∑ n ∈ range (2 * M), (-1) ^ n * (ζ; ζ)_n := by
  rw [n6_sigM, sigma_trunc_eq, n77_n9_poch_top hζ hM, mul_zero, add_zero]

/-- `(ζ; ζ)_{M+i} = (ζ; ζ)_M·(−ζ; ζ)_i`. -/
lemma n77_n9_poch_add (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (i : ℕ) :
    (ζ; ζ)_(M + i) = (ζ; ζ)_M * (-ζ; ζ)_i := by
  rw [qPochhammer_add', mul_comm ζ, n77_n9_half hζ hM, neg_one_mul]

/-- **Lemma P378 (b)**: `σ(ζ) = 2S + 2(−1)^M(ζ; ζ)_M·B`. -/
theorem n77_n9_P378b (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n6_sigM ζ (2 * M) = 2 * ∑ m ∈ range M, (-1) ^ m * (ζ; ζ)_m +
      2 * (-1) ^ M * (ζ; ζ)_M * ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i := by
  rw [n77_n9_P378a hζ hM, two_mul M, sum_range_add, mul_add, mul_sum, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [n77_n9_poch_add hζ hM, pow_add]
  ring

/-- `(−ζ; ζ)_k = Π_{j<k}(1 + ζ^{j+1})`. -/
lemma n77_n9_P_eq (ζ : ℂ) (k : ℕ) : (-ζ; ζ)_k = ∏ j ∈ range k, (1 + ζ ^ (j + 1)) := by
  unfold qPochhammer
  exact prod_congr rfl fun j _ ↦ by ring

/-- `(−ζ; ζ)_k ≠ 0` for `k < M`. -/
lemma n77_n9_P_ne (hζ : IsPrimitiveRoot ζ (2 * M)) {k : ℕ} (hk : k < M) : (-ζ; ζ)_k ≠ 0 := by
  rw [n77_n9_P_eq]
  refine prod_ne_zero_iff.2 fun j hj ↦ ?_
  have hj' := mem_range.1 hj
  intro h
  have h1 : ζ ^ (2 * (j + 1)) = 1 := by
    rw [pow_mul', show ζ ^ (j + 1) = -1 by linear_combination h]; norm_num
  have h2 := (hζ.pow_eq_one_iff_dvd _).1 h1
  have := Nat.le_of_dvd (by omega) h2
  omega

lemma n77_n9_tri (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  rw [show (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ two_pos]

/-- `(ζ; ζ)_{M−1}·ζ^{k(k+1)/2} = (ζ; ζ)_{M−1−k}·(−ζ; ζ)_k` for `k < M`. -/
lemma n77_n9_reflect (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k : ℕ} (hk : k < M) :
    (ζ; ζ)_(M - 1) * ζ ^ (k * (k + 1) / 2) = (ζ; ζ)_(M - 1 - k) * (-ζ; ζ)_k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have hs : (ζ; ζ)_(M - 1 - k) = (ζ; ζ)_(M - 1 - (k + 1)) * (1 - ζ ^ (M - 1 - k)) := by
      rw [show M - 1 - k = (M - 1 - (k + 1)) + 1 by omega, qPochhammer_succ', ← pow_succ',
        show M - 1 - (k + 1) + 1 = M - 1 - k by omega]
    have hz : ζ ^ (M - 1 - k) * ζ ^ (k + 1) = -1 := by
      rw [← pow_add, show M - 1 - k + (k + 1) = M by omega, n77_n9_half hζ hM]
    rw [n77_n9_tri, pow_add, ← mul_assoc, ih, hs, qPochhammer_succ']
    linear_combination -(ζ; ζ)_(M - 1 - (k + 1)) * (-ζ; ζ)_k * hz

/-- **Lemma P378 (c)**, the identities: `(ζ; ζ)_M = 2(ζ; ζ)_{M−1}` and
`(ζ; ζ)_{M−1−k} = (ζ; ζ)_{M−1}ζ^{k(k+1)/2}/(−ζ; ζ)_k` for `k < M`, with `(−ζ; ζ)_k ≠ 0`. -/
theorem n77_n9_P378c_poch (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    (ζ; ζ)_M = 2 * (ζ; ζ)_(M - 1) ∧
    ∀ k < M, (-ζ; ζ)_k ≠ 0 ∧
      (ζ; ζ)_(M - 1 - k) = (ζ; ζ)_(M - 1) * ζ ^ (k * (k + 1) / 2) / (-ζ; ζ)_k := by
  refine ⟨?_, fun k hk ↦ ⟨n77_n9_P_ne hζ hk, ?_⟩⟩
  · conv_lhs => rw [show M = M - 1 + 1 by omega]
    rw [qPochhammer_succ', ← pow_succ', show M - 1 + 1 = M by omega, n77_n9_half hζ hM]
    ring
  · rw [n77_n9_reflect hζ hM hk, mul_div_assoc, div_self (n77_n9_P_ne hζ hk), mul_one]

/-- The term identity of (c): `(−1)^m(ζ; ζ)_m = (−1)^{M−1}(ζ; ζ)_{M−1}a_k(ζ)`, `m = M − 1 − k`. -/
lemma n77_n9_term (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {k : ℕ} (hk : k < M) :
    (-1 : ℂ) ^ (M - 1 - k) * (ζ; ζ)_(M - 1 - k) =
      (-1) ^ (M - 1) * (ζ; ζ)_(M - 1) * n55d_am ζ k := by
  rw [(n77_n9_P378c_poch hζ hM).2 k hk |>.2, n55d_am,
    show M - 1 = (M - 1 - k) + k by omega, pow_add]
  rw [show M - 1 - k + k - k = M - 1 - k by omega]
  have h2 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show M - 1 - k + k = M - 1 by omega, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -((-1 : ℂ) ^ (M - 1 - k) * (ζ; ζ)_(M - 1) * ζ ^ (k * (k + 1) / 2) *
    ((-ζ; ζ)_k)⁻¹) * h2

/-- **Lemma P378 (c)**, the splitting of `S`: for `K ≤ M`,
`S = Σ_{m<M−K}(−1)^m(ζ; ζ)_m + (−1)^{M−1}(ζ; ζ)_{M−1}Σ_{k<K} a_k(ζ)`. -/
theorem n77_n9_P378c_split (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) {K : ℕ} (hK : K ≤ M) :
    ∑ m ∈ range M, (-1) ^ m * (ζ; ζ)_m = ∑ m ∈ range (M - K), (-1) ^ m * (ζ; ζ)_m +
      (-1) ^ (M - 1) * (ζ; ζ)_(M - 1) * ∑ k ∈ range K, n55d_am ζ k := by
  set f : ℕ → ℂ := fun m ↦ (-1) ^ m * (ζ; ζ)_m with hf
  rw [show M = (M - K) + K by omega, sum_range_add, show M - K + K - K = M - K by omega]
  congr 1
  rw [mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk' := mem_range.1 hk
  rw [show M - K + (K - 1 - k) = M - 1 - k by omega, show M - K + K - 1 = M - 1 by omega]
  exact n77_n9_term hζ hM (by omega)

/-- **Lemma P378 (c)** (whole): the identities and the splitting of `S`. -/
theorem n77_n9_P378c (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((ζ; ζ)_M = 2 * (ζ; ζ)_(M - 1) ∧
      ∀ k < M, (-ζ; ζ)_k ≠ 0 ∧
        (ζ; ζ)_(M - 1 - k) = (ζ; ζ)_(M - 1) * ζ ^ (k * (k + 1) / 2) / (-ζ; ζ)_k) ∧
    ∀ K ≤ M, ∑ m ∈ range M, (-1) ^ m * (ζ; ζ)_m = ∑ m ∈ range (M - K), (-1) ^ m * (ζ; ζ)_m +
      (-1) ^ (M - 1) * (ζ; ζ)_(M - 1) * ∑ k ∈ range K, n55d_am ζ k :=
  ⟨n77_n9_P378c_poch hζ hM, fun _ hK ↦ n77_n9_P378c_split hζ hM hK⟩

/-- `ζ = e(−1/N)` is a primitive root of order `N = 2M`. -/
lemma n77_n9_prim (hM : 0 < M) : IsPrimitiveRoot (cexp (-(2 * π * I) / (2 * M))) (2 * M) := by
  have h := (Complex.isPrimitiveRoot_exp (2 * M) (by omega)).inv
  rw [← Complex.exp_neg] at h
  convert h using 2
  push_cast
  ring

/-- **Lemma P378 (d)**: at `ζ = e(−1/N)`, `(ζ; ζ)_{M−1} = M^{1/2}e((M − 1)/8)`. -/
theorem n77_n9_P378d (hM : 0 < M) :
    (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_(M - 1) =
      (√(M : ℝ) : ℂ) * cexp (2 * π * I * (((M : ℂ) - 1) / 8)) := by
  have hζ := n77_n9_prim hM
  have h := n77_n9_reflect hζ hM (k := M - 1) (by omega)
  rw [show M - 1 - (M - 1) = 0 by omega, qPochhammer_zero, one_mul, n77_n9_P_eq,
    rk_P183c_value hM] at h
  set ζ := cexp (-(2 * π * I) / (2 * M)) with hζdef
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  set T := n * (n + 1) / 2 with hT
  have hT2 : (T : ℂ) * 2 = n * (n + 1) := by
    have : T * 2 = n * (n + 1) := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
    exact_mod_cast this
  have hzT : ζ ^ T * cexp (2 * π * I * ((n : ℂ) / 4)) = 1 := by
    rw [hζdef, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have : (T : ℂ) * (-(2 * π * I) / (2 * ((n + 1 : ℕ) : ℂ))) + 2 * π * I * ((n : ℂ) / 4) = 0 := by
      have e : (T : ℂ) = n * (n + 1) / 2 := by rw [← hT2]; ring
      rw [e]; push_cast; field_simp; ring
    rw [this, Complex.exp_zero]
  have hE : cexp (2 * π * I * (-(((n + 1 : ℕ) : ℂ) - 1) / 8)) *
      cexp (2 * π * I * ((n : ℂ) / 4)) = cexp (2 * π * I * ((((n + 1 : ℕ) : ℂ) - 1) / 8)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc (ζ; ζ)_n = (ζ; ζ)_n * ζ ^ T * cexp (2 * π * I * ((n : ℂ) / 4)) := by
        rw [mul_assoc, hzT, mul_one]
    _ = _ := by rw [h, mul_assoc, hE]

/-- **Lemma P378 (e)**: `σ(ζ) = −2A`, and `A = (−1)^M ζ^{−M(M+1)/2}(−ζ; ζ)_{M−1}(2B − R)`. -/
theorem n77_n9_P378e (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    n6_sigM ζ (2 * M) = -2 * ∑ i ∈ range M, (-ζ; ζ)_i ∧
    ∑ i ∈ range M, (-ζ; ζ)_i = (-1) ^ M * ζ⁻¹ ^ (M * (M + 1) / 2) * (-ζ; ζ)_(M - 1) *
      (2 * ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i - ∑ k ∈ range M, n55d_am ζ k) := by
  have hA := n77_d9_sum_eq_neg_sigma hζ hM
  have hsA : n6_sigM ζ (2 * M) = -2 * ∑ i ∈ range M, (-ζ; ζ)_i := by rw [hA]; ring
  refine ⟨hsA, ?_⟩
  have hb := n77_n9_P378b hζ hM
  have hs := n77_n9_P378c_split hζ hM (le_refl M)
  rw [Nat.sub_self, sum_range_zero, zero_add] at hs
  rw [hs, (n77_n9_P378c_poch hζ hM).1] at hb
  have hr := n77_n9_reflect hζ hM (k := M - 1) (by omega)
  rw [show M - 1 - (M - 1) = 0 by omega, qPochhammer_zero, one_mul,
    show M - 1 + 1 = M by omega] at hr
  have hz0 := n77_n9_ne_zero hζ hM
  have hneg : (-1 : ℂ) ^ (M - 1) = -(-1) ^ M := by
    conv_rhs => rw [show M = M - 1 + 1 by omega]
    ring
  have htri : M * (M + 1) / 2 = (M - 1) * M / 2 + M := by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact n77_n9_tri n
  have hinvM : ζ⁻¹ ^ M = -1 := by rw [inv_pow, n77_n9_half hζ hM]; norm_num
  have hP : ζ⁻¹ ^ (M * (M + 1) / 2) * (-ζ; ζ)_(M - 1) = -(ζ; ζ)_(M - 1) := by
    rw [← hr, htri, pow_add, hinvM]
    have : ζ⁻¹ ^ ((M - 1) * M / 2) * ζ ^ ((M - 1) * M / 2) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hz0, one_pow]
    linear_combination (-(ζ; ζ)_(M - 1)) * this
  have hσ : ∑ i ∈ range M, (-ζ; ζ)_i = -n6_sigM ζ (2 * M) / 2 := hA
  rw [hσ, hb, hneg]
  linear_combination ((-1) ^ M * (∑ k ∈ range M, n55d_am ζ k -
    2 * ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i)) * hP

/-- **v277 Lemma P378**. For a primitive root `ζ` of even order `N = 2M`, `σ(ζ)` Cohen's
terminating sum, `S = Σ_{m<M}(−1)^m(ζ; ζ)_m`, `B = Σ_{i<M}(−1)^i(−ζ; ζ)_i`, `A = Σ_{i<M}(−ζ; ζ)_i`,
`R = Σ_{k<M} a_k(ζ)`: (a) `σ(ζ) = 2Σ_{n<N}(−1)^n(ζ; ζ)_n`; (b) `σ(ζ) = 2S + 2(−1)^M(ζ; ζ)_M B`;
(c) `(ζ; ζ)_M = 2(ζ; ζ)_{M−1}`, `(ζ; ζ)_{M−1−k} = (ζ; ζ)_{M−1}ζ^{k(k+1)/2}/(−ζ; ζ)_k` (`k < M`),
and `S = Σ_{m<M−K}(−1)^m(ζ; ζ)_m + (−1)^{M−1}(ζ; ζ)_{M−1}Σ_{k<K} a_k(ζ)` (`K ≤ M`); (d) at
`ζ = e(−1/N)`: `(ζ; ζ)_{M−1} = M^{1/2}e((M − 1)/8)`; (e) `σ(ζ) = −2A` and
`A = (−1)^M ζ^{−M(M+1)/2}(−ζ; ζ)_{M−1}(2B − R)`.

Scope: over `ℂ`; `σ(ζ) = N6.n6_sigM ζ (2M)`, `a_k = N55.n55d_am`, `ζ^{−M(M+1)/2}` as
`(ζ⁻¹)^{M(M+1)/2}`; the root `e(−1/N)` is written `exp(−2πi/(2M))`.
[formalises: v277 Lemma P378] -/
theorem n77_n9_P378 :
    (∀ {ζ : ℂ} {M : ℕ}, IsPrimitiveRoot ζ (2 * M) → 0 < M →
      n6_sigM ζ (2 * M) = 2 * ∑ n ∈ range (2 * M), (-1) ^ n * (ζ; ζ)_n ∧
      n6_sigM ζ (2 * M) = 2 * ∑ m ∈ range M, (-1) ^ m * (ζ; ζ)_m +
        2 * (-1) ^ M * (ζ; ζ)_M * ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i ∧
      ((ζ; ζ)_M = 2 * (ζ; ζ)_(M - 1) ∧
        ∀ k < M, (-ζ; ζ)_k ≠ 0 ∧
          (ζ; ζ)_(M - 1 - k) = (ζ; ζ)_(M - 1) * ζ ^ (k * (k + 1) / 2) / (-ζ; ζ)_k) ∧
      (∀ K ≤ M, ∑ m ∈ range M, (-1) ^ m * (ζ; ζ)_m = ∑ m ∈ range (M - K), (-1) ^ m * (ζ; ζ)_m +
        (-1) ^ (M - 1) * (ζ; ζ)_(M - 1) * ∑ k ∈ range K, n55d_am ζ k) ∧
      n6_sigM ζ (2 * M) = -2 * ∑ i ∈ range M, (-ζ; ζ)_i ∧
      ∑ i ∈ range M, (-ζ; ζ)_i = (-1) ^ M * ζ⁻¹ ^ (M * (M + 1) / 2) * (-ζ; ζ)_(M - 1) *
        (2 * ∑ i ∈ range M, (-1) ^ i * (-ζ; ζ)_i - ∑ k ∈ range M, n55d_am ζ k)) ∧
    ∀ {M : ℕ}, 0 < M →
      (cexp (-(2 * π * I) / (2 * M)); cexp (-(2 * π * I) / (2 * M)))_(M - 1) =
        (√(M : ℝ) : ℂ) * cexp (2 * π * I * (((M : ℂ) - 1) / 8)) :=
  ⟨fun hζ hM ↦ ⟨n77_n9_P378a hζ hM, n77_n9_P378b hζ hM, n77_n9_P378c_poch hζ hM,
    fun _ hK ↦ n77_n9_P378c_split hζ hM hK, n77_n9_P378e hζ hM⟩, fun hM ↦ n77_n9_P378d hM⟩

end MockTheta.N77
