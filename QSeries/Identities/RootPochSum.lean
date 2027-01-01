module

public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Sums of `q`-Pochhammer symbols at a root of unity

Over a field `F`, at a primitive `N`-th root of unity `ζ`:

* `RootPochSum.sum_poch_eq`: `Σ_{n<N} (x; ζ)_n = Σ_{k<N} ζ^{−k}(ζ; ζ)_{N−1−k}·x^k` for every `x`.
  Both sides are polynomials in `x` of degree `< N` with `F(x) = 1 + (1 − x)F(ζx)` at the `N`
  points `x = ζ^{−j}`, so they agree there (induction on `j`) and are equal.
* `RootPochSum.sum_neg_poch_eq`: for `N = 2M`, `Σ_{i<M} (−ζ; ζ)_i = −Σ_{n<2M} (−1)^n(ζ; ζ)_n`
  (the case `x = −ζ`, with `(−ζ; ζ)_i = 0` for `i ≥ M`).
* `RootPochSum.sigma_trunc_eq`: `1 + Σ_{n<K} (−1)^n q^{n+1}(q; q)_n =
  2Σ_{n<K} (−1)^n(q; q)_n + (−1)^K(q; q)_K` in any commutative ring (summation by parts).
* `RootPochSum.two_sum_neg_poch_eq_neg_sigma`: hence `2Σ_{i<M} (−ζ; ζ)_i = −σ^{(2M)}(ζ)` with
  Cohen's `σ^{(K)}(q) = 1 + Σ_{n<K} (−1)^n q^{n+1}(q; q)_n`.
-/

@[expose] public section

open Finset Polynomial
open scoped QTheory

namespace QSeries.Identities.RootPochSum

variable {F : Type*} [Field F]

/-- `(x; q)_{n+1} = (1 − x)(qx; q)_n`. -/
lemma poch_succ_left (x q : F) (n : ℕ) : (x; q)_(n + 1) = (1 - x) * (q * x; q)_n := by
  unfold qPochhammer
  rw [prod_range_succ']
  simp only [pow_zero, mul_one, pow_succ]
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

/-- `Σ_{n<N} (x; q)_n` as a polynomial in `x`. -/
noncomputable def polyP (q : F) (N : ℕ) : F[X] :=
  ∑ n ∈ range N, ∏ i ∈ range n, (1 - C (q ^ i) * X)

/-- `Σ_{k<N} q^{−k}(q; q)_{N−1−k} X^k`. -/
noncomputable def polyQ (q : F) (N : ℕ) : F[X] :=
  ∑ k ∈ range N, C (q⁻¹ ^ k * (q; q)_(N - 1 - k)) * X ^ k

lemma eval_polyP (q x : F) (N : ℕ) : (polyP q N).eval x = ∑ n ∈ range N, (x; q)_n := by
  unfold polyP qPochhammer
  rw [eval_finsetSum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [eval_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

lemma eval_polyQ (q x : F) (N : ℕ) :
    (polyQ q N).eval x = ∑ k ∈ range N, q⁻¹ ^ k * (q; q)_(N - 1 - k) * x ^ k := by
  unfold polyQ
  rw [eval_finsetSum]
  simp

lemma natDegree_polyP_lt (q : F) {N : ℕ} (hN : 0 < N) : (polyP q N).natDegree < N := by
  have h : (polyP q N).natDegree ≤ N - 1 := by
    unfold polyP
    refine natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    have hn' := mem_range.1 hn
    refine (natDegree_prod_le _ _).trans ?_
    refine (sum_le_sum fun i _ ↦ (?_ : (1 - C (q ^ i) * X).natDegree ≤ 1)).trans ?_
    · refine (natDegree_sub_le _ _).trans ?_
      simp only [natDegree_one, zero_le, max_le_iff, true_and]
      simpa using natDegree_C_mul_X_pow_le (q ^ i) 1
    · simp; omega
  omega

lemma natDegree_polyQ_lt (q : F) {N : ℕ} (hN : 0 < N) : (polyQ q N).natDegree < N := by
  have h : (polyQ q N).natDegree ≤ N - 1 := by
    unfold polyQ
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' := mem_range.1 hk
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  omega

/-- The functional equation of `Σ_{n<N} (x; q)_n` where `(x; q)_N = 0`. -/
lemma sumP_rec (q x : F) (N : ℕ) (hx : (x; q)_N = 0) :
    ∑ n ∈ range N, (x; q)_n = 1 + (1 - x) * ∑ n ∈ range N, (q * x; q)_n := by
  rw [mul_sum]
  simp_rw [← poch_succ_left]
  have := sum_range_succ' (fun n ↦ (x; q)_n) N
  rw [sum_range_succ, hx, add_zero] at this
  rw [this]
  simp [qPochhammer, add_comm]

/-- The functional equation of `Σ_{k<N} q^{−k}(q; q)_{N−1−k}x^k` where `q^N = x^N = 1`. -/
lemma sumQ_rec {q : F} (hq0 : q ≠ 0) (x : F) {N : ℕ} (hN : 0 < N) (hqN : q ^ N = 1)
    (hxN : x ^ N = 1) :
    ∑ k ∈ range N, q⁻¹ ^ k * (q; q)_(N - 1 - k) * x ^ k =
      1 + (1 - x) * ∑ k ∈ range N, q⁻¹ ^ k * (q; q)_(N - 1 - k) * (q * x) ^ k := by
  set c : ℕ → F := fun k ↦ (q; q)_(N - 1 - k) with hc
  set f : ℕ → F := fun k ↦ if k = 0 then 0 else c (k - 1) * x ^ k with hf
  have htel : ∑ k ∈ range N, (f (k + 1) - f k) = f N - f 0 := sum_range_sub f N
  have hfN : f N = 1 := by
    rw [hf]; simp only [show N ≠ 0 by omega, ite_false]
    rw [hc]; simp only [show N - 1 - (N - 1) = 0 by omega, qPochhammer, range_zero, prod_empty,
      one_mul, hxN]
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hfN, hf0, sub_zero] at htel
  have hterm : ∀ k ∈ range N, q⁻¹ ^ k * c k * x ^ k -
      (1 - x) * (q⁻¹ ^ k * c k * (q * x) ^ k) = f (k + 1) - f k := by
    intro k hk
    have hk' := mem_range.1 hk
    have e1 : q⁻¹ ^ k * (q * x) ^ k = x ^ k := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, one_mul]
    have e2 : f (k + 1) = c k * x ^ (k + 1) := by simp [hf]
    rw [e2]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp [hf]; ring
    · have e3 : f k = c (k - 1) * x ^ k := by simp [hf, show k ≠ 0 by omega]
      rw [e3]
      have e4 : c (k - 1) = c k * (1 - q⁻¹ ^ k) := by
        rw [hc]
        simp only
        rw [show N - 1 - (k - 1) = (N - 1 - k) + 1 by omega, qPochhammer, prod_range_succ,
          ← qPochhammer]
        congr 1
        have : q ^ (N - 1 - k) * q = q⁻¹ ^ k * q ^ N := by
          rw [← pow_succ, show N - 1 - k + 1 = N - k by omega]
          rw [show q ^ N = q ^ (N - k) * q ^ k by rw [← pow_add]; congr 1; omega]
          rw [← mul_assoc, mul_comm (q⁻¹ ^ k), mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0,
            one_pow, mul_one]
        rw [mul_comm q, this, hqN, mul_one]
      calc q⁻¹ ^ k * c k * x ^ k - (1 - x) * (q⁻¹ ^ k * c k * (q * x) ^ k)
          = q⁻¹ ^ k * c k * x ^ k - (1 - x) * (c k * (q⁻¹ ^ k * (q * x) ^ k)) := by ring
        _ = c k * x ^ (k + 1) - c (k - 1) * x ^ k := by rw [e1, e4]; ring
  have := sum_congr rfl hterm
  rw [sum_sub_distrib, htel, ← mul_sum] at this
  simp only [hc] at this
  linear_combination this

/-- At a primitive `N`-th root of unity:
`Σ_{n<N} (x; ζ)_n = Σ_{k<N} ζ^{−k}(ζ; ζ)_{N−1−k}·x^k` for every `x`. -/
theorem sum_poch_eq {ζ : F} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (x : F) :
    ∑ n ∈ range N, (x; ζ)_n = ∑ k ∈ range N, ζ⁻¹ ^ k * (ζ; ζ)_(N - 1 - k) * x ^ k := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hi : IsPrimitiveRoot ζ⁻¹ N := hζ.inv
  -- agreement at the points ζ^{−j}
  have hpt : ∀ j < N, ∑ n ∈ range N, (ζ⁻¹ ^ j; ζ)_n =
      ∑ k ∈ range N, ζ⁻¹ ^ k * (ζ; ζ)_(N - 1 - k) * (ζ⁻¹ ^ j) ^ k := by
    intro j hj
    induction j with
    | zero =>
      have h0 : ((1 : F); ζ)_N = 0 := by
        unfold qPochhammer
        exact prod_eq_zero (mem_range.2 hN) (by simp)
      rw [pow_zero, sumP_rec ζ 1 N h0, sumQ_rec hζ0 1 hN hζ.pow_eq_one (one_pow N)]
      simp
    | succ j ih =>
      have ih := ih (by omega)
      set x := ζ⁻¹ ^ (j + 1) with hx
      have hzx : ζ * x = ζ⁻¹ ^ j := by
        rw [hx, pow_succ, ← mul_assoc, mul_comm ζ, mul_assoc, mul_inv_cancel₀ hζ0, mul_one]
      have hxN : x ^ N = 1 := by
        rw [hx, ← pow_mul, mul_comm, pow_mul, hi.pow_eq_one, one_pow]
      have hp0 : (x; ζ)_N = 0 := by
        unfold qPochhammer
        refine prod_eq_zero (i := j + 1) (mem_range.2 hj) ?_
        rw [hx, ← mul_pow, inv_mul_cancel₀ hζ0, one_pow, sub_self]
      rw [sumP_rec ζ x N hp0, sumQ_rec hζ0 x hN hζ.pow_eq_one hxN, hzx, ih]
  -- polynomial identity
  have hpoly : polyP ζ N = polyQ ζ N := by
    classical
    set s : Finset F := (range N).image fun j ↦ ζ⁻¹ ^ j with hs
    have hcard : s.card = N := by
      rw [hs, card_image_of_injOn, card_range]
      intro a ha b hb hab
      exact hi.pow_inj (mem_range.1 ha) (mem_range.1 hb) hab
    refine eq_of_degree_sub_lt_of_eval_finset_eq s ?_ ?_
    · rw [hcard]
      refine (degree_sub_le _ _).trans_lt ?_
      refine max_lt ?_ ?_
      · exact (degree_le_natDegree).trans_lt (by exact_mod_cast natDegree_polyP_lt ζ hN)
      · exact (degree_le_natDegree).trans_lt (by exact_mod_cast natDegree_polyQ_lt ζ hN)
    · intro y hy
      rw [hs, mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [eval_polyP, eval_polyQ]
      exact hpt j (mem_range.1 hj)
  have := congrArg (eval x) hpoly
  rwa [eval_polyP, eval_polyQ] at this

/-- `ζ^M = −1` at a primitive `2M`-th root of unity. -/
lemma pow_half_eq_neg_one {ζ : F} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ζ ^ M = -1 := by
  have h1 : (ζ ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, hζ.pow_eq_one]
  have h2 : ζ ^ M ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have : (ζ ^ M - 1) * (ζ ^ M + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) h2
  · linear_combination h

/-- At a primitive `2M`-th root of unity: `Σ_{i<M} (−ζ; ζ)_i = −Σ_{n<2M} (−1)^n(ζ; ζ)_n`. -/
theorem sum_neg_poch_eq {ζ : F} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ∑ i ∈ range M, (-ζ; ζ)_i = -∑ n ∈ range (2 * M), (-1) ^ n * (ζ; ζ)_n := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hhalf := pow_half_eq_neg_one hζ hM
  have h := sum_poch_eq hζ (by omega) (-ζ)
  -- the left side: terms with `i ≥ M` vanish
  have hL : ∑ n ∈ range (2 * M), (-ζ; ζ)_n = ∑ i ∈ range M, (-ζ; ζ)_i := by
    rw [show 2 * M = M + M by ring, sum_range_add]
    have : ∑ x ∈ range M, (-ζ; ζ)_(M + x) = 0 := by
      refine sum_eq_zero fun i _ ↦ ?_
      unfold qPochhammer
      refine prod_eq_zero (i := M - 1) (mem_range.2 (by omega)) ?_
      rw [neg_mul, ← pow_succ', show M - 1 + 1 = M by omega, hhalf]
      ring
    rw [this, add_zero]
  -- the right side: reflection
  have hR : ∑ k ∈ range (2 * M), ζ⁻¹ ^ k * (ζ; ζ)_(2 * M - 1 - k) * (-ζ) ^ k =
      -∑ n ∈ range (2 * M), (-1) ^ n * (ζ; ζ)_n := by
    have e : ∀ k, ζ⁻¹ ^ k * (ζ; ζ)_(2 * M - 1 - k) * (-ζ) ^ k =
        (-1) ^ k * (ζ; ζ)_(2 * M - 1 - k) := fun k ↦ by
      rw [neg_pow, show ζ⁻¹ ^ k * (ζ; ζ)_(2 * M - 1 - k) * ((-1) ^ k * ζ ^ k) =
        (-1) ^ k * (ζ; ζ)_(2 * M - 1 - k) * (ζ⁻¹ ^ k * ζ ^ k) by ring, ← mul_pow,
        inv_mul_cancel₀ hζ0, one_pow, mul_one]
    simp_rw [e]
    rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn' := mem_range.1 hn
    rw [show 2 * M - 1 - (2 * M - 1 - n) = n by omega]
    have : (-1 : F) ^ (2 * M - 1 - n) = -(-1) ^ n := by
      have h2 : (-1 : F) ^ (2 * M - 1 - n) * (-1) ^ n = -1 := by
        rw [← pow_add, show 2 * M - 1 - n + n = 2 * M - 1 by omega]
        rw [show 2 * M - 1 = 2 * (M - 1) + 1 by omega, pow_succ, pow_mul]
        simp
      have h3 : (-1 : F) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      linear_combination (-1) ^ n * h2 - (-1) ^ (2 * M - 1 - n) * h3
    rw [this]; ring
  rw [← hL, h, hR]

/-- Summation by parts in any commutative ring:
`1 + Σ_{n<K} (−1)^n q^{n+1}(q; q)_n = 2Σ_{n<K} (−1)^n(q; q)_n + (−1)^K(q; q)_K`. -/
theorem sigma_trunc_eq {R : Type*} [CommRing R] (q : R) (K : ℕ) :
    1 + ∑ n ∈ range K, (-1) ^ n * q ^ (n + 1) * (q; q)_n =
      2 * ∑ n ∈ range K, (-1) ^ n * (q; q)_n + (-1) ^ K * (q; q)_K := by
  induction K with
  | zero => simp [qPochhammer]
  | succ K ih =>
    rw [sum_range_succ, sum_range_succ, ← add_assoc, ih]
    have : (q; q)_(K + 1) = (q; q)_K * (1 - q * q ^ K) := by
      unfold qPochhammer; rw [prod_range_succ]
    rw [this, pow_succ, ← pow_succ']
    ring

/-- At a primitive `2M`-th root of unity: `2Σ_{i<M} (−ζ; ζ)_i = −σ^{(2M)}(ζ)`, where
`σ^{(K)}(q) = 1 + Σ_{n<K} (−1)^n q^{n+1}(q; q)_n` (Cohen's `σ`, truncated; at `ζ` the terms with
`n ≥ 2M` vanish). -/
theorem two_sum_neg_poch_eq_neg_sigma {ζ : F} {M : ℕ} (hζ : IsPrimitiveRoot ζ (2 * M))
    (hM : 0 < M) :
    2 * ∑ i ∈ range M, (-ζ; ζ)_i =
      -(1 + ∑ n ∈ range (2 * M), (-1) ^ n * ζ ^ (n + 1) * (ζ; ζ)_n) := by
  have h0 : (ζ; ζ)_(2 * M) = 0 := by
    unfold qPochhammer
    refine prod_eq_zero (i := 2 * M - 1) (mem_range.2 (by omega)) ?_
    rw [← pow_succ', show 2 * M - 1 + 1 = 2 * M by omega, hζ.pow_eq_one, sub_self]
  rw [sigma_trunc_eq, h0, mul_zero, add_zero, sum_neg_poch_eq hζ hM]
  ring

end QSeries.Identities.RootPochSum
