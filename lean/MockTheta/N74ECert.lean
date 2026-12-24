module

public import MockTheta.N74EDual
public import RogersRamanujan.NumberTheory.QTheory.Pentagonal
import Mathlib.Tactic

/-!
# Common pieces of the certificates for Observations M32 and M35

The exponents `b_r(j) = jr − (5j² + 7j)/2` and the sums `Σ_{j≤J} (−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})`
of v147 §1, the partial sums of the pentagonal series, their values at `Q = 2^B` (computable),
the coefficients of `(Q)∞` below `Q^{1617}` (from the pentagonal number theorem), and the
decoding step `n74_e_decode` used for every case.
-/

@[expose] public section

open Polynomial Finset QSeries.KronInt
open scoped QTheory PowerSeries PowerSeries.DiscreteTopology

namespace MockTheta.N74

/-- `b_r(j) = jr − (5j² + 7j)/2` (truncated subtraction; nonnegative in the ranges used). -/
def n74_e_b (r j : ℕ) : ℕ := j * r - (5 * j ^ 2 + 7 * j) / 2

/-- `Σ_{j=0}^{J} (−1)ʲQ^{b_r(j)}(1 − Q^{2j+1})`. -/
noncomputable def n74_e_S (r J : ℕ) : ℤ[X] :=
  ∑ j ∈ range (J + 1), (-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1))

/-- `Σ_{|n|≤K} (−1)ⁿQ^{n(3n−1)/2}`, indexed by `i = n + K ∈ [0, 2K]`. -/
noncomputable def n74_e_pent (K : ℕ) : ℤ[X] :=
  ∑ i ∈ range (2 * K + 1), C ((((i : ℤ) - K).negOnePow : ℤˣ) : ℤ) * X ^ pentagonal ((i : ℤ) - K)

/-- `Σ_{m<k} f m` over `ℤ`. -/
def n74_e_rsumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => n74_e_rsumZ f k + f k

lemma n74_e_rsumZ_eq (f : ℕ → ℤ) (k : ℕ) : n74_e_rsumZ f k = ∑ m ∈ range k, f m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [n74_e_rsumZ, ih, sum_range_succ]

/-- `(−1)^{i−K}` computably. -/
def n74_e_sgn (K i : ℕ) : ℤ := if (i + K) % 2 = 0 then 1 else -1

lemma n74_e_negOnePow (K i : ℕ) : ((((i : ℤ) - K).negOnePow : ℤˣ) : ℤ) = n74_e_sgn K i := by
  have e : (i : ℤ) - K = ((i + K : ℕ) : ℤ) - 2 * K := by push_cast; ring
  rw [e, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one, Int.coe_negOnePow_natCast, n74_e_sgn]
  split_ifs with h
  · rw [(Nat.even_iff.2 h).neg_one_pow]
  · rw [(Nat.odd_iff.2 (by omega)).neg_one_pow]

/-- The value of `S_r(J)` at `Q = 2^B`. -/
def n74_e_Sv (B r J : ℕ) : ℤ :=
  n74_e_rsumZ (fun j ↦ (-1) ^ j * (2 ^ (B * n74_e_b r j) - 2 ^ (B * (n74_e_b r j + 2 * j + 1))))
    (J + 1)

/-- `n(3n − 1)/2` computably (Mathlib's `pentagonal` is not exposed to the kernel here). -/
def n74_e_pentN (k : ℤ) : ℕ := (k * (3 * k - 1) / 2).toNat

lemma n74_e_pentN_eq (k : ℤ) : n74_e_pentN k = pentagonal k := (pentagonal_def k).symm

/-- The value of the partial pentagonal sum at `Q = 2^B`. -/
def n74_e_pentv (B K : ℕ) : ℤ :=
  n74_e_rsumZ (fun i ↦ n74_e_sgn K i * 2 ^ (B * n74_e_pentN ((i : ℤ) - K))) (2 * K + 1)

lemma n74_e_eval_S (B r J : ℕ) : (n74_e_S r J).eval (2 ^ B) = n74_e_Sv B r J := by
  rw [n74_e_Sv, n74_e_rsumZ_eq, n74_e_S, eval_finsetSum]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [eval_mul, eval_pow, eval_neg, eval_one, eval_sub, eval_X, ← pow_mul]
  ring_nf

lemma n74_e_eval_pent (B K : ℕ) : (n74_e_pent K).eval (2 ^ B) = n74_e_pentv B K := by
  rw [n74_e_pentv, n74_e_rsumZ_eq, n74_e_pent, eval_finsetSum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, n74_e_negOnePow, ← pow_mul, n74_e_pentN_eq]

lemma n74_e_tl_S (L r J : ℕ) : tl L (n74_e_S r J) ≤ 2 * (J + 1) := by
  refine (tl_sum L _ _).trans ?_
  have : ∀ j ∈ range (J + 1), tl L ((-1) ^ j * X ^ n74_e_b r j * (1 - X ^ (2 * j + 1))) ≤ 2 :=
    fun j _ ↦ by
      have h1 : ((-1 : ℤ[X]) ^ j) = C ((-1) ^ j) := by simp
      rw [h1, mul_assoc, tl_C_mul]
      have : ((-1 : ℤ) ^ j).natAbs = 1 := by simp
      rw [this, one_mul]
      refine (tl_X_pow_mul L _ _).trans ((tl_sub L _ _).trans ?_)
      have := tl_one L
      have := tl_X_pow L (2 * j + 1)
      omega
  refine (sum_le_sum this).trans ?_
  simp [mul_comm]

lemma n74_e_tl_pent (L K : ℕ) : tl L (n74_e_pent K) ≤ 2 * K + 1 := by
  refine (tl_sum L _ _).trans ?_
  have : ∀ i ∈ range (2 * K + 1), tl L (C ((((i : ℤ) - K).negOnePow : ℤˣ) : ℤ) *
      X ^ pentagonal ((i : ℤ) - K)) ≤ 1 := fun i _ ↦ by
    rw [tl_C_mul, Int.natAbs_of_isUnit (Units.isUnit _), one_mul]
    exact tl_X_pow L _
  exact (sum_le_sum this).trans (by simp)

/-- **The decoding step.** If `yv ≡ y(2^B) mod 2^{BL}`, `P(2^B) = Pv`, the coefficient bound
`2(tl_{L'} y + tl_{L'} P) < 2^B` holds and `2^{BL'} ∣ yv − 2^{Bk}·Pv` with `L' ≤ L`, then `y` and
`Q^k·P` have the same coefficients below `L'`. -/
lemma n74_e_decode {B L L' k : ℕ} (hL : L' ≤ L) (y P : ℤ[X]) (yv : ℕ) (Pv : ℤ)
    (hy : (yv : ℤ) ≡ y.eval (2 ^ B) [ZMOD 2 ^ (B * L)]) (hP : P.eval (2 ^ B) = Pv)
    (hb : 2 * (tl L' y + tl L' P) < 2 ^ B)
    (hchk : ((yv : ℤ) - 2 ^ (B * k) * Pv) % 2 ^ (B * L') = 0) :
    ∀ i < L', y.coeff i = (X ^ k * P).coeff i := by
  intro i hi
  have hf := coeff_eq_zero_of_dvd (B := B) (L := L') (f := y - X ^ k * P) (fun j hj ↦ by
    have h1 := abs_coeff_le_tl (y - X ^ k * P) hj
    have h2 : tl L' (y - X ^ k * P) ≤ tl L' y + tl L' P :=
      (tl_sub L' _ _).trans (Nat.add_le_add le_rfl (tl_X_pow_mul L' k P))
    have h3 : (2 : ℤ) * (tl L' y + tl L' P : ℕ) < 2 ^ B := by exact_mod_cast hb
    push_cast at h3
    have h4 : ((tl L' (y - X ^ k * P) : ℕ) : ℤ) ≤ (tl L' y : ℤ) + tl L' P := by exact_mod_cast h2
    linarith) (by
    have e : (y - X ^ k * P).eval (2 ^ B) = y.eval (2 ^ B) - 2 ^ (B * k) * Pv := by
      simp [hP, pow_mul]
    rw [e]
    have h1 : y.eval (2 ^ B) ≡ yv [ZMOD 2 ^ (B * L')] :=
      (hy.symm).of_dvd (pow_dvd_pow 2 (Nat.mul_le_mul_left B hL))
    have h3 : (2 : ℤ) ^ (B * L') ∣ (yv : ℤ) - 2 ^ (B * k) * Pv := Int.dvd_of_emod_eq_zero hchk
    have h4 := dvd_add h1.symm.dvd h3
    rwa [show y.eval (2 ^ B) - yv + (yv - 2 ^ (B * k) * Pv) =
      y.eval (2 ^ B) - 2 ^ (B * k) * Pv by ring] at h4) i hi
  rw [coeff_sub, sub_eq_zero] at hf
  exact hf

/-! ### Coefficients of `(Q)∞` -/

lemma n74_e_pentagonal_ge {k : ℤ} (h : 33 ≤ |k|) : 1617 ≤ pentagonal k := by
  have h2 := two_mul_natCast_pentagonal k
  rcases le_or_gt 0 k with hk | hk
  · rw [abs_of_nonneg hk] at h
    have : (1617 : ℤ) ≤ pentagonal k := by nlinarith
    exact_mod_cast this
  · rw [abs_of_neg hk] at h
    have : (1617 : ℤ) ≤ pentagonal k := by nlinarith
    exact_mod_cast this

lemma n74_e_neg_one_pow_ps (n : ℕ) :
    ((-1 : ℤ⟦X⟧) ^ n) = PowerSeries.C ((-1 : ℤ) ^ n) := by simp

/-- Below `Q^{1617}` the coefficients of `(Q)∞` are those of `Σ_{|n|≤32} (−1)ⁿQ^{n(3n−1)/2}`. -/
lemma n74_e_coeff_euler {j : ℕ} (hj : j < 1617) :
    PowerSeries.coeff j ((PowerSeries.X; PowerSeries.X)_∞ : ℤ⟦X⟧) = (n74_e_pent 32).coeff j := by
  have h := hasSum_qPochhammerInf_self_powerSeries
  have ht := (PowerSeries.DiscreteTopology.tendsto_iff_coeff_eventually_const _ _ _).1 h j
  obtain ⟨t0, ht0⟩ := Filter.eventually_atTop.1 ht
  set s : Finset ℤ := (range (2 * 32 + 1)).image fun i : ℕ ↦ (i : ℤ) - 32
  have hs := ht0 (t0 ∪ s) subset_union_left
  rw [← hs, map_sum]
  have hz : ∀ k ∈ t0 ∪ s, k ∉ s →
      PowerSeries.coeff j (k.negOnePow • (PowerSeries.X : ℤ⟦X⟧) ^ pentagonal k) = 0 := by
    intro k _ hk
    have hk' : 33 ≤ |k| := by
      by_contra hc
      push Not at hc
      apply hk
      refine mem_image.2 ⟨(k + 32).toNat, mem_range.2 (by rw [abs_lt] at hc; omega), ?_⟩
      rw [abs_lt] at hc
      omega
    have := n74_e_pentagonal_ge hk'
    simp only [Units.smul_def, Int.coe_negOnePow, zsmul_eq_mul]
    rw [n74_e_neg_one_pow_ps, PowerSeries.coeff_C_mul_X_pow]
    exact ite_eq_right_iff.2 fun h ↦ by omega
  rw [← sum_subset subset_union_right hz, sum_image (fun a _ b _ h ↦ by
    simpa using h), n74_e_pent, finsetSum_coeff]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Units.smul_def, Int.coe_negOnePow, zsmul_eq_mul]
  rw [n74_e_neg_one_pow_ps, PowerSeries.coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have := Int.coe_negOnePow ℤ ((i : ℤ) - 32)
  simp only [Int.cast_id] at this
  push_cast
  rw [this]

/-- If `F, G` agree below `N`, so do `F·H` and `G·H`. -/
lemma n74_e_coeff_mul_congr {F G H : ℤ⟦X⟧} {N : ℕ}
    (h : ∀ j < N, PowerSeries.coeff j F = PowerSeries.coeff j G) :
    ∀ i < N, PowerSeries.coeff i (F * H) = PowerSeries.coeff i (G * H) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [h p.1 (by have := mem_antidiagonal.1 hp; omega)]

end MockTheta.N74
