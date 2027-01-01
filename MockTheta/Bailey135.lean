module

public import MockTheta.Bailey13Series
import QSeries.Identities.QGauss
import Mathlib.Tactic

/-!
# v135: the six sums of Lemma P108

In formal Laurent series `K⸨X⸩` with `r = X`, `Q = X²`: the limiting q-Gauss sum (`bp_phi11`, the
case `A → ∞` of Heine's sum) and the six sums of Lemma P108. Theorem 130 (the eight pairings with
`a_κ`, `b_κ` from Lemma P82) is in `MockTheta/Bailey135T130.lean`.
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.Bailey13

open MockTheta.V73 MockTheta.V152 MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

/-! ### The limiting q-Gauss sum -/

/-- **The limiting q-Gauss sum** (the case `A → ∞` of Heine's sum, `₁φ₁`): for a base `q` and
`v(A), v(B) ≤ 1`, `v(AB) < 1`; the general form is `QSeries.Identities.hasSum_qGauss_limit`,
`Σ_i (A; q)_i(−1)ⁱq^{i(i−1)/2}Bⁱ/((q)_i(AB; q)_i) = (B; q)∞/(AB; q)∞`. -/
theorem bp_phi11 {q : K⸨X⸩} {d : ℤ} (hB : IsBase q d) {A B : K⸨X⸩} (hA : Valued.v A ≤ 1)
    (hBv : Valued.v B ≤ 1) (hAB : Valued.v (A * B) ≤ exp (-1)) :
    HasSum (fun i ↦ (A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i / ((q; q)_i * (A * B; q)_i))
      ((B; q)_∞ / (A * B; q)_∞) :=
  QSeries.Identities.hasSum_qGauss_limit hB.v_lt_one hA hBv
    (hAB.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num))

/-! ### Lemma P108 -/

/-- `1/(Q)_m` for `m ≥ 0` and `0` for `m < 0`, `Q = X²`. -/
noncomputable def bp_ι (m : ℤ) : K⸨X⸩ :=
  if m < 0 then 0 else (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_m.toNat)⁻¹

lemma bp_ι_nat (n : ℕ) : bp_ι (n : ℤ) = (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n)⁻¹ := by
  simp [bp_ι]

lemma bp_ι_neg {m : ℤ} (hm : m < 0) : bp_ι m = (0 : K⸨X⸩) := by simp [bp_ι, hm]

/-- `Π_r = (−r; Q)∞/(Q)∞`. -/
noncomputable def bp_Pr : K⸨X⸩ :=
  (-pp; (pp : K⸨X⸩) ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞

/-- `Π_Q = (−Q; Q)∞/(Q)∞`. -/
noncomputable def bp_PQ : K⸨X⸩ :=
  (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞

/-- The q-Gauss sum in the form used for Lemma P108: base `Q = X²`, `A = −r^u Q^{k+t}`,
`B = −r^g`, `AB = Q^{2k+s+1}`. -/
lemma bp_core (k t s u g : ℕ) (hg : u + 2 * (k + t) + g = 2 * (2 * k + s + 1)) :
    HasSum (fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ n.choose 2 * pp ^ (g * n) *
      (-(pp ^ u * ((pp : K⸨X⸩) ^ 2) ^ (k + t)); (pp : K⸨X⸩) ^ 2)_n /
      (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n * (((pp : K⸨X⸩) ^ 2) ^ (2 * k + s + 1); pp ^ 2)_n))
      ((-pp ^ g; (pp : K⸨X⸩) ^ 2)_∞ / (((pp : K⸨X⸩) ^ 2) ^ (2 * k + s + 1); pp ^ 2)_∞) := by
  have hAB : -(pp ^ u * ((pp : K⸨X⸩) ^ 2) ^ (k + t)) * -pp ^ g = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + s + 1)
      := by
    rw [neg_mul_neg, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← hg]
  have hA : Valued.v (-(pp ^ u * ((pp : K⸨X⸩) ^ 2) ^ (k + t))) ≤ 1 := by
    rw [Valuation.map_neg, ← pow_mul, ← pow_add]; exact bp_v_pow_le _
  have hB : Valued.v (-(pp : K⸨X⸩) ^ g) ≤ 1 := by
    rw [Valuation.map_neg]; exact bp_v_pow_le g
  have hv : Valued.v (-(pp ^ u * ((pp : K⸨X⸩) ^ 2) ^ (k + t)) * -pp ^ g) ≤ exp (-1) := by
    rw [hAB, ← pow_mul, v_pp_pow, exp_le_exp]; push_cast; omega
  have h := bp_phi11 (K := K) bp_isBase2 hA hB hv
  rw [hAB] at h
  convert h using 1
  funext n
  rw [neg_pow (pp ^ g : K⸨X⸩), ← pow_mul, mul_comm g n]
  ring_nf
  rw [show ((-1 : K⸨X⸩)) ^ (n * 2) = 1 by rw [pow_mul']; simp, mul_one]

lemma bp_sq_choose (n k : ℕ) :
    (n + k) ^ 2 = k ^ 2 + 2 * n.choose 2 + (2 * k + 1) * n := by
  have h := bp_choose_two n
  zify
  linear_combination -h

lemma bp_D_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * (-pp; (pp : K⸨X⸩) ^ 2)_i *
    bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k)) ((pp : K⸨X⸩) ^ (k ^ 2) * bp_Pr) := by
  have hc := (bp_core (K := K) k 0 0 1 (2 * k + 1) (by ring)).mul_left
    ((pp : K⸨X⸩) ^ (k ^ 2) * (-pp; (pp : K⸨X⸩) ^ 2)_k / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * k))
  rw [← hasSum_nat_add_iff' k, sum_eq_zero fun i hi ↦ by
    rw [bp_ι_neg (by simp at hi; omega)]; ring, sub_zero]
  have h2k := bp_isBase2.poch_ne_zero (K := K) (2 * k)
  convert hc using 1
  · funext n
    have hn := bp_isBase2.poch_ne_zero (K := K) n
    have hn2 := bp_isBase2.poch_ne_zero (K := K) (n + 2 * k)
    rw [show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k = ((n + 2 * k : ℕ) : ℤ) by push_cast; ring, bp_ι_nat, bp_ι_nat,
      qPochhammer_add (n := n) (k := k)]
    rw [qPochhammer_add (n := n) (k := 2 * k)] at hn2 ⊢
    rw [bp_sq_choose, pow_add, pow_add, pow_mul]
    have : (((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k); (pp : K⸨X⸩) ^ 2)_n ≠ 0 :=
      right_ne_zero_of_mul hn2
    rw [show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k) = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 0 + 1)
      by ring] at this ⊢
    field_simp
    ring_nf
  · rw [bp_Pr, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) (2 * k)
        bp_isBase2.isTopNil]
    rw [show -(pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ k = -pp ^ (2 * k + 1) by ring,
      show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k) = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 0 + 1)
        by ring]
    ring

lemma bp_V_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) *
    (-pp; (pp : K⸨X⸩) ^ 2)_(i + 1) * bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k + 1))
    (((pp : K⸨X⸩) ^ (k ^ 2) + pp ^ ((k + 1) ^ 2)) * bp_Pr) := by
  have hc := (bp_core (K := K) k 1 1 1 (2 * k + 1) (by ring)).mul_left
    ((pp : K⸨X⸩) ^ (k ^ 2) * (-pp; (pp : K⸨X⸩) ^ 2)_(k + 1) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * k + 1))
  rw [← hasSum_nat_add_iff' k, sum_eq_zero fun i hi ↦ by
    rw [bp_ι_neg (by simp at hi; omega)]; ring, sub_zero]
  have h2k := bp_isBase2.poch_ne_zero (K := K) (2 * k + 1)
  convert hc using 1
  · funext n
    have hn := bp_isBase2.poch_ne_zero (K := K) n
    have hn2 := bp_isBase2.poch_ne_zero (K := K) (n + (2 * k + 1))
    rw [show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k + 1 = ((n + (2 * k + 1) : ℕ) : ℤ) by push_cast; ring, bp_ι_nat,
      bp_ι_nat, show n + k + 1 = n + (k + 1) by ring, qPochhammer_add (n := n) (k := k + 1)]
    rw [qPochhammer_add (n := n) (k := 2 * k + 1)] at hn2 ⊢
    rw [bp_sq_choose, pow_add, pow_add, pow_mul]
    have := right_ne_zero_of_mul hn2
    rw [show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1) =
      ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1 + 1) by ring] at this ⊢
    field_simp
  · rw [bp_Pr, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (k + 1) bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) (2 * k + 1)
        bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := -(pp : K⸨X⸩) ^ (2 * k + 1)) 1
        bp_isBase2.isTopNil]
    rw [show -(pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2) ^ (k + 1) = -pp ^ (2 * k + 1) * (pp ^ 2) ^ 1
        by ring,
      show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1) = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1 + 1)
        by ring]
    simp only [qPochhammer_one]
    ring

lemma bp_S_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2 + i) *
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k + 1))
    ((pp : K⸨X⸩) ^ (k ^ 2 + k) * bp_PQ) := by
  have hc := (bp_core (K := K) k 0 1 2 (2 * k + 2) (by ring)).mul_left
    ((pp : K⸨X⸩) ^ (k ^ 2 + k) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_k /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * k + 1))
  rw [← hasSum_nat_add_iff' k, sum_eq_zero fun i hi ↦ by
    rw [bp_ι_neg (by simp at hi; omega)]; ring, sub_zero]
  have h2k := bp_isBase2.poch_ne_zero (K := K) (2 * k + 1)
  convert hc using 1
  · funext n
    have hn := bp_isBase2.poch_ne_zero (K := K) n
    have hn2 := bp_isBase2.poch_ne_zero (K := K) (n + (2 * k + 1))
    rw [show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k + 1 = ((n + (2 * k + 1) : ℕ) : ℤ) by push_cast; ring, bp_ι_nat,
      bp_ι_nat, qPochhammer_add (n := n) (k := k)]
    rw [qPochhammer_add (n := n) (k := 2 * k + 1)] at hn2 ⊢
    rw [show (n + k) ^ 2 + (n + k) = k ^ 2 + k + 2 * n.choose 2 + (2 * k + 2) * n by
      rw [bp_sq_choose]; ring, pow_add, pow_add, pow_add, pow_mul]
    have := right_ne_zero_of_mul hn2
    rw [show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1) =
      ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1 + 1) by ring] at this ⊢
    field_simp
    ring_nf
  · rw [bp_PQ, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) (2 * k + 1)
        bp_isBase2.isTopNil]
    rw [show -(pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ k = -pp ^ (2 * k + 2) by ring,
      show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1) = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 1 + 1)
        by ring]
    ring

lemma bp_E_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2 - i) *
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k))
    (((pp : K⸨X⸩) ^ (k ^ 2 - k) + pp ^ (k ^ 2 + k)) * bp_PQ) := by
  have hc := (bp_core (K := K) k 0 0 2 (2 * k) (by ring)).mul_left
    ((pp : K⸨X⸩) ^ (k ^ 2 - k) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_k /
      ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * k))
  rw [← hasSum_nat_add_iff' k, sum_eq_zero fun i hi ↦ by
    rw [bp_ι_neg (by simp at hi; omega)]; ring, sub_zero]
  have h2k := bp_isBase2.poch_ne_zero (K := K) (2 * k)
  convert hc using 1
  · funext n
    have hn := bp_isBase2.poch_ne_zero (K := K) n
    have hn2 := bp_isBase2.poch_ne_zero (K := K) (n + 2 * k)
    rw [show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k = ((n + 2 * k : ℕ) : ℤ) by push_cast; ring, bp_ι_nat,
      bp_ι_nat, qPochhammer_add (n := n) (k := k)]
    rw [qPochhammer_add (n := n) (k := 2 * k)] at hn2 ⊢
    have hk : k ≤ k ^ 2 := by nlinarith
    rw [show (n + k) ^ 2 - (n + k) = k ^ 2 - k + 2 * n.choose 2 + 2 * k * n by
      have := bp_sq_choose n k; zify [hk, show n + k ≤ (n + k) ^ 2 by nlinarith] at this ⊢
      linear_combination this, pow_add, pow_add, pow_mul]
    have := right_ne_zero_of_mul hn2
    rw [show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k) =
      ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 0 + 1) by ring] at this ⊢
    field_simp
    ring_nf
  · rw [bp_PQ, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := (pp : K⸨X⸩) ^ 2) (2 * k)
        bp_isBase2.isTopNil,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (a := -(pp : K⸨X⸩) ^ (2 * k)) 1
        bp_isBase2.isTopNil]
    have hk : k ≤ k ^ 2 := by nlinarith
    rw [show -(pp : K⸨X⸩) ^ 2 * ((pp : K⸨X⸩) ^ 2) ^ k = -pp ^ (2 * k) * (pp ^ 2) ^ 1 by ring,
      show ((pp : K⸨X⸩) ^ 2) * ((pp : K⸨X⸩) ^ 2) ^ (2 * k) = ((pp : K⸨X⸩) ^ 2) ^ (2 * k + 0 + 1)
        by ring,
      show (pp : K⸨X⸩) ^ (k ^ 2 + k) = pp ^ (k ^ 2 - k) * pp ^ (2 * k) by
        rw [← pow_add]; congr 1; omega]
    simp only [qPochhammer_one]
    ring

lemma bp_v_ι (m : ℤ) : Valued.v (bp_ι m : K⸨X⸩) ≤ 1 := by
  unfold bp_ι
  split_ifs
  · simp
  · rw [map_inv₀, bp_isBase2.v_poch, inv_one]

lemma bp_summ_quad {f : ℕ → K⸨X⸩} (e : ℕ)
    (h : ∀ i : ℕ, Valued.v (f i) ≤ exp (-((i : ℤ) ^ 2 - e * i))) : Summable f :=
  bp_isBase2.summable ((e + 2) ^ 2) fun i ↦ (h i).trans (by
    rw [exp_le_exp]; nlinarith [sq_nonneg (2 * (i : ℤ) - (e + 2))])

/-- The summand of `F(y)` in the proof of (H): `r^{i²}yⁱ(−r; Q)_{i+1}/((Q)_{i−k}(Q)_{i+k+1})`. -/
noncomputable def bp_tH (k : ℕ) (y : K⸨X⸩) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2) * y ^ i * (-pp; (pp : K⸨X⸩) ^ 2)_(i + 1) * bp_ι ((i : ℤ) - k) *
    bp_ι ((i : ℤ) + k + 1)

lemma bp_summable_tH (k : ℕ) {y : K⸨X⸩} (hy : Valued.v y ≤ exp 2) : Summable (bp_tH k y) := by
  refine bp_summ_quad 2 fun i ↦ ?_
  simp only [bp_tH, map_mul, map_pow, v_pp]
  calc exp (-1) ^ (i ^ 2) * Valued.v y ^ i * Valued.v ((-pp; (pp : K⸨X⸩) ^ 2)_(i + 1)) *
        Valued.v (bp_ι ((i : ℤ) - k) : K⸨X⸩) * Valued.v (bp_ι ((i : ℤ) + k + 1) : K⸨X⸩)
      ≤ exp (-1) ^ (i ^ 2) * exp 2 ^ i * 1 * 1 * 1 := by
        gcongr
        · exact bp_v_pochNeg _
        · exact bp_v_ι _
        · exact bp_v_ι _
    _ = exp (-((i : ℤ) ^ 2 - 2 * i)) := by
        rw [mul_one, mul_one, mul_one, ← exp_nsmul, ← exp_nsmul, ← exp_add]
        congr 1; ring

lemma bp_poch_succQ (n : ℕ) : ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_(n + 1) =
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n * (1 - ((pp : K⸨X⸩) ^ 2) ^ (n + 1)) := by
  rw [qPochhammer_succ', pow_succ' _ n]

lemma bp_H_term (k i : ℕ) :
    bp_tH k (((pp : K⸨X⸩) ^ 2)⁻¹) i -
      ((((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + (pp ^ 2) ^ (k + 1)) * bp_tH k 1 i +
      (pp : K⸨X⸩) ^ 2 * bp_tH k ((pp : K⸨X⸩) ^ 2) i =
    if i = 0 then 0 else pp * ((pp : K⸨X⸩) ^ 2)⁻¹ *
      (bp_tH k 1 (i - 1) + pp * pp ^ 2 * bp_tH k ((pp : K⸨X⸩) ^ 2) (i - 1)) := by
  have hp := pp_ne_zero (K := K)
  rcases lt_trichotomy i k with hi | rfl | hi
  · have h1 : bp_ι ((i : ℤ) - k) = (0 : K⸨X⸩) := bp_ι_neg (m := (i : ℤ) - k) (by omega)
    have h2 : bp_ι (((i - 1 : ℕ) : ℤ) - k) = (0 : K⸨X⸩) :=
      bp_ι_neg (m := ((i - 1 : ℕ) : ℤ) - k) (by omega)
    simp only [bp_tH, h1, h2, mul_zero, zero_mul, sub_zero, add_zero, ite_self]
  · have h0 : ∀ y : K⸨X⸩, bp_tH i y i = (pp : K⸨X⸩) ^ (i ^ 2) * y ^ i *
        (-pp; (pp : K⸨X⸩) ^ 2)_(i + 1) * bp_ι ((i : ℤ) - i) * bp_ι ((i : ℤ) + i + 1) := fun _ ↦ rfl
    have hR : (if i = 0 then 0 else pp * ((pp : K⸨X⸩) ^ 2)⁻¹ *
        (bp_tH i 1 (i - 1) + pp * pp ^ 2 * bp_tH i ((pp : K⸨X⸩) ^ 2) (i - 1))) = 0 := by
      split_ifs with h
      · rfl
      · have h2 : bp_ι (((i - 1 : ℕ) : ℤ) - i) = (0 : K⸨X⸩) :=
          bp_ι_neg (m := ((i - 1 : ℕ) : ℤ) - i) (by omega)
        simp only [bp_tH, h2, mul_zero, zero_mul, add_zero]
    rw [hR, h0, h0, h0]
    simp only [inv_pow]
    field_simp
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + k + 1 := ⟨i - k - 1, by omega⟩
    simp only [bp_tH, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show ((n + k + 1 : ℕ) : ℤ) - k = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((n + k + 1 : ℕ) : ℤ) + k + 1 = ((n + 2 * k + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k + 1 = ((n + 2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
      bp_ι_nat, bp_ι_nat, bp_ι_nat, bp_ι_nat, bp_poch_succQ, bp_poch_succQ,
      show n + k + 1 + 1 = (n + k + 1) + 1 by ring, qPochhammer_succ' (n := n + k + 1),
      show (n + k + 1) ^ 2 = (n + k) ^ 2 + (2 * (n + k) + 1) by ring, pow_add]
    have := bp_isBase2.poch_ne_zero (K := K) n
    have := bp_isBase2.poch_ne_zero (K := K) (n + 2 * k + 1)
    have := bp_one_sub_ne (K := K) (k := n + 1) (by omega)
    have := bp_one_sub_ne (K := K) (k := n + 2 * k + 1 + 1) (by omega)
    simp only [inv_pow]
    field_simp
    ring

/-- The three-term relation of (H) at `y = Q⁻¹`: `F(Q⁻¹) = (Q^{−k} + Q^{k+1} + r⁻¹)F(1)`. -/
lemma bp_H_rel (k : ℕ) :
    ∑' i, bp_tH k (((pp : K⸨X⸩) ^ 2)⁻¹) i =
      ((((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + (pp ^ 2) ^ (k + 1) + pp⁻¹) * ∑' i, bp_tH k 1 i := by
  have hp := pp_ne_zero (K := K)
  have hm := (bp_summable_tH (K := K) k (y := ((pp : K⸨X⸩) ^ 2)⁻¹) (by
    rw [map_inv₀, v_pp_pow, ← exp_neg]; norm_num)).hasSum
  have h0 := (bp_summable_tH (K := K) k (y := 1) (by
    rw [map_one, ← exp_zero, exp_le_exp]; norm_num)).hasSum
  have h2 := (bp_summable_tH (K := K) k (y := (pp : K⸨X⸩) ^ 2) (by
    rw [v_pp_pow, exp_le_exp]; norm_num)).hasSum
  set c : K⸨X⸩ := (((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + (pp ^ 2) ^ (k + 1)
  have hL := (hm.sub (h0.mul_left c)).add (h2.mul_left ((pp : K⸨X⸩) ^ 2))
  have hR : HasSum (fun i ↦ if i = 0 then 0 else pp * ((pp : K⸨X⸩) ^ 2)⁻¹ *
      (bp_tH k 1 (i - 1) + pp * pp ^ 2 * bp_tH k ((pp : K⸨X⸩) ^ 2) (i - 1)))
      (pp * ((pp : K⸨X⸩) ^ 2)⁻¹ * (∑' i, bp_tH k 1 i +
        pp * pp ^ 2 * ∑' i, bp_tH k ((pp : K⸨X⸩) ^ 2) i)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using (h0.add (h2.mul_left (pp * pp ^ 2))).mul_left (pp * ((pp : K⸨X⸩) ^ 2)⁻¹)
  have heq := hL.unique (hR.congr_fun fun i ↦ bp_H_term k i)
  · have e1 : (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2)⁻¹ = pp⁻¹ := by field_simp
    have e2 : (pp : K⸨X⸩) * ((pp : K⸨X⸩) ^ 2)⁻¹ * (pp * pp ^ 2) = pp ^ 2 := by field_simp
    rw [mul_add, ← mul_assoc, e2, e1] at heq
    linear_combination heq

lemma bp_H_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * (((pp : K⸨X⸩) ^ 2) ^ i)⁻¹ *
    (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * i + 1)) * (-pp; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) *
    bp_ι ((i : ℤ) + k + 1))
    (((((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + (pp ^ 2) ^ (k + 1) + pp⁻¹ - pp) *
      (((pp : K⸨X⸩) ^ (k ^ 2) + pp ^ ((k + 1) ^ 2)) * bp_Pr)) := by
  have hp := pp_ne_zero (K := K)
  have hm := (bp_summable_tH (K := K) k (y := ((pp : K⸨X⸩) ^ 2)⁻¹) (by
    rw [map_inv₀, v_pp_pow, ← exp_neg]; norm_num)).hasSum
  have hV := bp_V_nat (K := K) k
  have h1 : HasSum (bp_tH k (1 : K⸨X⸩)) (((pp : K⸨X⸩) ^ (k ^ 2) + pp ^ ((k + 1) ^ 2)) * bp_Pr) :=
    hV.congr_fun fun i ↦ by simp only [bp_tH, one_pow, mul_one]
  have hrel := bp_H_rel (K := K) k
  rw [h1.tsum_eq] at hrel
  rw [hrel] at hm
  convert hm.sub (h1.mul_left pp) using 1
  · funext i
    simp only [bp_tH, inv_pow, one_pow, mul_one]
    rw [qPochhammer_succ']
    field_simp
    ring
  · ring

/-- The summand of `G(y)` in the proof of (K): `r^{i²}yⁱ(−Q; Q)_i/((Q)_{i−k}(Q)_{i+k})`. -/
noncomputable def bp_tK (k : ℕ) (y : K⸨X⸩) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2) * y ^ i * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) *
    bp_ι ((i : ℤ) + k)

lemma bp_v_pochNegQ (n : ℕ) : Valued.v ((-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_n) ≤ 1 :=
  QSeries.Identities.valuation_qPochhammer_le
    (by rw [Valuation.map_neg]; exact bp_v_pow_le 2) (bp_v_pow_le 2) n

lemma bp_summable_tK (k : ℕ) {y : K⸨X⸩} (hy : Valued.v y ≤ exp 3) : Summable (bp_tK k y) := by
  refine bp_summ_quad 3 fun i ↦ ?_
  simp only [bp_tK, map_mul, map_pow, v_pp]
  calc exp (-1) ^ (i ^ 2) * Valued.v y ^ i *
        Valued.v ((-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i) *
        Valued.v (bp_ι ((i : ℤ) - k) : K⸨X⸩) * Valued.v (bp_ι ((i : ℤ) + k) : K⸨X⸩)
      ≤ exp (-1) ^ (i ^ 2) * exp 3 ^ i * 1 * 1 * 1 := by
        gcongr
        · exact bp_v_pochNegQ _
        · exact bp_v_ι _
        · exact bp_v_ι _
    _ = exp (-((i : ℤ) ^ 2 - 3 * i)) := by
        rw [mul_one, mul_one, mul_one, ← exp_nsmul, ← exp_nsmul, ← exp_add]
        congr 1; ring

lemma bp_K_term (k i : ℕ) :
    bp_tK k ((pp : K⸨X⸩)⁻¹ ^ 3) i -
      (((pp : K⸨X⸩) ^ 2) ^ k + (((pp : K⸨X⸩) ^ 2) ^ k)⁻¹) * bp_tK k pp⁻¹ i + bp_tK k pp i =
    if i = 0 then 0 else ((pp : K⸨X⸩) ^ 2)⁻¹ *
      (bp_tK k pp⁻¹ (i - 1) + pp ^ 2 * bp_tK k pp (i - 1)) := by
  have hp := pp_ne_zero (K := K)
  rcases lt_trichotomy i k with hi | rfl | hi
  · have h1 : bp_ι ((i : ℤ) - k) = (0 : K⸨X⸩) := bp_ι_neg (m := (i : ℤ) - k) (by omega)
    have h2 : bp_ι (((i - 1 : ℕ) : ℤ) - k) = (0 : K⸨X⸩) :=
      bp_ι_neg (m := ((i - 1 : ℕ) : ℤ) - k) (by omega)
    simp only [bp_tK, h1, h2, mul_zero, zero_mul, sub_zero, add_zero, ite_self]
  · have h0 : ∀ y : K⸨X⸩, bp_tK i y i = (pp : K⸨X⸩) ^ (i ^ 2) * y ^ i *
        (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - i) * bp_ι ((i : ℤ) + i) :=
      fun _ ↦ rfl
    have hR : (if i = 0 then 0 else ((pp : K⸨X⸩) ^ 2)⁻¹ *
        (bp_tK i pp⁻¹ (i - 1) + pp ^ 2 * bp_tK i pp (i - 1))) = 0 := by
      split_ifs with h
      · rfl
      · have h2 : bp_ι (((i - 1 : ℕ) : ℤ) - i) = (0 : K⸨X⸩) :=
          bp_ι_neg (m := ((i - 1 : ℕ) : ℤ) - i) (by omega)
        simp only [bp_tK, h2, mul_zero, zero_mul, add_zero]
    rw [hR, h0, h0, h0]
    simp only [inv_pow]
    field_simp
    ring
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + k + 1 := ⟨i - k - 1, by omega⟩
    simp only [bp_tK, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [show ((n + k + 1 : ℕ) : ℤ) - k = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((n + k + 1 : ℕ) : ℤ) + k = ((n + 2 * k + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) - k = ((n : ℕ) : ℤ) by push_cast; ring,
      show ((n + k : ℕ) : ℤ) + k = ((n + 2 * k : ℕ) : ℤ) by push_cast; ring,
      bp_ι_nat, bp_ι_nat, bp_ι_nat, bp_ι_nat, bp_poch_succQ, bp_poch_succQ,
      qPochhammer_succ' (n := n + k),
      show (n + k + 1) ^ 2 = (n + k) ^ 2 + (2 * (n + k) + 1) by ring, pow_add]
    have := bp_isBase2.poch_ne_zero (K := K) n
    have := bp_isBase2.poch_ne_zero (K := K) (n + 2 * k)
    have := bp_one_sub_ne (K := K) (k := n + 1) (by omega)
    have := bp_one_sub_ne (K := K) (k := n + 2 * k + 1) (by omega)
    simp only [inv_pow]
    field_simp
    ring

/-- The three-term relation of (K) at `y = r⁻³`: `G(r⁻³) = (Q^k + Q^{−k} + Q⁻¹)G(r⁻¹)`. -/
lemma bp_K_rel (k : ℕ) :
    ∑' i, bp_tK k ((pp : K⸨X⸩)⁻¹ ^ 3) i =
      (((pp : K⸨X⸩) ^ 2) ^ k + (((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + ((pp : K⸨X⸩) ^ 2)⁻¹) *
        ∑' i, bp_tK k (pp : K⸨X⸩)⁻¹ i := by
  have hp := pp_ne_zero (K := K)
  have hm := (bp_summable_tK (K := K) k (y := (pp : K⸨X⸩)⁻¹ ^ 3) (by
    rw [map_pow, map_inv₀, v_pp, ← exp_neg, ← exp_nsmul]; norm_num)).hasSum
  have h0 := (bp_summable_tK (K := K) k (y := (pp : K⸨X⸩)⁻¹) (by
    rw [map_inv₀, v_pp, ← exp_neg, exp_le_exp]; norm_num)).hasSum
  have h2 := (bp_summable_tK (K := K) k (y := (pp : K⸨X⸩)) (by
    rw [v_pp, exp_le_exp]; norm_num)).hasSum
  set c : K⸨X⸩ := ((pp : K⸨X⸩) ^ 2) ^ k + (((pp : K⸨X⸩) ^ 2) ^ k)⁻¹
  have hL := (hm.sub (h0.mul_left c)).add h2
  have hR : HasSum (fun i ↦ if i = 0 then 0 else ((pp : K⸨X⸩) ^ 2)⁻¹ *
      (bp_tK k pp⁻¹ (i - 1) + pp ^ 2 * bp_tK k pp (i - 1)))
      (((pp : K⸨X⸩) ^ 2)⁻¹ * (∑' i, bp_tK k pp⁻¹ i + pp ^ 2 * ∑' i, bp_tK k pp i)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using (h0.add (h2.mul_left (pp ^ 2))).mul_left ((pp : K⸨X⸩) ^ 2)⁻¹
  have heq := hL.unique (hR.congr_fun fun i ↦ bp_K_term k i)
  have e2 : ((pp : K⸨X⸩) ^ 2)⁻¹ * (pp ^ 2) = 1 := by field_simp
  rw [mul_add, ← mul_assoc, e2, one_mul] at heq
  linear_combination heq

lemma bp_K_nat (k : ℕ) : HasSum (fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * ((pp : K⸨X⸩) ^ 3)⁻¹ ^ i *
    (1 - ((pp : K⸨X⸩) ^ 2) ^ i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) *
    bp_ι ((i : ℤ) + k))
    ((((pp : K⸨X⸩) ^ 2) ^ k + (((pp : K⸨X⸩) ^ 2) ^ k)⁻¹ + ((pp : K⸨X⸩) ^ 2)⁻¹ - 1) *
      (((pp : K⸨X⸩) ^ (k ^ 2 - k) + pp ^ (k ^ 2 + k)) * bp_PQ)) := by
  have hp := pp_ne_zero (K := K)
  have hm := (bp_summable_tK (K := K) k (y := (pp : K⸨X⸩)⁻¹ ^ 3) (by
    rw [map_pow, map_inv₀, v_pp, ← exp_neg, ← exp_nsmul]; norm_num)).hasSum
  have hE := bp_E_nat (K := K) k
  have h1 : HasSum (bp_tK k (pp : K⸨X⸩)⁻¹)
      (((pp : K⸨X⸩) ^ (k ^ 2 - k) + pp ^ (k ^ 2 + k)) * bp_PQ) :=
    hE.congr_fun fun i ↦ by
      simp only [bp_tK, inv_pow]
      rw [show (pp : K⸨X⸩) ^ (i ^ 2) = pp ^ (i ^ 2 - i) * pp ^ i by
        rw [← pow_add]; congr 1; have : i ≤ i ^ 2 := by nlinarith
        omega]
      field_simp
  have hrel := bp_K_rel (K := K) k
  rw [h1.tsum_eq] at hrel
  rw [hrel] at hm
  convert hm.sub h1 using 1
  · funext i
    simp only [bp_tK, inv_pow]
    field_simp
    ring
  · ring

/-! #### Lemma P108 for all integers `a` -/

/-- The summand of (D): `r^{i²}(−r; Q)_i/((Q)_{i−a}(Q)_{i+a})`. -/
noncomputable def bp_sD (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2) * (-pp; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - a) * bp_ι ((i : ℤ) + a)

/-- The summand of (V): `r^{i²}(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1})`. -/
noncomputable def bp_sV (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2) * (-pp; (pp : K⸨X⸩) ^ 2)_(i + 1) * bp_ι ((i : ℤ) - a) *
    bp_ι ((i : ℤ) + a + 1)

/-- The summand of (H): `r^{i²−2i}(1 − Q^{2i+1})(−r; Q)_i/((Q)_{i−a}(Q)_{i+a+1})`. -/
noncomputable def bp_sH (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) * (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * i + 1)) *
    (-pp; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - a) * bp_ι ((i : ℤ) + a + 1)

/-- The summand of (S): `Q^{i(i+1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a+1})`. -/
noncomputable def bp_sS (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2 + i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - a) *
    bp_ι ((i : ℤ) + a + 1)

/-- The summand of (E): `Q^{i(i−1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a})`. -/
noncomputable def bp_sE (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (i ^ 2 - i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - a) *
    bp_ι ((i : ℤ) + a)

/-- The summand of (K): `Q^{i(i−3)/2}(1 − Qⁱ)(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a})`. -/
noncomputable def bp_sK (a : ℤ) (i : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 3 * i) * (1 - ((pp : K⸨X⸩) ^ 2) ^ i) *
    (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - a) * bp_ι ((i : ℤ) + a)

lemma bp_zsplit {e : ℤ} (m n : ℕ) (h : e = (m : ℤ) - n) :
    (pp : K⸨X⸩) ^ e = pp ^ m * ((pp : K⸨X⸩) ^ n)⁻¹ := by
  rw [h, zpow_sub₀ pp_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]

lemma bp_znat {e : ℤ} (m : ℕ) (h : e = (m : ℤ)) : (pp : K⸨X⸩) ^ e = pp ^ m := by
  rw [h, zpow_natCast]

/-- Write `a ∈ ℤ` as `k` or as `−k − 1` with `k ∈ ℕ`. -/
lemma bp_int_cases (a : ℤ) : (∃ k : ℕ, a = k) ∨ ∃ k : ℕ, a = -(k : ℤ) - 1 := by
  rcases le_or_gt 0 a with h | h
  · exact Or.inl ⟨a.toNat, by omega⟩
  · exact Or.inr ⟨(-a - 1).toNat, by omega⟩

lemma bp_sumD (a : ℤ) : HasSum (bp_sD a) ((pp : K⸨X⸩) ^ (a ^ 2) * bp_Pr) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · rw [bp_znat (k ^ 2) (by push_cast; ring)]; exact bp_D_nat k
  · rw [bp_znat (k ^ 2) (by push_cast; ring)]
    exact (bp_D_nat k).congr_fun fun i ↦ by simp only [bp_sD]; ring_nf

lemma bp_sumV (a : ℤ) :
    HasSum (bp_sV a) (((pp : K⸨X⸩) ^ (a ^ 2) + pp ^ ((a + 1) ^ 2)) * bp_Pr) := by
  rcases bp_int_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [bp_znat (k ^ 2) (by push_cast; ring), bp_znat ((k + 1) ^ 2) (by push_cast; ring)]
    exact bp_V_nat k
  · rw [bp_znat ((k + 1) ^ 2) (by push_cast; ring), bp_znat (k ^ 2) (by push_cast; ring),
      add_comm]
    exact (bp_V_nat k).congr_fun fun i ↦ by simp only [bp_sV]; ring_nf

lemma bp_sumH (a : ℤ) : HasSum (bp_sH a) ((pp : K⸨X⸩) ^ (-1 : ℤ) *
    ((pp : K⸨X⸩) ^ ((a - 1) ^ 2) + pp ^ (a ^ 2) + pp ^ ((a + 1) ^ 2) + pp ^ ((a + 2) ^ 2)) *
      bp_Pr) := by
  have hp := pp_ne_zero (K := K)
  have hz : ∀ i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 2 * i) =
      pp ^ (i ^ 2) * (((pp : K⸨X⸩) ^ 2) ^ i)⁻¹ := fun i ↦ by
    rw [bp_zsplit (i ^ 2) (2 * i) (by push_cast; ring), pow_mul]
  rcases bp_int_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have e : bp_sH (k : ℤ) = fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * (((pp : K⸨X⸩) ^ 2) ^ i)⁻¹ *
        (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * i + 1)) * (-pp; (pp : K⸨X⸩) ^ 2)_i *
        bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k + 1) := funext fun i ↦ by simp only [bp_sH, hz]
    rw [e]
    convert bp_H_nat (K := K) k using 1
    rw [bp_zsplit 0 1 (by norm_num), bp_zsplit (k ^ 2 + 1) (2 * k) (by push_cast; ring),
      bp_znat (k ^ 2) (by push_cast; ring), bp_znat ((k + 1) ^ 2) (by push_cast; ring),
      bp_znat ((k + 2) ^ 2) (by push_cast; ring)]
    field_simp
    ring
  · have e : bp_sH (-(k : ℤ) - 1) = fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) *
        (((pp : K⸨X⸩) ^ 2) ^ i)⁻¹ * (1 - ((pp : K⸨X⸩) ^ 2) ^ (2 * i + 1)) *
        (-pp; (pp : K⸨X⸩) ^ 2)_i * bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k + 1) :=
      funext fun i ↦ by
        simp only [bp_sH, hz, show (i : ℤ) - (-(k : ℤ) - 1) = i + k + 1 by ring,
          show (i : ℤ) + (-(k : ℤ) - 1) + 1 = i - k by ring]
        ring
    rw [e]
    convert bp_H_nat (K := K) k using 1
    rw [bp_zsplit 0 1 (by norm_num), bp_znat ((k + 2) ^ 2) (by push_cast; ring),
      bp_znat ((k + 1) ^ 2) (by push_cast; ring), bp_znat (k ^ 2) (by push_cast; ring),
      bp_zsplit (k ^ 2 + 1) (2 * k) (by push_cast; ring)]
    field_simp
    ring

lemma bp_sumS (a : ℤ) : HasSum (bp_sS a) ((pp : K⸨X⸩) ^ (a * (a + 1)) * bp_PQ) := by
  rcases bp_int_cases a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [bp_znat (k ^ 2 + k) (by push_cast; ring)]; exact bp_S_nat k
  · rw [bp_znat (k ^ 2 + k) (by push_cast; ring)]
    exact (bp_S_nat k).congr_fun fun i ↦ by simp only [bp_sS]; ring_nf

lemma bp_sumE (a : ℤ) : HasSum (bp_sE a)
    (((pp : K⸨X⸩) ^ (a * (a - 1)) + pp ^ (a * (a + 1))) * bp_PQ) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hk : k ≤ k ^ 2 := by nlinarith
    rw [bp_znat (k ^ 2 - k) (by push_cast [hk]; ring), bp_znat (k ^ 2 + k) (by push_cast; ring)]
    exact bp_E_nat k
  · have hk : k ≤ k ^ 2 := by nlinarith
    rw [bp_znat (k ^ 2 + k) (by push_cast; ring), bp_znat (k ^ 2 - k) (by push_cast [hk]; ring),
      add_comm]
    exact (bp_E_nat k).congr_fun fun i ↦ by simp only [bp_sE]; ring_nf

lemma bp_sumK (a : ℤ) : HasSum (bp_sK a) ((pp : K⸨X⸩) ^ (-2 : ℤ) *
    ((pp : K⸨X⸩) ^ ((a - 1) * (a - 2)) + pp ^ (a * (a - 1)) + pp ^ (a * (a + 1)) +
      pp ^ ((a + 1) * (a + 2))) * bp_PQ) := by
  have hp := pp_ne_zero (K := K)
  have hz : ∀ i : ℕ, (pp : K⸨X⸩) ^ ((i : ℤ) ^ 2 - 3 * i) =
      pp ^ (i ^ 2) * ((pp : K⸨X⸩) ^ 3)⁻¹ ^ i := fun i ↦ by
    rw [bp_zsplit (i ^ 2) (3 * i) (by push_cast; ring), pow_mul, inv_pow]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hk : k ≤ k ^ 2 := by nlinarith
    have e : bp_sK (k : ℤ) = fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * ((pp : K⸨X⸩) ^ 3)⁻¹ ^ i *
        (1 - ((pp : K⸨X⸩) ^ 2) ^ i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i *
        bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k) := funext fun i ↦ by simp only [bp_sK, hz]
    rw [e]
    convert bp_K_nat (K := K) k using 1
    rw [bp_zsplit 0 2 (by norm_num), bp_zsplit (k ^ 2 + 2) (3 * k) (by push_cast; ring),
      bp_zsplit (k ^ 2) k (by push_cast; ring), bp_znat (k ^ 2 + k) (by push_cast; ring),
      bp_znat (k ^ 2 + 3 * k + 2) (by push_cast; ring),
      pow_sub₀ (pp : K⸨X⸩) hp hk]
    field_simp
    ring
  · have hk : k ≤ k ^ 2 := by nlinarith
    have e : bp_sK (-(k : ℤ)) = fun i : ℕ ↦ (pp : K⸨X⸩) ^ (i ^ 2) * ((pp : K⸨X⸩) ^ 3)⁻¹ ^ i *
        (1 - ((pp : K⸨X⸩) ^ 2) ^ i) * (-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_i *
        bp_ι ((i : ℤ) - k) * bp_ι ((i : ℤ) + k) := funext fun i ↦ by
      simp only [bp_sK, hz, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    rw [e]
    convert bp_K_nat (K := K) k using 1
    rw [bp_zsplit 0 2 (by norm_num), bp_znat (k ^ 2 + 3 * k + 2) (by push_cast; ring),
      bp_znat (k ^ 2 + k) (by push_cast; ring), bp_zsplit (k ^ 2) k (by push_cast; ring),
      bp_zsplit (k ^ 2 + 2) (3 * k) (by push_cast; ring),
      pow_sub₀ (pp : K⸨X⸩) hp hk]
    field_simp
    ring

/-- **Lemma P108** (v135): for every integer `a`, with `r = X`, `Q = X²`,
`Π_r = (−r; Q)∞/(Q)∞`, `Π_Q = (−Q; Q)∞/(Q)∞` and `1/(Q)_m = 0` for `m < 0` (`bp_ι`):
(D) `Σ_i r^{i²}(−r; Q)_i/((Q)_{i−a}(Q)_{i+a}) = r^{a²}Π_r`;
(V) `Σ_i r^{i²}(−r; Q)_{i+1}/((Q)_{i−a}(Q)_{i+a+1}) = (r^{a²} + r^{(a+1)²})Π_r`;
(H) `H_a = Σ_i r^{i²−2i}(1 − Q^{2i+1})(−r; Q)_i/((Q)_{i−a}(Q)_{i+a+1})
  = r⁻¹(r^{(a−1)²} + r^{a²} + r^{(a+1)²} + r^{(a+2)²})Π_r`;
(S) `Σ_i Q^{i(i+1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a+1}) = Q^{a(a+1)/2}Π_Q`;
(E) `Σ_i Q^{i(i−1)/2}(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a}) = (Q^{a(a−1)/2} + Q^{a(a+1)/2})Π_Q`;
(K) `K_a = Σ_i Q^{i(i−3)/2}(1 − Qⁱ)(−Q; Q)_i/((Q)_{i−a}(Q)_{i+a})
  = Q⁻¹(Q^{(a−1)(a−2)/2} + Q^{a(a−1)/2} + Q^{a(a+1)/2} + Q^{(a+1)(a+2)/2})Π_Q`;
and `H_a − H_{a+1} = r⁻¹(r^{(a−1)²} − r^{(a+3)²})Π_r`,
`K_a − K_{a+1} = Q⁻¹(Q^{(a−1)(a−2)/2} − Q^{(a+2)(a+3)/2})Π_Q`.

Scope: formal Laurent series `K⸨X⸩` over a field `K`, `r = X`, `Q = X²` (powers of `Q` with
half-integer exponents written as powers of `r`; the addendum has `|Q| < 1`, not formalised).
The q-Gauss sum, an input in the addendum, is proved here (`bp_phi11`, the limit `A → ∞` of
Heine's sum); (H) and (K) by the three-term relations of the addendum at `y = Q⁻¹`, `y = r⁻³`.

[formalises: v135 Lemma P108] -/
theorem lemmaP108 (a : ℤ) :
    HasSum (bp_sD a) ((pp : K⸨X⸩) ^ (a ^ 2) * bp_Pr) ∧
    HasSum (bp_sV a) (((pp : K⸨X⸩) ^ (a ^ 2) + pp ^ ((a + 1) ^ 2)) * bp_Pr) ∧
    HasSum (bp_sH a) ((pp : K⸨X⸩) ^ (-1 : ℤ) *
      ((pp : K⸨X⸩) ^ ((a - 1) ^ 2) + pp ^ (a ^ 2) + pp ^ ((a + 1) ^ 2) + pp ^ ((a + 2) ^ 2)) *
        bp_Pr) ∧
    HasSum (bp_sS a) ((pp : K⸨X⸩) ^ (a * (a + 1)) * bp_PQ) ∧
    HasSum (bp_sE a) (((pp : K⸨X⸩) ^ (a * (a - 1)) + pp ^ (a * (a + 1))) * bp_PQ) ∧
    HasSum (bp_sK a) ((pp : K⸨X⸩) ^ (-2 : ℤ) *
      ((pp : K⸨X⸩) ^ ((a - 1) * (a - 2)) + pp ^ (a * (a - 1)) + pp ^ (a * (a + 1)) +
        pp ^ ((a + 1) * (a + 2))) * bp_PQ) ∧
    ∑' i, bp_sH a i - ∑' i, bp_sH (a + 1) i =
      (pp : K⸨X⸩) ^ (-1 : ℤ) * ((pp : K⸨X⸩) ^ ((a - 1) ^ 2) - pp ^ ((a + 3) ^ 2)) * bp_Pr ∧
    ∑' i, bp_sK a i - ∑' i, bp_sK (a + 1) i =
      (pp : K⸨X⸩) ^ (-2 : ℤ) * ((pp : K⸨X⸩) ^ ((a - 1) * (a - 2)) -
        pp ^ ((a + 2) * (a + 3))) * bp_PQ := by
  refine ⟨bp_sumD a, bp_sumV a, bp_sumH a, bp_sumS a, bp_sumE a, bp_sumK a, ?_, ?_⟩
  · rw [(bp_sumH a).tsum_eq, (bp_sumH (a + 1)).tsum_eq, show a + 1 - 1 = a by ring,
      show a + 1 + 1 = a + 2 by ring, show a + 1 + 2 = a + 3 by ring]
    ring
  · rw [(bp_sumK a).tsum_eq, (bp_sumK (a + 1)).tsum_eq, show a + 1 - 1 = a by ring,
      show a + 1 - 2 = a - 1 by ring, show a + 1 + 1 = a + 2 by ring,
      show a + 1 + 2 = a + 3 by ring]
    ring_nf

end MockTheta.Bailey13
