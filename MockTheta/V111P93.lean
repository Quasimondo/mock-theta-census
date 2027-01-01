module

public import MockTheta.V116P97
import Mathlib.Tactic

/-!
# v111 Lemma P93: the dual series of the corrections at the special points

Formal setting: the dual nome `Q̃ = s⁴` with `s = Q̃^{1/4} = X` (`pp`) in `K⸨X⸩`, so
`p = Q̃^{1/2} = s²`; `i` is a constant `I ∈ K` with `I² = −1`.

The tenth order mock theta functions `φ, ψ, X, χ` and the companions `φ^♭, ψ^♭, X₁, χ₁` of
v111 are defined at any nome `q`. `Φ_±(W) = Σ_{ν≥1} Q̃^{ν²/4}W^ν/(±Q̃^{1/2}; Q̃)_ν`, and
`𝔇(Y) = Σ_n Q̃^{n(n+1)/4}Yⁿ/(−Q̃; Q̃)_n`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V111

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-! ### The tenth order functions and their companions -/

/-- `φ(q) = Σ_{n≥0} q^{n(n+1)/2}/(q; q²)_{n+1}`. -/
noncomputable def ve_tφ (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, q ^ (n * (n + 1) / 2) / ((q; q ^ 2)_(n + 1))

/-- `ψ(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}/(q; q²)_{n+1}`. -/
noncomputable def ve_tψ (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / ((q; q ^ 2)_(n + 1))

/-- `φ^♭`: the series of `φ` with the extra sign `(−1)^{n+1}`. -/
noncomputable def ve_tφb (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * q ^ (n * (n + 1) / 2) / ((q; q ^ 2)_(n + 1))

/-- `ψ^♭`: the series of `ψ` with the extra sign `(−1)^{n+1}`. -/
noncomputable def ve_tψb (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) / ((q; q ^ 2)_(n + 1))

/-- `X(q) = Σ_{n≥0} (−1)ⁿq^{n²}/(−q; q)_{2n}`. -/
noncomputable def ve_tX (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2) / ((-q; q)_(2 * n))

/-- `χ(q) = Σ_{n≥0} (−1)ⁿq^{(n+1)²}/(−q; q)_{2n+1}`. -/
noncomputable def ve_tχ (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * q ^ ((n + 1) ^ 2) / ((-q; q)_(2 * n + 1))

/-- `X₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(−q; q)_{2n}`. -/
noncomputable def ve_tX1 (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / ((-q; q)_(2 * n))

/-- `χ₁(q) = Σ_{n≥0} (−1)ⁿq^{n²+n}/(−q; q)_{2n+1}`. -/
noncomputable def ve_tχ1 (q : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * q ^ (n ^ 2 + n) / ((-q; q)_(2 * n + 1))

/-! ### Summability -/

lemma ve_v_sign (n : ℕ) : Valued.v ((-1 : K⸨X⸩) ^ n) = 1 := by
  rw [map_pow, Valuation.map_neg, map_one, one_pow]

lemma ve_v_den {a q : K⸨X⸩} (ha : Valued.v a ≤ exp (-1)) (hq : Valued.v q ≤ exp (-1))
    (n : ℕ) : Valued.v ((a; q)_n) = 1 :=
  valuation_qPochhammer (ha.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num))
    (hq.trans (by rw [← exp_zero, exp_le_exp]; norm_num)) n

lemma ve_v_pow_le {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (k : ℕ) :
    Valued.v (q ^ k) ≤ exp (-(k : ℤ)) := by
  rw [map_pow]
  calc _ ≤ exp (-1) ^ k := pow_le_pow_left₀ zero_le hq k
    _ = _ := by rw [← exp_nsmul]; simp

/-- Series `Σ uₙ q^{eₙ}/dₙ` with `|uₙ| ≤ 1`, `|dₙ| = 1` and `eₙ ≥ n` are summable. -/
lemma ve_summ {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) {u d : ℕ → K⸨X⸩} {e : ℕ → ℕ}
    (hu : ∀ n, Valued.v (u n) ≤ 1) (hd : ∀ n, Valued.v (d n) = 1) (he : ∀ n, n ≤ e n) :
    Summable fun n ↦ u n * q ^ e n / d n :=
  LaurentSeries.summable_of_valuation_le 0 fun n ↦ by
    rw [map_div₀, hd, div_one, map_mul, add_zero]
    calc _ ≤ 1 * exp (-(e n : ℤ)) := mul_le_mul' (hu n) (ve_v_pow_le hq _)
      _ ≤ _ := by rw [one_mul, exp_le_exp]; have := he n; omega

lemma ve_tri_ge (n : ℕ) : n ≤ n * (n + 1) / 2 ∧ n + 1 ≤ (n + 1) * (n + 2) / 2 := by
  have h1 := Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd
  have h2 := Nat.div_mul_cancel (Nat.even_mul_succ_self (n + 1)).two_dvd
  generalize n * (n + 1) / 2 = a at h1 ⊢
  generalize (n + 1) * (n + 1 + 1) / 2 = b at h2 ⊢
  constructor <;> nlinarith

/-! ### `k = 3` and `k = 1`: the series `Φ_±` -/

/-- `Φ(W) = Σ_{ν≥1} s^{ν²}W^ν/(a; s⁴)_ν`; `Φ₊` is `a = s²`, `Φ₋` is `a = −s²`. -/
noncomputable def ve_Φ (a W : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ ((n + 1) ^ 2) * W ^ (n + 1) / ((a; (pp : K⸨X⸩) ^ 4)_(n + 1))

lemma ve_v4 : Valued.v ((pp : K⸨X⸩) ^ 4) ≤ exp (-1) := by
  rw [v_pp_pow, exp_le_exp]; norm_num

lemma ve_v2 : Valued.v ((pp : K⸨X⸩) ^ 2) ≤ exp (-1) := by
  rw [v_pp_pow, exp_le_exp]; norm_num

lemma ve_v2n : Valued.v (-(pp : K⸨X⸩) ^ 2) ≤ exp (-1) := by
  rw [Valuation.map_neg]; exact ve_v2

lemma ve_hasSum_Φ {a : K⸨X⸩} (ha : Valued.v a ≤ exp (-1)) (W : K⸨X⸩) :
    HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ ((n + 1) ^ 2) * W ^ (n + 1) /
      ((a; (pp : K⸨X⸩) ^ 4)_(n + 1))) (ve_Φ a W) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound W
  refine (LaurentSeries.summable_of_valuation_le ((m + 1) ^ 2) fun n ↦ ?_).hasSum
  rw [map_div₀, ve_v_den ha ve_v4, div_one, map_mul, v_pp_pow, map_pow]
  calc _ ≤ exp (-(((n + 1) ^ 2 : ℕ) : ℤ)) * exp (m : ℤ) ^ (n + 1) := by gcongr
    _ ≤ _ := by
      rw [← exp_nsmul, ← exp_add, exp_le_exp]
      rw [nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg ((n : ℤ) - m), sq_nonneg ((n : ℤ) + 1),
        (Nat.cast_nonneg n : (0 : ℤ) ≤ n),
        (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

/-- The functional equation `Φ₊(W) = p⁻¹Φ₊(Wp²) + p^{1/2}W·[1 + Φ₊(Wp)]`. -/
lemma ve_Φ_fe (W : K⸨X⸩) : ve_Φ ((pp : K⸨X⸩) ^ 2) W = ((pp : K⸨X⸩) ^ 2)⁻¹ *
    ve_Φ (pp ^ 2) (W * pp ^ 4) + pp * W * (1 + ve_Φ (pp ^ 2) (W * pp ^ 2)) := by
  have hp := pp_ne_zero (K := K)
  have h1 := (ve_hasSum_Φ ve_v2 (W * pp ^ 4)).mul_left ((pp : K⸨X⸩) ^ 2)⁻¹
  have h2 : HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) * W * (if n = 0 then 1 else
      (pp : K⸨X⸩) ^ ((n - 1 + 1) ^ 2) * (W * pp ^ 2) ^ (n - 1 + 1) /
        (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_(n - 1 + 1))))
      (pp * W * (1 + ve_Φ (pp ^ 2) (W * pp ^ 2))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, mul_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    rw [mul_add, mul_one, add_sub_cancel_left]
    exact (ve_hasSum_Φ ve_v2 (W * pp ^ 2)).mul_left _
  refine (ve_hasSum_Φ ve_v2 W).unique ((h1.add h2).congr_fun fun n ↦ ?_)
  have hd : ∀ k, (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_k) ≠ 0 := fun k h ↦ by
    have := ve_v_den (K := K) ve_v2 ve_v4 k; rw [h, map_zero] at this; exact zero_ne_one this
  rcases n with _ | m
  · simp only [↓reduceIte, qPochhammer_succ', qPochhammer_zero]
    have h1 : (1 : K⸨X⸩) - pp ^ 2 ≠ 0 := by
      simpa [qPochhammer_succ'] using hd 1
    simp only [pow_zero, mul_one, one_mul, zero_add, one_pow, pow_one]
    field_simp
    ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 := hd (m + 1)
    have h2 := hd (m + 1 + 1)
    have e : (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_(m + 1 + 1)) =
        ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_(m + 1) * (1 - pp ^ 2 * (pp ^ 4) ^ (m + 1)) :=
      qPochhammer_succ'
    rw [e] at h2 ⊢
    have h3 := right_ne_zero_of_mul h2
    field_simp
    ring

lemma ve_two_div (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma ve_pp22 : ((pp : K⸨X⸩) ^ 2) ^ 2 = pp ^ 4 := by rw [← pow_mul]

/-- `Φ₊(c·s) = Σ cⁿ⁺¹p^{(n+1)(n+2)/2}/(p; p²)_{n+1}`. -/
lemma ve_Φ_up (c : K⸨X⸩) : ve_Φ ((pp : K⸨X⸩) ^ 2) (c * pp) = ∑' n : ℕ, c ^ (n + 1) *
    ((pp : K⸨X⸩) ^ 2) ^ ((n + 1) * (n + 2) / 2) / ((pp ^ 2; ((pp : K⸨X⸩) ^ 2) ^ 2)_(n + 1)) := by
  rw [ve_Φ, ve_pp22]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, ve_two_div (n + 1)]
  ring

/-- `Φ₊(c·s⁻¹) = Σ cⁿ⁺¹p^{n(n+1)/2}/(p; p²)_{n+1}`. -/
lemma ve_Φ_dn (c : K⸨X⸩) :
    ve_Φ ((pp : K⸨X⸩) ^ 2) (c * (pp : K⸨X⸩)⁻¹) = ∑' n : ℕ, c ^ (n + 1) *
    ((pp : K⸨X⸩) ^ 2) ^ (n * (n + 1) / 2) / ((pp ^ 2; ((pp : K⸨X⸩) ^ 2) ^ 2)_(n + 1)) := by
  have hp := pp_ne_zero (K := K)
  rw [ve_Φ, ve_pp22]
  refine tsum_congr fun n ↦ ?_
  rw [← pow_mul, ve_two_div n, mul_pow, inv_pow]
  have e : (pp : K⸨X⸩) ^ ((n + 1) ^ 2) * (pp ^ (n + 1))⁻¹ = pp ^ (2 * (n * (n + 1) / 2)) := by
    rw [ve_two_div n, show (n + 1) ^ 2 = n * (n + 1) + (n + 1) by ring, pow_add, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hp), mul_one]
  rw [← ve_two_div n, ← e]
  ring

/-- Lemma P93 (k = 3): `Φ₊(p^{1/2}) = ψ(p)`, `Φ₊(−p^{1/2}) = ψ^♭(p)`,
`Φ₊(p^{−3/2}) = (1 + φ(p) + ψ(p))/p`, `Φ₊(−p^{−3/2}) = (ψ^♭(p) − 1 − φ^♭(p))/p`.

Scope: formal, in `K⸨X⸩` with `p^{1/2} = X`. Not included: the clause "the argument of `Φ₊` is
`(−1)^{m+1+j}Q̃^{1/4−N}`", which is about `u` (v110).
[formalises: v111 Lemma P93 (k = 3, values of Φ₊)] -/
theorem lemmaP93_k3 :
    ve_Φ ((pp : K⸨X⸩) ^ 2) pp = ve_tψ (pp ^ 2) ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) (-pp) = ve_tψb (pp ^ 2) ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) ((pp : K⸨X⸩) ^ 3)⁻¹ =
      (1 + ve_tφ (pp ^ 2) + ve_tψ (pp ^ 2)) / (pp : K⸨X⸩) ^ 2 ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) (-((pp : K⸨X⸩) ^ 3)⁻¹) =
      (ve_tψb (pp ^ 2) - 1 - ve_tφb (pp ^ 2)) / (pp : K⸨X⸩) ^ 2 := by
  have hp := pp_ne_zero (K := K)
  have a1 : ve_Φ ((pp : K⸨X⸩) ^ 2) pp = ve_tψ (pp ^ 2) := by
    have h := ve_Φ_up (K := K) 1
    rw [one_mul] at h
    rw [h, ve_tψ]; simp only [one_pow, one_mul]
  have a2 : ve_Φ ((pp : K⸨X⸩) ^ 2) (-pp) = ve_tψb (pp ^ 2) := by
    rw [neg_eq_neg_one_mul, ve_Φ_up, ve_tψb]
  have b1 : ve_Φ ((pp : K⸨X⸩) ^ 2) (pp : K⸨X⸩)⁻¹ = ve_tφ (pp ^ 2) := by
    have h := ve_Φ_dn (K := K) 1
    rw [one_mul] at h
    rw [h, ve_tφ]; simp only [one_pow, one_mul]
  have b2 : ve_Φ ((pp : K⸨X⸩) ^ 2) (-(pp : K⸨X⸩)⁻¹) = ve_tφb (pp ^ 2) := by
    rw [neg_eq_neg_one_mul, ve_Φ_dn, ve_tφb]
  have f1 := ve_Φ_fe (K := K) ((pp : K⸨X⸩) ^ 3)⁻¹
  have f2 := ve_Φ_fe (K := K) (-((pp : K⸨X⸩) ^ 3)⁻¹)
  have e1 : ((pp : K⸨X⸩) ^ 3)⁻¹ * pp ^ 4 = pp := by field_simp
  have e2 : ((pp : K⸨X⸩) ^ 3)⁻¹ * pp ^ 2 = (pp : K⸨X⸩)⁻¹ := by field_simp
  rw [neg_mul, neg_mul, e1, e2, a2, b2] at f2
  rw [e1, e2, a1, b1] at f1
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [f1]; field_simp; ring
  · rw [f2]; field_simp; ring

lemma ve_sign1 {J : K⸨X⸩} (hJ : J ^ 2 = -1) (ν : ℕ) :
    (1 + J) * J ^ ν = (-1) ^ (ν * (ν + 1) / 2) * (1 + J * (-1) ^ ν) := by
  induction ν using Nat.strong_induction_on with
  | _ ν ih =>
    rcases lt_or_ge ν 4 with hs | hs
    · interval_cases ν
      · simp
      · norm_num; linear_combination hJ
      · norm_num; linear_combination (1 + J) * hJ
      · norm_num; linear_combination (J ^ 2 + J - 1) * hJ
    · obtain ⟨t, rfl⟩ : ∃ t, ν = t + 4 := ⟨ν - 4, by omega⟩
      have h := ih t (by omega)
      have hT : (t + 4) * (t + 4 + 1) / 2 = t * (t + 1) / 2 + 2 * (2 * t + 5) := by
        rw [show (t + 4) * (t + 4 + 1) = t * (t + 1) + (2 * t + 5) * 2 * 2 by ring,
          Nat.add_mul_div_right _ _ two_pos]; ring
      have j4 : J ^ 4 = 1 := by linear_combination (J ^ 2 - 1) * hJ
      rw [hT, pow_add (-1 : K⸨X⸩) _ (2 * (2 * t + 5)), pow_mul, neg_one_sq, one_pow, mul_one,
        pow_add J, pow_add (-1 : K⸨X⸩) t 4, j4]
      norm_num
      linear_combination h

lemma ve_vq2 : Valued.v ((-(pp : K⸨X⸩) ^ 2) ^ 2) ≤ exp (-1) := by
  rw [neg_sq, ← pow_mul]; exact ve_v4

lemma ve_hasSum_ψ' {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (hq2 : Valued.v (q ^ 2) ≤ exp (-1))
    (c : ℕ → K⸨X⸩) (hc : ∀ n, Valued.v (c n) ≤ 1) :
    Summable fun n : ℕ ↦ c n * q ^ ((n + 1) * (n + 2) / 2) / ((q; q ^ 2)_(n + 1)) :=
  ve_summ hq hc (fun n ↦ ve_v_den hq hq2 _) fun n ↦ by have := (ve_tri_ge n).2; omega

/-- Lemma P93 (k = 1), the general form: `Φ₋(J·p^{1/2})·(1 + J) = ψ(−p) + J·ψ^♭(−p)` for any
`J` with `J² = −1`. -/
lemma ve_k1 {J : K⸨X⸩} (hJ : J ^ 2 = -1) :
    ve_Φ (-(pp : K⸨X⸩) ^ 2) (J * pp) * (1 + J) =
      ve_tψ (-(pp : K⸨X⸩) ^ 2) + J * ve_tψb (-(pp : K⸨X⸩) ^ 2) := by
  have h1 : HasSum (fun n : ℕ ↦ (-(pp : K⸨X⸩) ^ 2) ^ ((n + 1) * (n + 2) / 2) /
      ((-(pp : K⸨X⸩) ^ 2; (-(pp : K⸨X⸩) ^ 2) ^ 2)_(n + 1))) (ve_tψ (-(pp : K⸨X⸩) ^ 2)) :=
    ((ve_hasSum_ψ' ve_v2n ve_vq2 (fun _ ↦ (1 : K⸨X⸩)) fun _ ↦ by simp).congr
      fun n ↦ by simp).hasSum
  have h2 := (ve_hasSum_ψ' ve_v2n ve_vq2 (fun n ↦ (-1 : K⸨X⸩) ^ (n + 1))
    fun n ↦ (ve_v_sign _).le).hasSum
  have h3 := (ve_hasSum_Φ ve_v2n (J * pp)).mul_right (1 + J)
  refine h3.unique ((h1.add (h2.mul_left J)).congr_fun fun n ↦ ?_)
  rw [neg_sq, ← pow_mul, neg_pow, ← pow_mul, ve_two_div (n + 1)]
  have hs := ve_sign1 hJ (n + 1)
  rw [show n + 1 + 1 = n + 2 from rfl] at hs ⊢
  have epp : (pp : K⸨X⸩) ^ ((n + 1) * (n + 2)) = pp ^ ((n + 1) ^ 2) * pp ^ (n + 1) := by
    rw [← pow_add]; ring_nf
  rw [show 2 * 2 = 4 from rfl, mul_pow, epp]
  linear_combination ((pp : K⸨X⸩) ^ ((n + 1) ^ 2) * pp ^ (n + 1) /
    ((-(pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 4)_(n + 1))) * hs

lemma ve_one_add_ne {J : K⸨X⸩} (hJ : J ^ 2 = -1) (h2 : (2 : K⸨X⸩) ≠ 0) : 1 + J ≠ 0 := by
  intro h
  have : J = -1 := by linear_combination h
  rw [this] at hJ
  exact h2 (by linear_combination hJ)

/-- Lemma P93 (k = 1): `Φ₋(±i·p^{1/2}) = (ψ(−p) ± i·ψ^♭(−p))/(1 ± i)`.

Scope: formal, in `K⸨X⸩` with `p^{1/2} = X`; `i = I ∈ K` with `I² = −1` and `2 ≠ 0` in `K`.
Not included: the clause on the argument of `Φ₋`, which is about `u` (v110).
[formalises: v111 Lemma P93 (k = 1, values of Φ₋)] -/
theorem lemmaP93_k1 (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) :
    ve_Φ (-(pp : K⸨X⸩) ^ 2) (HahnSeries.C I * pp) = (ve_tψ (-(pp : K⸨X⸩) ^ 2) +
      HahnSeries.C I * ve_tψb (-(pp : K⸨X⸩) ^ 2)) / (1 + HahnSeries.C I) ∧
    ve_Φ (-(pp : K⸨X⸩) ^ 2) (-HahnSeries.C I * pp) = (ve_tψ (-(pp : K⸨X⸩) ^ 2) -
      HahnSeries.C I * ve_tψb (-(pp : K⸨X⸩) ^ 2)) / (1 - HahnSeries.C I) := by
  have hJ : (HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hJ' : (-HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [neg_sq, hJ]
  have h2' := V116.ve_two_ne h2
  constructor
  · rw [eq_div_iff (ve_one_add_ne hJ h2'), ve_k1 hJ]
  · rw [eq_div_iff (by rw [sub_eq_add_neg]; exact ve_one_add_ne hJ' h2'), sub_eq_add_neg,
      ve_k1 hJ', neg_mul, ← sub_eq_add_neg]

/-! ### `k = 2`: the relations at `N = 1` -/

section Rel

variable {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1))
include hq

lemma ve_vq_den (n : ℕ) : Valued.v ((-q; q)_n) = 1 :=
  ve_v_den (by rwa [Valuation.map_neg]) hq n

lemma ve_q_den_ne (n : ℕ) : ((-q; q)_n) ≠ 0 := fun h ↦ by
  have := ve_vq_den hq n; rw [h, map_zero] at this; exact zero_ne_one this

lemma ve_hasSum_X : HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2) / ((-q; q)_(2 * n))) (ve_tX q) :=
  (ve_summ hq (fun n ↦ (ve_v_sign n).le) (fun n ↦ ve_vq_den hq _) fun n ↦ by nlinarith).hasSum

lemma ve_hasSum_χ :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ ((n + 1) ^ 2) / ((-q; q)_(2 * n + 1))) (ve_tχ q) :=
  (ve_summ hq (fun n ↦ (ve_v_sign n).le) (fun n ↦ ve_vq_den hq _) fun n ↦ by nlinarith).hasSum

lemma ve_hasSum_X1 :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2 + n) / ((-q; q)_(2 * n))) (ve_tX1 q) :=
  (ve_summ hq (fun n ↦ (ve_v_sign n).le) (fun n ↦ ve_vq_den hq _) fun n ↦ by nlinarith).hasSum

lemma ve_hasSum_χ1 :
    HasSum (fun n : ℕ ↦ (-1) ^ n * q ^ (n ^ 2 + n) / ((-q; q)_(2 * n + 1))) (ve_tχ1 q) :=
  (ve_summ hq (fun n ↦ (ve_v_sign n).le) (fun n ↦ ve_vq_den hq _) fun n ↦ by nlinarith).hasSum

omit hq in
lemma ve_den_succ (n : ℕ) : ((-q; q)_(n + 1)) = ((-q; q)_n) * (1 + q ^ (n + 1)) := by
  rw [qPochhammer_succ']; ring

/-- `Σ (−1)^l q^{l²}/(−q; q)_{2l+1} = X(q) − χ(q)`. -/
lemma ve_rel_X : HasSum (fun l : ℕ ↦ (-1) ^ l * q ^ (l ^ 2) / ((-q; q)_(2 * l + 1)))
    (ve_tX q - ve_tχ q) := by
  refine ((ve_hasSum_X hq).sub (ve_hasSum_χ hq)).congr_fun fun l ↦ ?_
  have h1 := ve_q_den_ne hq (2 * l)
  have h2 := ve_q_den_ne hq (2 * l + 1)
  rw [ve_den_succ] at h2 ⊢
  have h3 := right_ne_zero_of_mul h2
  field_simp
  ring

/-- `Σ (−1)^l q^{l²−l}/(−q; q)_{2l} = 2 − χ₁(q) − X₁(q)`. -/
lemma ve_rel_X1 : HasSum (fun l : ℕ ↦ (-1) ^ l * q ^ (l ^ 2 - l) / ((-q; q)_(2 * l)))
    (2 - ve_tχ1 q - ve_tX1 q) := by
  set a : ℕ → K⸨X⸩ := fun l ↦ (-1) ^ l * q ^ (l ^ 2 - l) / ((-q; q)_(2 * l))
  set b : ℕ → K⸨X⸩ := fun n ↦ (-1) ^ n * q ^ (n ^ 2 + n) / ((-q; q)_(2 * n))
  have hab : HasSum (fun l ↦ a l + b l) (2 - ve_tχ1 q) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.range_one, Finset.sum_singleton, a, b]
    norm_num
    refine ((ve_hasSum_χ1 hq).neg).congr_fun fun m ↦ ?_
    have h1 := ve_q_den_ne hq (2 * m + 1)
    have h2 := ve_q_den_ne hq (2 * m + 1 + 1)
    have e1 : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by
      rw [show (m + 1) ^ 2 = m ^ 2 + m + (m + 1) by ring, Nat.add_sub_cancel]
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, e1, ve_den_succ] at *
    have h3 := right_ne_zero_of_mul h2
    field_simp
    ring
  refine (hab.sub (ve_hasSum_X1 hq)).congr_fun fun l ↦ ?_
  simp only [a, b]
  ring

end Rel

/-! ### `k = 2`: the series `𝔇` and its even and odd parts -/

/-- `𝔇(Y) = Σ_n Q̃^{n(n+1)/4}Yⁿ/(−Q̃; Q̃)_n` with `Q̃ = s⁴`. -/
noncomputable def ve_D (Y : K⸨X⸩) : K⸨X⸩ :=
  ∑' n : ℕ, (pp : K⸨X⸩) ^ (n * (n + 1)) * Y ^ n / ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_n)

/-- `D_e = Σ_l (−1)^l Q̃^{l²+l−2Nl}/(−Q̃; Q̃)_{2l}`. -/
noncomputable def ve_DE (N : ℕ) : K⸨X⸩ :=
  ∑' l : ℕ, (-1) ^ l * (pp : K⸨X⸩) ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) /
    ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_(2 * l))

/-- `D_o = Q̃^{3/4−N}·Σ_l (−1)^l Q̃^{l²+2l−2Nl}/(−Q̃; Q̃)_{2l+1}`. -/
noncomputable def ve_DO (N : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ ((3 : ℤ) - 4 * N) * ∑' l : ℕ, (-1) ^ l *
    (pp : K⸨X⸩) ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) /
      ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_(2 * l + 1))

lemma ve_v4n : Valued.v (-(pp : K⸨X⸩) ^ 4) ≤ exp (-1) := by
  rw [Valuation.map_neg]; exact ve_v4

lemma ve_summ_z (A : ℤ) (d : ℕ → K⸨X⸩) (hd : ∀ l, Valued.v (d l) = 1) :
    Summable fun l : ℕ ↦ (-1) ^ l * (pp : K⸨X⸩) ^ (4 * ((l : ℤ) ^ 2 + A * l)) / d l :=
  LaurentSeries.summable_of_valuation_le ((4 * A - 1) ^ 2) fun l ↦ by
    rw [map_div₀, hd, div_one, map_mul, ve_v_sign, one_mul, map_zpow₀, v_pp, ← exp_zsmul,
      exp_le_exp, smul_eq_mul]
    nlinarith [sq_nonneg ((4 * A - 1) + 2 * l), sq_nonneg (l : ℤ)]

lemma ve_hasSum_D (Y : K⸨X⸩) : HasSum (fun n : ℕ ↦ (pp : K⸨X⸩) ^ (n * (n + 1)) * Y ^ n /
    ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_n)) (ve_D Y) := by
  obtain ⟨m, hm⟩ := V113.ve_exists_bound Y
  refine (LaurentSeries.summable_of_valuation_le ((m : ℤ) ^ 2) fun n ↦ ?_).hasSum
  rw [map_div₀, ve_v_den ve_v4n ve_v4, div_one, map_mul, v_pp_pow, map_pow]
  calc _ ≤ exp (-((n * (n + 1) : ℕ) : ℤ)) * exp (m : ℤ) ^ n := by gcongr
    _ ≤ _ := by
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      push_cast
      nlinarith [sq_nonneg ((n : ℤ) - m), (Nat.cast_nonneg n : (0 : ℤ) ≤ n)]

lemma ve_hasSum_DE (N : ℕ) : HasSum (fun l : ℕ ↦ (-1) ^ l *
    (pp : K⸨X⸩) ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) /
      ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_(2 * l))) (ve_DE N) :=
  ((ve_summ_z (1 - 2 * N) _ fun l ↦ ve_v_den ve_v4n ve_v4 _).congr fun l ↦ by
    congr 3; ring).hasSum

lemma ve_hasSum_DO (N : ℕ) : HasSum (fun l : ℕ ↦ (pp : K⸨X⸩) ^ ((3 : ℤ) - 4 * N) * ((-1) ^ l *
    (pp : K⸨X⸩) ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) /
      ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_(2 * l + 1)))) (ve_DO N) :=
  ((ve_summ_z (2 - 2 * N) _ fun l ↦ ve_v_den ve_v4n ve_v4 _).congr fun l ↦ by
    congr 3; ring).hasSum.mul_left _

lemma ve_zpl (z : ℤ) (l : ℕ) : ((pp : K⸨X⸩) ^ z) ^ l = pp ^ (z * l) := by
  rw [← zpow_natCast, ← zpow_mul]

lemma ve_zadd (a : ℕ) (z : ℤ) : (pp : K⸨X⸩) ^ a * pp ^ z = pp ^ ((a : ℤ) + z) := by
  rw [← zpow_natCast, ← zpow_add₀ pp_ne_zero]

/-- Lemma P93 (k = 2), the splitting: at `Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}`,
`𝔇(σỸ₀) = D_e − σi(−1)ʲD_o` for `σ = ±1` (`𝔇_± = D_e ∓ i(−1)ʲD_o`). -/
lemma ve_k2_split {J : K⸨X⸩} (hJ : J ^ 2 = -1) (j : ℤ) (N : ℕ) {σ : K⸨X⸩} (hσ : σ ^ 2 = 1) :
    ve_D (σ * (-J * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N))) =
      ve_DE N - σ * J * (-1) ^ j * ve_DO N := by
  set Y := σ * (-J * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N)) with hYd
  have he : ((-1 : K⸨X⸩) ^ j) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num
  have hY2 : Y ^ 2 = -(pp : K⸨X⸩) ^ ((2 : ℤ) - 8 * N) := by
    have : ((pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N)) ^ 2 = pp ^ ((2 : ℤ) - 8 * N) := by
      rw [ve_zpl]; congr 1; push_cast; ring
    rw [hYd, mul_pow, mul_pow, mul_pow, neg_sq, hσ, hJ, he, this]; ring
  have hD := ve_hasSum_D Y
  refine hD.unique (HasSum.even_add_odd ((ve_hasSum_DE N).congr_fun fun l ↦ ?_)
    (((ve_hasSum_DO N).mul_left (-(σ * J * (-1) ^ j))).congr_fun fun l ↦ ?_)) |>.trans
    (by ring)
  · rw [pow_mul Y 2 l, hY2, neg_pow, ve_zpl]
    have key : (pp : K⸨X⸩) ^ (2 * l * (2 * l + 1)) * pp ^ (((2 : ℤ) - 8 * N) * l) =
        pp ^ (4 * ((l : ℤ) ^ 2 + l - 2 * N * l)) := by
      rw [ve_zadd]; congr 1; push_cast; ring
    rw [← key]; ring
  · rw [pow_succ Y, pow_mul Y 2 l, hY2, neg_pow, ve_zpl, hYd]
    have key : (pp : K⸨X⸩) ^ ((2 * l + 1) * (2 * l + 1 + 1)) * pp ^ (((2 : ℤ) - 8 * N) * l) *
        pp ^ ((1 : ℤ) - 4 * N) = pp ^ ((3 : ℤ) - 4 * N) *
          pp ^ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * N * l)) := by
      rw [ve_zadd, ← zpow_add₀ pp_ne_zero, ← zpow_add₀ pp_ne_zero]; congr 1; push_cast; ring
    linear_combination (-σ * J * (-1) ^ j * (-1) ^ l /
      ((-(pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_(2 * l + 1))) * key

lemma ve_q4e (k : ℕ) (z : ℤ) (h : 4 * (k : ℤ) = z) : ((pp : K⸨X⸩) ^ 4) ^ k = pp ^ z := by
  rw [← h, ← pow_mul, ← zpow_natCast]; push_cast; rfl

lemma ve_DE0 : ve_DE (K := K) 0 = ve_tX1 (pp ^ 4) :=
  (ve_hasSum_DE 0).unique ((ve_hasSum_X1 ve_v4).congr_fun fun l ↦ by
    rw [ve_q4e _ (4 * ((l : ℤ) ^ 2 + l - 2 * ((0 : ℕ) : ℤ) * l)) (by push_cast; ring)])

lemma ve_DO0 : ve_DO (K := K) 0 = (pp : K⸨X⸩)⁻¹ * ve_tχ (pp ^ 4) :=
  (ve_hasSum_DO 0).unique (((ve_hasSum_χ ve_v4).mul_left _).congr_fun fun l ↦ by
    rw [ve_q4e _ (4 * ((l : ℤ) ^ 2 + 2 * l) + 4) (by push_cast; ring), zpow_add₀ pp_ne_zero,
      ← zpow_neg_one, show (3 : ℤ) - 4 * ((0 : ℕ) : ℤ) = -1 + 4 by norm_num,
      zpow_add₀ pp_ne_zero]
    push_cast
    ring_nf)

lemma ve_DE1 : ve_DE (K := K) 1 = 2 - ve_tχ1 (pp ^ 4) - ve_tX1 (pp ^ 4) :=
  (ve_hasSum_DE 1).unique ((ve_rel_X1 ve_v4).congr_fun fun l ↦ by
    rw [ve_q4e _ (4 * ((l : ℤ) ^ 2 + l - 2 * ((1 : ℕ) : ℤ) * l))
      (by rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero l)]; push_cast; ring)])

lemma ve_DO1 : ve_DO (K := K) 1 = (pp : K⸨X⸩)⁻¹ * (ve_tX (pp ^ 4) - ve_tχ (pp ^ 4)) :=
  (ve_hasSum_DO 1).unique (((ve_rel_X ve_v4).mul_left _).congr_fun fun l ↦ by
    rw [ve_q4e _ (4 * ((l : ℤ) ^ 2 + 2 * l - 2 * ((1 : ℕ) : ℤ) * l)) (by push_cast; ring),
      show (3 : ℤ) - 4 * ((1 : ℕ) : ℤ) = -1 by norm_num, zpow_neg_one])

/-- Lemma P93 (k = 2): with `Ỹ₀ = −i(−1)ʲQ̃^{1/4−N}`, `𝔇_± = 𝔇(±Ỹ₀) = D_e ∓ i(−1)ʲD_o`;
for `N = 0`: `D_e = X₁(Q̃)`, `D_o = Q̃^{−1/4}χ(Q̃)`; for `N = 1`: `D_e = 2 − χ₁(Q̃) − X₁(Q̃)`,
`D_o = Q̃^{−1/4}(X(Q̃) − χ(Q̃))`.

Scope: formal, in `K⸨X⸩` with `Q̃^{1/4} = X`; `i = I ∈ K` with `I² = −1`; `j ∈ ℤ`, `N ∈ ℕ`.
Not included: the formula for `𝒞₂(u_{j,0})`, which rests on the derivation (C₂) of v110.
[formalises: v111 Lemma P93 (k = 2, series identities)] -/
theorem lemmaP93_k2 (I : K) (hI : I ^ 2 = -1) (j : ℤ) (N : ℕ) :
    ve_D (-HahnSeries.C I * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N)) =
      ve_DE N - HahnSeries.C I * (-1) ^ j * ve_DO N ∧
    ve_D (-(-HahnSeries.C I * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N))) =
      ve_DE N + HahnSeries.C I * (-1) ^ j * ve_DO N ∧
    ve_DE (K := K) 0 = ve_tX1 (pp ^ 4) ∧
    ve_DO (K := K) 0 = (pp : K⸨X⸩)⁻¹ * ve_tχ (pp ^ 4) ∧
    ve_DE (K := K) 1 = 2 - ve_tχ1 (pp ^ 4) - ve_tX1 (pp ^ 4) ∧
    ve_DO (K := K) 1 = (pp : K⸨X⸩)⁻¹ * (ve_tX (pp ^ 4) - ve_tχ (pp ^ 4)) := by
  have hJ : (HahnSeries.C I : K⸨X⸩) ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have h1 := ve_k2_split hJ j N (σ := 1) (by norm_num)
  have h2 := ve_k2_split hJ j N (σ := -1) (by norm_num)
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  refine ⟨h1.trans (by ring), h2.trans (by ring), ve_DE0, ve_DO0, ve_DE1, ve_DO1⟩

/-- **v111 Lemma P93**, its series identities: the parts `k = 2`, `k = 3`, `k = 1` together.

Scope: formal, in `K⸨X⸩` with `Q̃^{1/4} = X` (so `p^{1/2} = X`); `i = I ∈ K` with `I² = −1`
and `2 ≠ 0` in `K`. Not included: the formula for `𝒞₂(u_{j,0})` (it rests on the derivation
(C₂) of v110) and the clauses on the arguments of `Φ_±` at `u_{j,N}`.
[formalises: v111 Lemma P93 (series identities)] -/
theorem lemmaP93 (I : K) (hI : I ^ 2 = -1) (h2 : (2 : K) ≠ 0) (j : ℤ) (N : ℕ) :
    (ve_D (-HahnSeries.C I * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N)) =
      ve_DE N - HahnSeries.C I * (-1) ^ j * ve_DO N ∧
    ve_D (-(-HahnSeries.C I * (-1) ^ j * (pp : K⸨X⸩) ^ ((1 : ℤ) - 4 * N))) =
      ve_DE N + HahnSeries.C I * (-1) ^ j * ve_DO N ∧
    ve_DE (K := K) 0 = ve_tX1 (pp ^ 4) ∧
    ve_DO (K := K) 0 = (pp : K⸨X⸩)⁻¹ * ve_tχ (pp ^ 4) ∧
    ve_DE (K := K) 1 = 2 - ve_tχ1 (pp ^ 4) - ve_tX1 (pp ^ 4) ∧
    ve_DO (K := K) 1 = (pp : K⸨X⸩)⁻¹ * (ve_tX (pp ^ 4) - ve_tχ (pp ^ 4))) ∧
    (ve_Φ ((pp : K⸨X⸩) ^ 2) pp = ve_tψ (pp ^ 2) ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) (-pp) = ve_tψb (pp ^ 2) ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) ((pp : K⸨X⸩) ^ 3)⁻¹ =
      (1 + ve_tφ (pp ^ 2) + ve_tψ (pp ^ 2)) / (pp : K⸨X⸩) ^ 2 ∧
    ve_Φ ((pp : K⸨X⸩) ^ 2) (-((pp : K⸨X⸩) ^ 3)⁻¹) =
      (ve_tψb (pp ^ 2) - 1 - ve_tφb (pp ^ 2)) / (pp : K⸨X⸩) ^ 2) ∧
    (ve_Φ (-(pp : K⸨X⸩) ^ 2) (HahnSeries.C I * pp) = (ve_tψ (-(pp : K⸨X⸩) ^ 2) +
      HahnSeries.C I * ve_tψb (-(pp : K⸨X⸩) ^ 2)) / (1 + HahnSeries.C I) ∧
    ve_Φ (-(pp : K⸨X⸩) ^ 2) (-HahnSeries.C I * pp) = (ve_tψ (-(pp : K⸨X⸩) ^ 2) -
      HahnSeries.C I * ve_tψb (-(pp : K⸨X⸩) ^ 2)) / (1 - HahnSeries.C I)) :=
  ⟨lemmaP93_k2 I hI j N, lemmaP93_k3, lemmaP93_k1 I hI h2⟩

end MockTheta.V111
