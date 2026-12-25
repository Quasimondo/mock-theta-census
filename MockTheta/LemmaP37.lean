module

public import MockTheta.LemmaP36
import Mathlib.Tactic

/-!
# Lemma P37 (v73): `ν₀ = (Q;Q²)∞·h_e`, `ν₁ = (Q;Q²)∞·Q^{−1/4}h′_o`

Notation of v73: `ν_i = N_i[1] = Σ_{j≥0} (−1)ʲQ^{j²+ij}/(Q;Q)_j`; `h_e`, `h′_o` and
`U₊ = (h_e, −Q^{3/4}h′_o)` of v72 (`MockTheta.V72`). The proof is v73's: write
`(Q;Q²)∞/(Q;Q²)_{k+b} = (Q^{2k+2b+1};Q²)∞` by Euler's identity in the base `Q²`, regroup the
double sum by `n = k + m`, and use the finite identity (RS) `Σ_k [n; k]_{Q²}Qᵏ = (−Q;Q)_n`.

The core statement `nu_eq` is for any `Q` in the Laurent series over a field `K` with
`v(Q) ≤ exp(−1)` (no negative powers, no constant term); `lemmaP37` specialises it to
`Q = pp⁴` of v72. The analytic statement for complex `|Q| < 1` is not formalised.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V73

open Theorem31 PropN V61 V72

/-! ## Finite parts -/

section Finite

variable {R : Type*} [CommRing R] (q : R)

/-- (RS) of v73 and its mirror: `Σ_k [n; k]_{q²}qᵏ = Σ_k [n; k]_{q²}q^{n−k} = (−q;q)_n`. -/
theorem sum_qChoose_sq_pow (n : ℕ) :
    ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ k = (-q; q)_n ∧
      ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ (n - k) = (-q; q)_n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have eA : ∑ k ∈ range (n + 1 + 1), qChoose (q ^ 2) (n + 1) k * q ^ k =
        ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ k +
          q ^ (n + 1) * ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ (n - k) := by
      rw [sum_qChoose_succ_mul', mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by rw [mem_range] at hk; omega⟩
      rw [Nat.add_sub_cancel_left]
      ring
    have eB : ∑ k ∈ range (n + 1 + 1), qChoose (q ^ 2) (n + 1) k * q ^ (n + 1 - k) =
        ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ (n - k) +
          q ^ (n + 1) * ∑ k ∈ range (n + 1), qChoose (q ^ 2) n k * q ^ k := by
      rw [sum_qChoose_succ_mul, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by rw [mem_range] at hk; omega⟩
      rw [show k + j + 1 - (k + 1) = j by omega, show k + j + 1 - k = j + 1 by omega,
        Nat.add_sub_cancel_left]
      ring
    have e : (-q; q)_(n + 1) = (-q; q)_n + q ^ (n + 1) * (-q; q)_n := by
      rw [qPochhammer_succ']; ring
    exact ⟨by rw [eA, hA, hB, e], by rw [eB, hA, hB, e]⟩

lemma qPoch_sq_split (n : ℕ) : (q ^ 2; q ^ 2)_n = (q; q)_n * (-q; q)_n := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih => rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih]; ring

lemma qPoch_even (j : ℕ) : (q; q)_(2 * j) = (q; q ^ 2)_j * (q ^ 2; q ^ 2)_j := by
  induction j with
  | zero => simp [qPochhammer_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ', ih,
      qPochhammer_succ', qPochhammer_succ']
    ring

lemma qPoch_split (b j : ℕ) (hb : b ≤ 1) :
    (q; q)_(2 * j + b) = (q; q ^ 2)_(j + b) * (q ^ 2; q ^ 2)_j := by
  interval_cases b
  · exact qPoch_even q j
  · rw [qPochhammer_succ', qPoch_even q j, qPochhammer_succ' (n := j) (q := q ^ 2)]; ring

end Finite

/-! ## Valuations -/

variable {K : Type*} [Field K] {Q : K⸨X⸩}

lemma v_pow_le (hQ : Valued.v Q ≤ exp (-1)) (n : ℕ) : Valued.v (Q ^ n) ≤ exp (-(n : ℤ)) := by
  rw [map_pow]
  calc Valued.v Q ^ n ≤ exp (-1) ^ n := pow_le_pow_left₀ zero_le hQ n
    _ = exp (-(n : ℤ)) := by rw [← exp_nsmul]; simp

lemma v_lt_one (hQ : Valued.v Q ≤ exp (-1)) : Valued.v Q < 1 :=
  hQ.trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)

lemma v_sq_lt_one (hQ : Valued.v Q ≤ exp (-1)) : Valued.v (Q ^ 2) < 1 :=
  (v_pow_le hQ 2).trans_lt (by rw [← exp_zero, exp_lt_exp]; norm_num)

lemma isTopNil_of_v (hQ : Valued.v Q ≤ exp (-1)) : IsTopologicallyNilpotent Q := by
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  refine (v_pow_le hQ n).trans (exp_le_exp.mpr ?_)
  have := Int.self_le_toNat D
  omega

/-! ## The identity -/

/-- `ν_i = N_i[1] = Σ_{j≥0} (−1)ʲQ^{j²+ij}/(Q;Q)_j` (v73). -/
noncomputable def nu (Q : K⸨X⸩) (i : ℕ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * Q ^ (j ^ 2 + i * j) / (Q; Q)_j

lemma finite_id (hQ : Valued.v Q ≤ exp (-1)) (n : ℕ) :
    ∑ x ∈ antidiagonal n, Q ^ x.1 / ((Q ^ 2; Q ^ 2)_x.1 * (Q ^ 2; Q ^ 2)_x.2) = 1 / (Q; Q)_n := by
  have h2 := v_sq_lt_one hQ
  have hP : ∀ m, (Q ^ 2; Q ^ 2)_m ≠ 0 := qPoch_ne_zero' h2 h2.le
  have hQn : (Q; Q)_n ≠ 0 := qPoch_ne_zero' (v_lt_one hQ) (v_lt_one hQ).le n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : ∀ k ∈ range (n + 1), Q ^ k / ((Q ^ 2; Q ^ 2)_k * (Q ^ 2; Q ^ 2)_(n - k)) =
      qChoose (Q ^ 2) n k * Q ^ k / (Q ^ 2; Q ^ 2)_n := by
    intro k hk
    rw [mem_range] at hk
    rw [div_eq_div_iff (mul_ne_zero (hP k) (hP (n - k))) (hP n),
      ← qChoose_mul_qPochhammer_mul_qPochhammer (q := Q ^ 2) (show k ≤ n by omega)]
    ring
  rw [sum_congr rfl e, ← sum_div, (sum_qChoose_sq_pow Q n).1, qPoch_sq_split]
  have hm : (-Q; Q)_n ≠ 0 := by
    intro h
    apply hP n
    rw [qPoch_sq_split, h, mul_zero]
  field_simp

/-- `(Q;Q²)∞·Σ_k (−1)ᵏQ^{k²+k}/(Q;Q)_{2k+b} = ν_b` for `b ∈ {0, 1}`. -/
theorem nu_eq (hQ : Valued.v Q ≤ exp (-1)) (b : ℕ) (hb : b ≤ 1) :
    (Q; Q ^ 2)_∞ * ∑' k : ℕ, (-1) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b) = nu Q b := by
  have hq1 := v_lt_one hQ
  have hq2 := v_sq_lt_one hQ
  have hn2 : IsTopologicallyNilpotent (Q ^ 2) := isTopNil_of_v (by
    refine (v_pow_le hQ 2).trans (exp_le_exp.mpr ?_); norm_num)
  have hP : ∀ m, (Q ^ 2; Q ^ 2)_m ≠ 0 := qPoch_ne_zero' hq2 hq2.le
  have hO : ∀ m, (Q; Q ^ 2)_m ≠ 0 := qPoch_ne_zero' hq1 hq2.le
  have hQQ : ∀ m, (Q; Q)_m ≠ 0 := qPoch_ne_zero' hq1 hq1.le
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ (-1) ^ (x.1 + x.2) *
      Q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) /
        ((Q ^ 2; Q ^ 2)_x.1 * (Q ^ 2; Q ^ 2)_x.2) with hF
  -- rows: Euler's identity in the base `Q²`
  have hrow : ∀ k : ℕ, HasSum (fun m ↦ F (k, m))
      ((Q; Q ^ 2)_∞ * ((-1) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b))) := by
    intro k
    have hE := (hasSum_qPochhammerInf_neg (-(Q * (Q ^ 2) ^ (k + b))) hn2).mul_left
      ((-1) ^ k * Q ^ (k ^ 2 + k) / (Q ^ 2; Q ^ 2)_k)
    rw [neg_neg] at hE
    have hA : (Q; Q ^ 2)_∞ * ((-1) ^ k * Q ^ (k ^ 2 + k) / (Q; Q)_(2 * k + b)) =
        (-1) ^ k * Q ^ (k ^ 2 + k) / (Q ^ 2; Q ^ 2)_k * (Q * (Q ^ 2) ^ (k + b); Q ^ 2)_∞ := by
      rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (k + b) hn2, qPoch_split Q b k hb]
      have := hO (k + b)
      have := hP k
      field_simp
    rw [hA]
    convert hE using 2 with m
    rw [qPochhammerInfInner, bInv_eq_inv (hP m), hF]
    dsimp only
    have hc := two_mul_choose_two m
    have e1 : (-(Q * (Q ^ 2) ^ (k + b))) ^ m * (Q ^ 2) ^ m.choose 2 =
        (-1) ^ m * Q ^ (m ^ 2 + 2 * k * m + 2 * b * m) := by
      rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
      congr 2
      rw [← hc]; ring
    rw [e1, pow_add (-1 : K⸨X⸩)]
    have := hP k
    have := hP m
    field_simp
    ring_nf
  -- the double sum is summable
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    rw [hF]
    dsimp only
    rw [map_div₀, map_mul, map_mul, v_qPoch hq2 hq2.le, v_qPoch hq2 hq2.le, mul_one, div_one,
      map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
    refine (v_pow_le hQ _).trans (exp_le_exp.mpr ?_)
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have h4 : ((D.toNat : ℕ) : ℤ) ≤ x.1 + x.2 := by exact_mod_cast hx
    push_cast
    nlinarith
  have h1 := hD.hasSum.prod_fiberwise hrow
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun n ↦ Finset.hasSum (antidiagonal n) fun x ↦ F x
  -- the antidiagonals
  have hanti : ∀ n : ℕ, ∑ x ∈ antidiagonal n, F x = (-1) ^ n * Q ^ (n ^ 2 + b * n) / (Q; Q)_n := by
    intro n
    have e : ∀ x ∈ antidiagonal n, F x = (-1) ^ n * Q ^ (n ^ 2 + b * n) *
        (Q ^ (if b = 0 then x.1 else x.2) / ((Q ^ 2; Q ^ 2)_x.1 * (Q ^ 2; Q ^ 2)_x.2)) := by
      intro x hx
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [hF]
      dsimp only
      subst hx
      have ex : Q ^ (x.1 ^ 2 + x.1 + x.2 ^ 2 + 2 * x.1 * x.2 + 2 * b * x.2) =
          Q ^ ((x.1 + x.2) ^ 2 + b * (x.1 + x.2)) * Q ^ (if b = 0 then x.1 else x.2) := by
        rw [← pow_add]
        congr 1
        interval_cases b <;> simp <;> ring
      rw [ex]
      ring
    rw [sum_congr rfl e, ← mul_sum]
    have hs : ∑ x ∈ antidiagonal n, Q ^ (if b = 0 then x.1 else x.2) /
        ((Q ^ 2; Q ^ 2)_x.1 * (Q ^ 2; Q ^ 2)_x.2) = 1 / (Q; Q)_n := by
      rw [← finite_id hQ n]
      interval_cases b
      · simp
      · simp only [one_ne_zero, ↓reduceIte]
        rw [← Finset.Nat.sum_antidiagonal_swap]
        exact sum_congr rfl fun x _ ↦ by simp [mul_comm]
    rw [hs, mul_one_div]
  simp only [hanti] at h2
  rw [nu, ← tsum_mul_left, h1.tsum_eq, ← h2.tsum_eq]

/-- **Lemma P37** (v73): `ν₀ = (Q;Q²)∞·h_e` and `ν₁ = (Q;Q²)∞·Q^{−1/4}h′_o`; so
`𝐧 = (ν₀, −Qν₁) = (Q;Q²)∞·U₊` with `U₊ = (h_e, −Q^{3/4}h′_o)`.

Scope: Laurent series in `Q^{1/4}` (`pp`, `Q = pp⁴`) over a field `K` (`X`-adic topology),
`ν_i = Σ_j (−1)ʲQ^{j²+ij}/(Q;Q)_j` (`nu`); the core identity `nu_eq` holds for any `Q` with
`v(Q) ≤ exp(−1)`; no hypotheses beyond the addendum's; the analytic statement for complex
`|Q| < 1` follows by absolute convergence; not formalised.

[formalises: v73 Lemma P37] -/
theorem lemmaP37 :
    nu ((pp : K⸨X⸩) ^ 4) 0 = ((pp : K⸨X⸩) ^ 4; pp ^ 8)_∞ * he ∧
      nu ((pp : K⸨X⸩) ^ 4) 1 = ((pp : K⸨X⸩) ^ 4; pp ^ 8)_∞ * (pp ^ (-1 : ℤ) * hpo) ∧
      (nu ((pp : K⸨X⸩) ^ 4) 0, -(pp ^ 4 * nu ((pp : K⸨X⸩) ^ 4) 1)) =
        (((pp : K⸨X⸩) ^ 4; pp ^ 8)_∞ * he,
          ((pp : K⸨X⸩) ^ 4; pp ^ 8)_∞ * (-(pp ^ 3 * hpo))) := by
  have hQ : Valued.v ((pp : K⸨X⸩) ^ 4) ≤ exp (-1) := by
    rw [v_pp_pow, exp_le_exp]; norm_num
  have h8 : ((pp : K⸨X⸩) ^ 4) ^ 2 = pp ^ 8 := by rw [← pow_mul]
  have e0 := nu_eq hQ 0 (by norm_num)
  have e1 := nu_eq hQ 1 le_rfl
  rw [h8] at e0 e1
  have hE : ∑' k : ℕ, (-1) ^ k * ((pp : K⸨X⸩) ^ 4) ^ (k ^ 2 + k) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 0) = he :=
    tsum_congr fun k ↦ by rw [← pow_mul, add_zero]; ring_nf
  have hO : ∑' k : ℕ, (-1) ^ k * ((pp : K⸨X⸩) ^ 4) ^ (k ^ 2 + k) /
      ((pp : K⸨X⸩) ^ 4; pp ^ 4)_(2 * k + 1) = pp ^ (-1 : ℤ) * hpo := by
    rw [hpo, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have e : (pp : K⸨X⸩) ^ (-1 : ℤ) * pp ^ ((2 * k + 1) ^ 2) = pp ^ (4 * (k ^ 2 + k)) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (pp_ne_zero (K := K))]
      congr 1
      push_cast
      ring
    rw [← pow_mul, ← e]
    ring
  rw [hE] at e0
  rw [hO] at e1
  have hp3 : (pp : K⸨X⸩) ^ 4 * (pp ^ (-1 : ℤ) * hpo) = pp ^ 3 * hpo := by
    rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ (pp_ne_zero (K := K))]
    norm_num
  refine ⟨e0.symm, e1.symm, ?_⟩
  rw [← e0, ← e1, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [← hp3]
  ring

end MockTheta.V73
