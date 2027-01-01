module

public import MockTheta.N74JBetaM
public import MockTheta.N73AObsM2
import Mathlib.Tactic

/-!
# v113 Observation M21: the product formula for `β₊`

Formal setting of `MockTheta/V113P94.lean`: `p = X` (`pp`) in `K⸨X⸩`, `Q = p²`,
`β₊ = Σ_l p^{l²+3l+1}(−p²; p²)_l/(p²; p²)_{2l+1}` (`V113.ve_β 1`). Then (`n74_j_beta_plus`)

  `β₊ · Π_{m ≢ 0, ±4 (mod 14)} (Q^m; Q¹⁴)_∞ · (Q⁵; Q¹⁴)_∞(Q⁹; Q¹⁴)_∞ = Q^{1/2} = p`,

that is `β₊ = Q^{1/2}/[Π_{m≢0,±4 (14)} (1 − Q^m) · Π_{m≡±5 (14)} (1 − Q^m)]`.

Proof. `β₊ = p·Σ_n (−Q; Q)_nQ^{n(n+1)/2}β_n` with the Bailey pair `β_n = Qⁿ/(Q; Q)_{2n+1}`
relative to `Q` of `MockTheta/N74JPair.lean`. Bailey's lemma with `ρ₁ = −Q`, `ρ₂ → ∞`
(`n74_j_transferP`) gives `β₊ = p·((−Q; Q)_∞/(Q; Q)_∞)·Σ_{s∈ℤ} Q^{s(s+1)/2}c(s)` and
`Σ_{s∈ℤ} Q^{s(s+1)/2}c(s) = Σ_{m∈ℤ} (Q^{(21m²+11m)/2} − Q^{(21m²+17m+2)/2})`, which is the
quintuple product (`QSeries.Identities.hasSum_quintuple`, `q = Q⁷`, `z = Q⁻³`)
`(Q⁷; Q⁷)_∞(Q⁴; Q⁷)_∞(Q³; Q⁷)_∞(Q; Q¹⁴)_∞(Q¹³; Q¹⁴)_∞`. The rest is splitting the products into the
classes mod `28` in `p` (`qPochhammerInf_eq_prod_range`).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities MockTheta.N73

variable {K : Type*} [Field K]

/-- `F(s) = p^{s(s+1)}c(s) = Q^{s(s+1)/2}c(s)` on `ℤ`. -/
noncomputable def n74_j_F (s : ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (s * (s + 1)) * N74.n74_j_c ((pp : K⸨X⸩) ^ 2) s

lemma n74_j_summable_v {f : ℤ → K⸨X⸩} (e : ℤ → ℤ) (C : ℤ)
    (hf : ∀ n, Valued.v (f n) ≤ exp (-(e n))) (he : ∀ n, |n| ≤ e n + C) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | e n < D}.Finite := by
    refine (Set.finite_Icc (-(D + C)) (D + C)).subset fun n hn ↦ ?_
    simp only [Set.mem_setOf_eq] at hn
    obtain ⟨h1, h2⟩ := abs_le.mp (show |n| ≤ D + C by linarith [he n])
    exact ⟨h1, h2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [Set.mem_setOf_eq, not_lt] at hn
  exact (hf n).trans (by rw [exp_le_exp]; omega)

lemma n74_j_abs_le (n : ℤ) : |n| ≤ n * (n + 1) + 1 := by
  rcases le_total 0 n with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (n + 1)]

lemma n74_j_summable_F : Summable (n74_j_F (K := K)) :=
  n74_j_summable_v (fun s ↦ s * (s + 1)) 1 (fun s ↦ by
    rw [n74_j_F, map_mul, V61.v_pp_zpow]
    calc _ ≤ exp (-(s * (s + 1))) * 1 := by gcongr; exact n74_j_v_c s
      _ = _ := mul_one _) n74_j_abs_le

lemma n74_j_F_pair (r : ℕ) :
    ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * (N74.n74_j_c (pp ^ 2) r +
      N74.n74_j_c (pp ^ 2) (-1 - r)) = n74_j_F r + n74_j_F (-((r : ℤ) + 1)) := by
  have h : ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) = pp ^ ((r : ℤ) * (r + 1)) := by
    rw [← pow_mul, show 2 * (r + 1).choose 2 = r ^ 2 + r from n74_i_ch2 r,
      n74_j_ppz (r ^ 2 + r) _ (by push_cast; ring)]
  rw [h, n74_j_F, n74_j_F, show -((r : ℤ) + 1) = -1 - r by ring,
    show (-1 - (r : ℤ)) * (-1 - r + 1) = r * (r + 1) by ring]
  ring

lemma n74_j_F0 (m : ℤ) : n74_j_F (K := K) (3 * m) = pp ^ (21 * m ^ 2 + 11 * m) := by
  rw [n74_j_F, n74_j_c0, n74_j_Qz, ← zpow_add₀ pp_ne_zero]; congr 1; ring

lemma n74_j_F1 (m : ℤ) : n74_j_F (K := K) (3 * m + 1) = -pp ^ (21 * m ^ 2 + 17 * m + 2) := by
  rw [n74_j_F, n74_j_c1, n74_j_Qz, mul_neg, ← zpow_add₀ pp_ne_zero]; congr 2; ring

lemma n74_j_F2 (m : ℤ) : n74_j_F (K := K) (3 * m + 2) = 0 := by
  rw [n74_j_F, n74_j_c2, mul_zero]

/-- Grouping a convergent series over `ℤ` into blocks of three. -/
lemma n74_j_zblocks {f : ℤ → K⸨X⸩} {a : K⸨X⸩} (h : HasSum f a) :
    HasSum (fun m ↦ f (3 * m) + f (3 * m + 1) + f (3 * m + 2)) a := by
  have h' := (Int.divModEquiv 3).symm.hasSum_iff.mpr h
  have h2 := h'.prod_fiberwise fun k ↦
    hasSum_fintype (fun i : Fin 3 ↦ (f ∘ (Int.divModEquiv 3).symm) (k, i))
  convert h2 using 1
  funext k
  rw [Fin.sum_univ_three]
  simp only [Function.comp_apply, Int.divModEquiv_symm_apply]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [h0, h1, h2]
  push_cast
  rw [add_zero, mul_comm k 3]

/-- The unit `p⁻⁶ = Q⁻³`. -/
noncomputable def n74_j_u6 : (K⸨X⸩)ˣ :=
  Units.mk0 ((pp : K⸨X⸩) ^ (-6 : ℤ)) (zpow_ne_zero _ pp_ne_zero)

lemma n74_j_quintP_term (n : ℤ) :
    ((pp : K⸨X⸩) ^ 14) ^ pentagonal (-n) *
      (((n74_j_u6 ^ (3 * n) : (K⸨X⸩)ˣ) : K⸨X⸩) - ((n74_j_u6 ^ (-3 * n - 1) : (K⸨X⸩)ˣ) : K⸨X⸩)) =
      pp ^ (21 * n ^ 2 - 11 * n) - pp ^ (21 * n ^ 2 + 25 * n + 6) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := n73a_pent_neg n
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, n74_j_u6, Units.val_mk0,
    ← zpow_mul, ← zpow_mul, ← pow_mul, ← zpow_natCast, mul_sub, ← zpow_add₀ hq,
    ← zpow_add₀ hq]
  congr 2
  · push_cast; linear_combination 7 * h
  · push_cast; linear_combination 7 * h

/-- The quintuple product with `q = p¹⁴`, `z = p⁻⁶`. -/
lemma n74_j_quintP :
    HasSum (fun n : ℤ ↦ (pp : K⸨X⸩) ^ (21 * n ^ 2 - 11 * n) - pp ^ (21 * n ^ 2 + 25 * n + 6))
      (((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 26; (pp : K⸨X⸩) ^ 28)_∞) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := hasSum_quintuple (n73a_pp_tn (K := K) 14 (by norm_num)) n74_j_u6
  have hv : ((n74_j_u6 : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) ^ (-6 : ℤ) := rfl
  have hvi : ((n74_j_u6⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) ^ 6 := by
    rw [Units.val_inv_eq_inv_val, hv, ← zpow_neg]; norm_num
  have h1 : ((n74_j_u6 : (K⸨X⸩)ˣ) : K⸨X⸩) * (pp : K⸨X⸩) ^ 14 = (pp : K⸨X⸩) ^ 8 := by
    rw [hv, ← zpow_natCast _ 14, ← zpow_add₀ hq]; norm_num
  have h3 : ((n74_j_u6 : (K⸨X⸩)ˣ) : K⸨X⸩) ^ 2 * (pp : K⸨X⸩) ^ 14 = (pp : K⸨X⸩) ^ 2 := by
    rw [hv, ← zpow_natCast _ 14, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hq]; norm_num
  have h4 : (pp : K⸨X⸩) ^ 14 * ((pp : K⸨X⸩) ^ 6) ^ 2 = (pp : K⸨X⸩) ^ 26 := by
    rw [← pow_mul, ← pow_add]
  have h5 : ((pp : K⸨X⸩) ^ 14) ^ 2 = (pp : K⸨X⸩) ^ 28 := by rw [← pow_mul]
  rw [h1, hvi, h3, h4, h5] at h
  convert h using 1
  funext n
  exact (n74_j_quintP_term n).symm

lemma n74_j_ne_inf (k : ℕ) (hk : k ≠ 0) (a : ℕ) (ha : a ≠ 0) :
    (((pp : K⸨X⸩) ^ a; (pp : K⸨X⸩) ^ k)_∞) ≠ 0 :=
  (isUnit_qPochhammerInf (n73a_pp_tn a ha) (n73a_pp_tn k hk)).ne_zero

/-- `Σ_{s∈ℤ} F(s)` is the quintuple product. -/
lemma n74_j_F_sum :
    HasSum (n74_j_F (K := K))
      (((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 26; (pp : K⸨X⸩) ^ 28)_∞) := by
  have sA := n73a_summable_pp (K := K) (fun n ↦ 21 * n ^ 2 - 11 * n) 12 (fun n ↦ by
    rcases le_total 0 n with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith)
  have sB := n73a_summable_pp (K := K) (fun n ↦ 21 * n ^ 2 + 25 * n + 6) 12 (fun n ↦ by
    rcases le_total 0 n with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith)
  have hq := n74_j_quintP (K := K)
  have hAB := sA.hasSum.sub sB.hasSum
  rw [hq.unique hAB]
  have hA : HasSum (fun m : ℤ ↦ (pp : K⸨X⸩) ^ (21 * m ^ 2 + 11 * m)) (∑' n : ℤ, (pp : K⸨X⸩) ^
      (21 * n ^ 2 - 11 * n)) := by
    have := (Equiv.neg ℤ).hasSum_iff.mpr sA.hasSum
    convert this using 1
    funext m; simp only [Function.comp_apply, Equiv.neg_apply]; congr 1; ring
  have hB : HasSum (fun m : ℤ ↦ (pp : K⸨X⸩) ^ (21 * m ^ 2 + 17 * m + 2)) (∑' n : ℤ, (pp : K⸨X⸩) ^
      (21 * n ^ 2 + 25 * n + 6)) := by
    let e : ℤ ≃ ℤ := ⟨fun m ↦ -m - 1, fun n ↦ -n - 1, fun m ↦ by simp, fun m ↦ by simp⟩
    have := e.hasSum_iff.mpr sB.hasSum
    convert this using 1
    funext m; simp only [Function.comp_apply, e, Equiv.coe_fn_mk]; congr 1; ring
  have hblk := (n74_j_summable_F (K := K)).hasSum
  have hz := n74_j_zblocks hblk
  have hz' : HasSum (fun m : ℤ ↦ (pp : K⸨X⸩) ^ (21 * m ^ 2 + 11 * m) -
      (pp : K⸨X⸩) ^ (21 * m ^ 2 + 17 * m + 2)) (∑' s, n74_j_F (K := K) s) :=
    hz.congr_fun fun m ↦ by rw [n74_j_F0, n74_j_F1, n74_j_F2]; ring
  rw [hz'.unique (hA.sub hB)] at hblk
  exact hblk

/-- **Observation M21 (v113), `β₊`**:
`β₊ · Π_{m ≢ 0, ±4 (mod 14)} (Q^m; Q¹⁴)_∞ · (Q⁵; Q¹⁴)_∞(Q⁹; Q¹⁴)_∞ = Q^{1/2}` with `Q = p²`,
i.e. `β₊ = Q^{1/2}/[Π_{m≢0,±4 (14)} (1 − Q^m) · Π_{m≡±5 (14)} (1 − Q^m)]`.

Scope: formal, in `K⸨X⸩` over any field `K` with `p = X` (`pp`), so `Q^{1/2} = p`; the product
is multiplied out instead of divided (the factors are units). The addendum's `|p| < 1` (and its
check to `p²⁴⁰`) is not restated; the analytic version is not formalised. Proved via Bailey's
lemma and the quintuple product identity; no deviating hypotheses.
[formalises: v113 Observation M21 (β₊)] -/
theorem n74_j_beta_plus :
    V113.ve_β (1 : K⸨X⸩) *
        (∏ m ∈ (range 14).filter (fun m ↦ m ≠ 0 ∧ m ≠ 4 ∧ m ≠ 10),
          (((pp : K⸨X⸩) ^ 2) ^ m; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞) *
        ((((pp : K⸨X⸩) ^ 2) ^ 5; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞ *
          (((pp : K⸨X⸩) ^ 2) ^ 9; ((pp : K⸨X⸩) ^ 2) ^ 14)_∞) = pp := by
  have hQ0 : ((pp : K⸨X⸩) ^ 2) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have h1Q := n74_j_one_sub_Q (K := K)
  obtain ⟨S, h1, h2⟩ := n74_j_transferP (K := K)
    (α := fun r ↦ (N74.n74_j_c ((pp : K⸨X⸩) ^ 2) r + N74.n74_j_c (pp ^ 2) (-1 - r)) /
      (1 - pp ^ 2))
    (β := fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ n / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n + 1))
    (fun n ↦ n74_j_bailey_q hQ0 n74_i_PQ_ne n)
    (fun r ↦ by
      rw [map_div₀, n74_i_v1Q, div_one]
      exact Valuation.map_add_le _ (n74_j_v_c _) (n74_j_v_c _))
  set P : K⸨X⸩ := (-(pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ with hP
  set Θ : K⸨X⸩ := ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 26; (pp : K⸨X⸩) ^ 28)_∞ with hΘ
  -- the right side of Bailey's lemma is `P·Θ`
  have hR : HasSum (fun r : ℕ ↦ (N74.n74_j_c ((pp : K⸨X⸩) ^ 2) r +
      N74.n74_j_c (pp ^ 2) (-1 - r)) / (1 - pp ^ 2) * ((1 - (pp : K⸨X⸩) ^ 2) *
        ((pp : K⸨X⸩) ^ 2) ^ ((r + 1).choose 2) * P)) (P * Θ) := by
    have := (n74_j_F_sum (K := K)).nat_add_neg_add_one.mul_left P
    refine this.congr_fun fun r ↦ ?_
    rw [← n74_j_F_pair]
    field_simp
  have hS : S = P * Θ := h2.unique hR
  -- the left side is `β₊/p`
  have hβ : V113.ve_β (1 : K⸨X⸩) = pp * (P * Θ) := by
    rw [V113.ve_β, ← hS, ← (h1.mul_left (pp : K⸨X⸩)).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have h4 := n74_i_PQ_ne (K := K) (2 * n + 1)
    rw [V113.ve_βt, one_pow, one_mul, neg_one_mul, ← pow_mul,
      show 2 * (n + 1).choose 2 = n ^ 2 + n from n74_i_ch2 n, ← pow_mul]
    field_simp
    ring
  -- the products
  have hne : ∀ k : ℕ, k ≠ 0 → ∀ a : ℕ, a ≠ 0 →
      (((pp : K⸨X⸩) ^ a; (pp : K⸨X⸩) ^ k)_∞) ≠ 0 := fun k hk a ha ↦ n74_j_ne_inf k hk a ha
  have hQQ := hne 2 (by norm_num) 2 (by norm_num)
  have hsplit : ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * (-(pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ =
      ((pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 4)_∞ := by
    rw [qPochhammerInf_mul_neg _ (n73a_pp_tn 2 (by norm_num)), ← pow_mul]
  have e4 := qPochhammerInf_eq_prod_range (a := (pp : K⸨X⸩) ^ 4) (q := (pp : K⸨X⸩) ^ 4) (m := 7)
    (by norm_num) (n73a_pp_tn 4 (by norm_num))
  have e2 := qPochhammerInf_eq_prod_range (a := (pp : K⸨X⸩) ^ 2) (q := (pp : K⸨X⸩) ^ 2) (m := 14)
    (by norm_num) (n73a_pp_tn 2 (by norm_num))
  have f14 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 14) (n73a_pp_tn 14 (by norm_num))
  have f8 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 8) (n73a_pp_tn 14 (by norm_num))
  have f6 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 6) (n73a_pp_tn 14 (by norm_num))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ← pow_mul, ← pow_add]
    at e4 e2 f14 f8 f6
  norm_num at e4 e2 f14 f8 f6
  rw [hβ, hP, hΘ]
  simp only [Finset.prod_filter, Finset.prod_range_succ, Finset.prod_range_zero, ← pow_mul]
  norm_num
  set p : K⸨X⸩ := pp with hp
  have key : (p ^ 2; p ^ 2)_∞ * ((-p ^ 2; p ^ 2)_∞ * ((p ^ 14; p ^ 14)_∞ * (p ^ 8; p ^ 14)_∞ *
      (p ^ 6; p ^ 14)_∞ * (p ^ 2; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 2; p ^ 28)_∞ *
      (p ^ 4; p ^ 28)_∞ * (p ^ 6; p ^ 28)_∞ * (p ^ 10; p ^ 28)_∞ * (p ^ 12; p ^ 28)_∞ *
      (p ^ 14; p ^ 28)_∞ * (p ^ 16; p ^ 28)_∞ * (p ^ 18; p ^ 28)_∞ * (p ^ 22; p ^ 28)_∞ *
      (p ^ 24; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 10; p ^ 28)_∞ *
      (p ^ 18; p ^ 28)_∞)) = (p ^ 2; p ^ 2)_∞ * (p ^ 2; p ^ 2)_∞ := by
    rw [show (p ^ 2; p ^ 2)_∞ * ((-p ^ 2; p ^ 2)_∞ * ((p ^ 14; p ^ 14)_∞ * (p ^ 8; p ^ 14)_∞ *
        (p ^ 6; p ^ 14)_∞ * (p ^ 2; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 2; p ^ 28)_∞ *
        (p ^ 4; p ^ 28)_∞ * (p ^ 6; p ^ 28)_∞ * (p ^ 10; p ^ 28)_∞ * (p ^ 12; p ^ 28)_∞ *
        (p ^ 14; p ^ 28)_∞ * (p ^ 16; p ^ 28)_∞ * (p ^ 18; p ^ 28)_∞ * (p ^ 22; p ^ 28)_∞ *
        (p ^ 24; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 10; p ^ 28)_∞ *
        (p ^ 18; p ^ 28)_∞)) = ((p ^ 2; p ^ 2)_∞ * (-p ^ 2; p ^ 2)_∞) * (((p ^ 14; p ^ 14)_∞ *
        (p ^ 8; p ^ 14)_∞ * (p ^ 6; p ^ 14)_∞ * (p ^ 2; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) *
        ((p ^ 2; p ^ 28)_∞ * (p ^ 4; p ^ 28)_∞ * (p ^ 6; p ^ 28)_∞ * (p ^ 10; p ^ 28)_∞ *
        (p ^ 12; p ^ 28)_∞ * (p ^ 14; p ^ 28)_∞ * (p ^ 16; p ^ 28)_∞ * (p ^ 18; p ^ 28)_∞ *
        (p ^ 22; p ^ 28)_∞ * (p ^ 24; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 10; p ^ 28)_∞ *
        (p ^ 18; p ^ 28)_∞)) by ring, hsplit, e4, f14, f8,
      f6, e2]
    ring
  have key2 : (-p ^ 2; p ^ 2)_∞ * ((p ^ 14; p ^ 14)_∞ * (p ^ 8; p ^ 14)_∞ * (p ^ 6; p ^ 14)_∞ *
      (p ^ 2; p ^ 28)_∞ * (p ^ 26; p ^ 28)_∞) * ((p ^ 2; p ^ 28)_∞ * (p ^ 4; p ^ 28)_∞ *
      (p ^ 6; p ^ 28)_∞ * (p ^ 10; p ^ 28)_∞ * (p ^ 12; p ^ 28)_∞ * (p ^ 14; p ^ 28)_∞ *
      (p ^ 16; p ^ 28)_∞ * (p ^ 18; p ^ 28)_∞ * (p ^ 22; p ^ 28)_∞ * (p ^ 24; p ^ 28)_∞ *
      (p ^ 26; p ^ 28)_∞) * ((p ^ 10; p ^ 28)_∞ *
      (p ^ 18; p ^ 28)_∞) = (p ^ 2; p ^ 2)_∞ := mul_left_cancel₀ hQQ key
  have hinv : ((p ^ 2; p ^ 2)_∞)⁻¹ * (p ^ 2; p ^ 2)_∞ = 1 := inv_mul_cancel₀ hQQ
  linear_combination (p * ((p ^ 2; p ^ 2)_∞)⁻¹) * key2 + p * hinv

end MockTheta.N74
