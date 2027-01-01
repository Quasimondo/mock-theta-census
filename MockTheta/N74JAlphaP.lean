module

public import MockTheta.N74JBetaP
import Mathlib.Tactic

/-!
# v113 Observation M21: the product formula for `α₊`

Formal setting of `MockTheta/V113P94.lean`: `p = X` (`pp`) in `K⸨X⸩`, `Q = p²`,
`α₊ = Σ_l p^{l²+2l}(−p; p²)_l/(p²; p²)_{2l}` (`V113.ve_α 1`). Then (`n74_j_alpha_plus`)

  `α₊ · Π_{a ∈ {3,4,5,7,8,9,11,17,19,20,21,23,24,25}} (p^a; p²⁸)_∞ = (p¹⁴; p²⁸)_∞`,

that is `α₊ = (p¹⁴; p²⁸)_∞/Π_{n ≡ ±3,±4,±5,±7,±8,±9,±11 (mod 28)} (1 − pⁿ)`.

Proof. `α₊ = Σ_n (−p; Q)_n p^{n²}β_n` with the Bailey pair `β_n = Qⁿ/(Q; Q)_{2n}` relative to
`1` of `MockTheta/N74JPair.lean` (`α_r = d(r) + d(−r)`, `α₀ = 1`). Bailey's lemma with `ρ₁ = −p`,
`ρ₂ → ∞` (`n74_j_transferA`) gives `α₊ = ((−p; Q)_∞/(Q; Q)_∞)·Σ_{s∈ℤ} p^{s²}d(s)` and
`Σ_{s∈ℤ} p^{s²}d(s) = Σ_{m∈ℤ} (p^{21m²+4m} − p^{21m²+10m+1})`, the quintuple product
(`q = p¹⁴`, `z = p⁻¹`) `(p¹⁴; p¹⁴)_∞(p¹³; p¹⁴)_∞(p; p¹⁴)_∞(p¹²; p²⁸)_∞(p¹⁶; p²⁸)_∞`. The rest is
splitting the products into the classes mod `28` (`qPochhammerInf_eq_prod_range`).
-/

open Finset Filter WithZero Function
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities MockTheta.N73

variable {K : Type*} [Field K]

/-- `G(s) = p^{s²}d(s)` on `ℤ`. -/
noncomputable def n74_j_G (s : ℤ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (s ^ 2) * N74.n74_j_d ((pp : K⸨X⸩) ^ 2) s

lemma n74_j_v_d (s : ℤ) : Valued.v (N74.n74_j_d ((pp : K⸨X⸩) ^ 2) s) ≤ 1 := by
  have key : ∀ k : ℤ, Valued.v (((pp : K⸨X⸩) ^ 2) ^ (6 * k ^ 2 + 2 * k)) ≤ 1 := fun k ↦ by
    rw [n74_j_Qz, V61.v_pp_zpow, ← exp_zero, exp_le_exp]
    rcases le_or_gt 0 k with h | h <;> nlinarith
  unfold n74_j_d
  split_ifs
  · exact key _
  · rw [Valuation.map_neg]; exact key _
  · rw [map_zero]; exact zero_le

lemma n74_j_summable_G : Summable (n74_j_G (K := K)) :=
  n74_j_summable_v (fun s ↦ s ^ 2) 1 (fun s ↦ by
    rw [n74_j_G, map_mul, V61.v_pp_zpow]
    calc _ ≤ exp (-(s ^ 2)) * 1 := by gcongr; exact n74_j_v_d s
      _ = _ := mul_one _) (fun n ↦ by
    rcases le_total 0 n with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith)

lemma n74_j_G0 (m : ℤ) : n74_j_G (K := K) (3 * m) = pp ^ (21 * m ^ 2 + 4 * m) := by
  rw [n74_j_G, n74_j_d0, n74_j_Qz, ← zpow_add₀ pp_ne_zero]; congr 1; ring

lemma n74_j_G1 (m : ℤ) : n74_j_G (K := K) (3 * m + 1) = -pp ^ (21 * m ^ 2 + 10 * m + 1) := by
  rw [n74_j_G, n74_j_d1, n74_j_Qz, mul_neg, ← zpow_add₀ pp_ne_zero]; congr 2; ring

lemma n74_j_G2 (m : ℤ) : n74_j_G (K := K) (3 * m + 2) = 0 := by
  rw [n74_j_G, n74_j_d2, mul_zero]

/-- The unit `p⁻¹`. -/
noncomputable def n74_j_u1 : (K⸨X⸩)ˣ :=
  Units.mk0 ((pp : K⸨X⸩) ^ (-1 : ℤ)) (zpow_ne_zero _ pp_ne_zero)

lemma n74_j_quintA_term (n : ℤ) :
    ((pp : K⸨X⸩) ^ 14) ^ pentagonal (-n) *
      (((n74_j_u1 ^ (3 * n) : (K⸨X⸩)ˣ) : K⸨X⸩) - ((n74_j_u1 ^ (-3 * n - 1) : (K⸨X⸩)ˣ) : K⸨X⸩)) =
      pp ^ (21 * n ^ 2 + 4 * n) - pp ^ (21 * n ^ 2 + 10 * n + 1) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := n73a_pent_neg n
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, n74_j_u1, Units.val_mk0,
    ← zpow_mul, ← zpow_mul, ← pow_mul, ← zpow_natCast, mul_sub, ← zpow_add₀ hq,
    ← zpow_add₀ hq]
  congr 2
  · push_cast; linear_combination 7 * h
  · push_cast; linear_combination 7 * h

/-- The quintuple product with `q = p¹⁴`, `z = p⁻¹`. -/
lemma n74_j_quintA :
    HasSum (fun n : ℤ ↦ (pp : K⸨X⸩) ^ (21 * n ^ 2 + 4 * n) - pp ^ (21 * n ^ 2 + 10 * n + 1))
      (((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 13; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 16; (pp : K⸨X⸩) ^ 28)_∞) := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := hasSum_quintuple (n73a_pp_tn (K := K) 14 (by norm_num)) n74_j_u1
  have hv : ((n74_j_u1 : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) ^ (-1 : ℤ) := rfl
  have hvi : ((n74_j_u1⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) := by
    rw [Units.val_inv_eq_inv_val, hv, ← zpow_neg]; norm_num
  have h1 : ((n74_j_u1 : (K⸨X⸩)ˣ) : K⸨X⸩) * (pp : K⸨X⸩) ^ 14 = (pp : K⸨X⸩) ^ 13 := by
    rw [hv, ← zpow_natCast _ 14, ← zpow_add₀ hq]; norm_num
  have h3 : ((n74_j_u1 : (K⸨X⸩)ˣ) : K⸨X⸩) ^ 2 * (pp : K⸨X⸩) ^ 14 = (pp : K⸨X⸩) ^ 12 := by
    rw [hv, ← zpow_natCast _ 14, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hq]; norm_num
  have h4 : (pp : K⸨X⸩) ^ 14 * (pp : K⸨X⸩) ^ 2 = (pp : K⸨X⸩) ^ 16 := by
    rw [← pow_add]
  have h5 : ((pp : K⸨X⸩) ^ 14) ^ 2 = (pp : K⸨X⸩) ^ 28 := by rw [← pow_mul]
  rw [h1, hvi, h3, h4, h5] at h
  convert h using 1
  funext n
  exact (n74_j_quintA_term n).symm

/-- `Σ_{s∈ℤ} G(s)` is the quintuple product. -/
lemma n74_j_G_sum :
    HasSum (n74_j_G (K := K))
      (((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 13; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 16; (pp : K⸨X⸩) ^ 28)_∞) := by
  have hblk := (n74_j_summable_G (K := K)).hasSum
  have hz : HasSum (fun m : ℤ ↦ (pp : K⸨X⸩) ^ (21 * m ^ 2 + 4 * m) -
      (pp : K⸨X⸩) ^ (21 * m ^ 2 + 10 * m + 1)) (∑' s, n74_j_G (K := K) s) :=
    (n74_j_zblocks hblk).congr_fun fun m ↦ by rw [n74_j_G0, n74_j_G1, n74_j_G2]; ring
  rw [hz.unique n74_j_quintA] at hblk
  exact hblk

/-- The terms `α_r p^{r²}` are `G(r) + G(−r)`, corrected at `r = 0`. -/
lemma n74_j_al_G (r : ℕ) :
    N74.n74_j_al ((pp : K⸨X⸩) ^ 2) r * (pp : K⸨X⸩) ^ (r ^ 2) =
      n74_j_G r + n74_j_G (-(r : ℤ)) - (if r = 0 then n74_j_G 0 else 0) := by
  have hG0 : n74_j_G (K := K) 0 = 1 := by
    have := n74_j_G0 (K := K) 0
    simpa using this
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [n74_j_al, hG0]
  · rw [n74_j_al, if_neg hr.ne', if_neg hr.ne', sub_zero, n74_j_G, n74_j_G, neg_sq,
      n74_j_ppz (r ^ 2) _ (by push_cast; ring)]
    ring

/-- **Observation M21 (v113), `α₊`**:
`α₊ · Π_{a ∈ {3,4,5,7,8,9,11,17,19,20,21,23,24,25}} (p^a; p²⁸)_∞ = (p¹⁴; p²⁸)_∞`, i.e.
`α₊ = (p¹⁴; p²⁸)_∞/Π_{n ≡ ±3,±4,±5,±7,±8,±9,±11 (mod 28)} (1 − pⁿ)`.

Scope: formal, in `K⸨X⸩` over any field `K` with `p = X` (`pp`); the product is multiplied out
instead of divided (the factors are units). The addendum's `|p| < 1` (and its check to `p²⁴⁰`)
is not restated; the analytic version is not formalised. Proved via a Bailey pair relative to `1`
(`MockTheta/N74JPair.lean`), Bailey's lemma and the quintuple product; no deviating hypotheses.
[formalises: v113 Observation M21 (α₊)] -/
theorem n74_j_alpha_plus :
    V113.ve_α (1 : K⸨X⸩) *
        ∏ a ∈ ({3, 4, 5, 7, 8, 9, 11, 17, 19, 20, 21, 23, 24, 25} : Finset ℕ),
          ((pp : K⸨X⸩) ^ a; (pp : K⸨X⸩) ^ 28)_∞ = ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 28)_∞ := by
  have hQ0 : ((pp : K⸨X⸩) ^ 2) ≠ 0 := pow_ne_zero _ pp_ne_zero
  obtain ⟨S, h1, h2⟩ := n74_j_transferA (K := K)
    (α := fun r ↦ N74.n74_j_al ((pp : K⸨X⸩) ^ 2) r)
    (β := fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ n / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n))
    (fun n ↦ n74_j_bailey_one hQ0 n74_i_PQ_ne n)
    (fun r ↦ by
      simp only [n74_j_al]
      split_ifs
      · rw [map_one]
      · exact Valuation.map_add_le _ (n74_j_v_d _) (n74_j_v_d _))
  set P : K⸨X⸩ := (-(pp : K⸨X⸩); pp ^ 2)_∞ / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ with hP
  set Θ : K⸨X⸩ := ((pp : K⸨X⸩) ^ 14; (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 13; (pp : K⸨X⸩) ^ 14)_∞ *
        ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 14)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 28)_∞ *
          ((pp : K⸨X⸩) ^ 16; (pp : K⸨X⸩) ^ 28)_∞ with hΘ
  have hR : HasSum (fun r : ℕ ↦ N74.n74_j_al ((pp : K⸨X⸩) ^ 2) r *
      ((pp : K⸨X⸩) ^ (r ^ 2) * P)) (P * Θ) := by
    have h3 := ((n74_j_G_sum (K := K)).nat_add_neg.sub
      (hasSum_ite_eq 0 (n74_j_G (K := K) 0))).mul_left P
    rw [add_sub_cancel_right] at h3
    refine h3.congr_fun fun r ↦ ?_
    rw [← mul_assoc, n74_j_al_G]
    ring
  have hS : S = P * Θ := h2.unique hR
  have hα : V113.ve_α (1 : K⸨X⸩) = P * Θ := by
    rw [V113.ve_α, ← hS, ← h1.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have h4 := n74_i_PQ_ne (K := K) (2 * n)
    rw [V113.ve_αt, one_pow, one_mul, neg_one_mul, ← pow_mul, pow_add]
    field_simp
  -- the products
  have hC : ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_∞ ≠ 0 := by
    have := (isUnit_qPochhammerInf (n73a_pp_tn (K := K) 1 (by norm_num))
      (n73a_pp_tn 2 (by norm_num))).ne_zero
    rwa [pow_one] at this
  have hQQ := n74_j_ne_inf (K := K) 2 (by norm_num) 2 (by norm_num)
  have hneg := qPochhammerInf_mul_neg (pp : K⸨X⸩) (n73a_pp_tn (K := K) 2 (by norm_num))
  have hCA := qPochhammerInf_eq_prod_range (a := (pp : K⸨X⸩) ^ 1) (q := (pp : K⸨X⸩) ^ 1)
    (m := 2) (by norm_num) (n73a_pp_tn 1 (by norm_num))
  have e1 := qPochhammerInf_eq_prod_range (a := (pp : K⸨X⸩) ^ 1) (q := (pp : K⸨X⸩) ^ 1)
    (m := 28) (by norm_num) (n73a_pp_tn 1 (by norm_num))
  have e2 := qPochhammerInf_eq_prod_range (a := (pp : K⸨X⸩) ^ 2) (q := (pp : K⸨X⸩) ^ 4)
    (m := 7) (by norm_num) (n73a_pp_tn 4 (by norm_num))
  have f14 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 14) (n73a_pp_tn 14 (by norm_num))
  have f13 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 13) (n73a_pp_tn 14 (by norm_num))
  have f1 := qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 1) (n73a_pp_tn 14 (by norm_num))
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ← pow_mul, ← pow_add]
    at hneg hCA e1 e2 f14 f13 f1
  norm_num at hneg hCA e1 e2 f14 f13 f1
  rw [hα, hP, hΘ]
  iterate 13 rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  set p : K⸨X⸩ := pp with hp
  have key : (p; p ^ 2)_∞ * ((-p; p ^ 2)_∞ * ((p ^ 14; p ^ 14)_∞ * (p ^ 13; p ^ 14)_∞ *
      (p; p ^ 14)_∞ * (p ^ 12; p ^ 28)_∞ * (p ^ 16; p ^ 28)_∞) * ((p ^ 3; p ^ 28)_∞ *
      ((p ^ 4; p ^ 28)_∞ * ((p ^ 5; p ^ 28)_∞ * ((p ^ 7; p ^ 28)_∞ * ((p ^ 8; p ^ 28)_∞ *
      ((p ^ 9; p ^ 28)_∞ * ((p ^ 11; p ^ 28)_∞ * ((p ^ 17; p ^ 28)_∞ * ((p ^ 19; p ^ 28)_∞ *
      ((p ^ 20; p ^ 28)_∞ * ((p ^ 21; p ^ 28)_∞ * ((p ^ 23; p ^ 28)_∞ *
      ((p ^ 24; p ^ 28)_∞ * (p ^ 25; p ^ 28)_∞)))))))))))))) =
      (p; p ^ 2)_∞ * ((p ^ 2; p ^ 2)_∞ * (p ^ 14; p ^ 28)_∞) := by
    have h1 : ∀ x y : K⸨X⸩, (p; p ^ 2)_∞ * ((-p; p ^ 2)_∞ * x * y) = (p ^ 2; p ^ 4)_∞ * x * y :=
      fun x y ↦ by rw [← hneg]; ring
    rw [h1, ← mul_assoc (p; p ^ 2)_∞ (p ^ 2; p ^ 2)_∞, ← hCA, e1, e2, f14, f13, f1]
    ring
  have key2 := mul_left_cancel₀ hC key
  have hinv : ((p ^ 2; p ^ 2)_∞)⁻¹ * (p ^ 2; p ^ 2)_∞ = 1 := inv_mul_cancel₀ hQQ
  linear_combination ((p ^ 2; p ^ 2)_∞)⁻¹ * key2 + (p ^ 14; p ^ 28)_∞ * hinv

end MockTheta.N74
