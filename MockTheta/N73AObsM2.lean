module

public import MockTheta.Characters
public import QSeries.Identities.QuintupleProduct
import Mathlib.Tactic

/-!
# Observation M2 (ii) of v85: the boundary series of the cone

In `K⸨X⸩` (`K` a field) with `Q = X` (`pp`):

  `(Q;Q)∞·Σ_{k≥1} Q^{k²}/(Q;Q)_{2k−1} = Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞
     = Q·Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2})`,

and Rogers' identity of modulus 20 in the form quoted "from memory" in v85,
`Σ_{n≥0} Q^{n²+2n}/(Q)_{2n+1} = 1/((Q;Q²)∞(Q⁸, Q¹²; Q²⁰)∞)` (it is correct).

* the series and the theta series: Theorem 118 of v107 (`V104.theorem118`, `(Q)∞z₁₁ = T₄`);
* the theta series and the product: the quintuple product identity
  (`QSeries.Identities.hasSum_quintuple` with `q = Q¹⁰`, `z = Q⁻⁴`) and the splitting of
  `(Q²;Q²)∞` into the ten classes mod `20` (`qPochhammerInf_eq_prod_range`).
-/

@[expose] public section

open Finset Filter WithZero Function QSeries.Identities
open scoped QTheory LaurentSeries

namespace MockTheta.N73

open Theorem31 PropN V107 V104

variable {K : Type*} [Field K]

theorem n73a_pent_neg (n : ℤ) : 2 * (pentagonal (-n) : ℤ) = n * (3 * n + 1) :=
  two_mul_natCast_pentagonal_neg n

/-- The unit `Q⁻⁴`. -/
noncomputable def n73a_u : (K⸨X⸩)ˣ := Units.mk0 ((pp : K⸨X⸩) ^ (-4 : ℤ)) (zpow_ne_zero _ pp_ne_zero)

theorem n73a_quint_term (n : ℤ) :
    ((pp : K⸨X⸩) ^ 10) ^ pentagonal (-n) *
      (((n73a_u ^ (3 * n) : (K⸨X⸩)ˣ) : K⸨X⸩) - ((n73a_u ^ (-3 * n - 1) : (K⸨X⸩)ˣ) : K⸨X⸩)) =
      Tt 4 n := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := n73a_pent_neg n
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, n73a_u, Units.val_mk0,
    ← zpow_mul, ← zpow_mul, ← pow_mul, ← zpow_natCast, mul_sub, ← zpow_add₀ hq,
    ← zpow_add₀ hq, Tt]
  congr 2
  · push_cast; linear_combination 5 * h
  · push_cast; linear_combination 5 * h

theorem n73a_pp_tn (k : ℕ) (hk : k ≠ 0) : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ k) :=
  by
  have h := isTopNil_pp (K := K)
  unfold IsTopologicallyNilpotent at h ⊢
  simp_rw [← pow_mul]
  exact h.comp (Filter.tendsto_atTop_atTop.mpr fun n ↦
    ⟨n, fun _ hn ↦ le_trans hn (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk))⟩)

/-- `T₄ = (Q¹⁰;Q¹⁰)∞(Q⁶;Q¹⁰)∞(Q⁴;Q¹⁰)∞(Q²;Q²⁰)∞(Q¹⁸;Q²⁰)∞` (quintuple product). -/
theorem n73a_T4_prod :
    Tser (K := K) 4 = ((pp : K⸨X⸩) ^ 10; (pp : K⸨X⸩) ^ 10)_∞ *
      ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 10)_∞ * ((pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 10)_∞ *
      ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 18; (pp : K⸨X⸩) ^ 20)_∞ := by
  have hq : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have h := hasSum_quintuple (n73a_pp_tn (K := K) 10 (by norm_num)) n73a_u
  have hv : ((n73a_u : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) ^ (-4 : ℤ) := rfl
  have hvi : ((n73a_u⁻¹ : (K⸨X⸩)ˣ) : K⸨X⸩) = (pp : K⸨X⸩) ^ 4 := by
    rw [Units.val_inv_eq_inv_val, hv, ← zpow_neg]; norm_num
  have h1 : ((n73a_u : (K⸨X⸩)ˣ) : K⸨X⸩) * (pp : K⸨X⸩) ^ 10 = (pp : K⸨X⸩) ^ 6 := by
    rw [hv, ← zpow_natCast _ 10, ← zpow_add₀ hq]; norm_num
  have h3 : ((n73a_u : (K⸨X⸩)ˣ) : K⸨X⸩) ^ 2 * (pp : K⸨X⸩) ^ 10 = (pp : K⸨X⸩) ^ 2 := by
    rw [hv, ← zpow_natCast _ 10, ← zpow_natCast _ 2, ← zpow_mul, ← zpow_add₀ hq]; norm_num
  have h4 : (pp : K⸨X⸩) ^ 10 * ((pp : K⸨X⸩) ^ 4) ^ 2 = (pp : K⸨X⸩) ^ 18 := by
    rw [← pow_mul, ← pow_add]
  have h5 : ((pp : K⸨X⸩) ^ 10) ^ 2 = (pp : K⸨X⸩) ^ 20 := by rw [← pow_mul]
  rw [h1, hvi, h3, h4, h5] at h
  rw [Tser]
  refine (HasSum.tsum_eq ?_)
  convert h using 1
  funext n
  exact (n73a_quint_term n).symm

/-- `(Q²;Q²)∞ = (Q¹⁰;Q¹⁰)∞(Q⁶;Q¹⁰)∞(Q⁴;Q¹⁰)∞(Q²;Q²⁰)∞(Q¹⁸;Q²⁰)∞·(Q⁸;Q²⁰)∞(Q¹²;Q²⁰)∞`. -/
theorem n73a_poch_split :
    ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ = ((pp : K⸨X⸩) ^ 10; (pp : K⸨X⸩) ^ 10)_∞ *
      ((pp : K⸨X⸩) ^ 6; (pp : K⸨X⸩) ^ 10)_∞ * ((pp : K⸨X⸩) ^ 4; (pp : K⸨X⸩) ^ 10)_∞ *
      ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 18; (pp : K⸨X⸩) ^ 20)_∞ *
      (((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞) := by
  rw [qPochhammerInf_eq_prod_range (m := 10) (by norm_num) (n73a_pp_tn 2 (by norm_num)),
    qPochhammerInf_eq_mul_sq _ (n73a_pp_tn 10 (by norm_num)),
    qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 6) (n73a_pp_tn 10 (by norm_num)),
    qPochhammerInf_eq_mul_sq ((pp : K⸨X⸩) ^ 4) (n73a_pp_tn 10 (by norm_num))]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ← pow_mul, ← pow_add]
  norm_num
  ring

theorem n73a_summable_pp (e : ℤ → ℤ) (C : ℤ) (h : ∀ n, |n| ≤ e n + C) :
    Summable (fun n : ℤ ↦ (pp : K⸨X⸩) ^ e n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : {n : ℤ | e n < D}.Finite := by
    refine (Set.finite_Icc (-(D + C)) (D + C)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq] at hn
    obtain ⟨h1, h2⟩ := abs_le.mp (show |n| ≤ D + C by linarith [h n])
    exact ⟨h1, h2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [not_lt] at hn
  rw [V61.v_pp_zpow, exp_le_exp]
  omega

theorem n73a_abs_le (a b : ℤ) (ha : |a| ≤ 29) (hb : 0 ≤ b) :
    ∀ n : ℤ, |n| ≤ 15 * n ^ 2 + a * n + b + 15 := by
  intro n
  rcases abs_le.1 ha with ⟨h1, h2⟩
  rcases le_total 0 n with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (n - 1)]
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (n + 1)]

/-- `T₄ = Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2})`. -/
theorem n73a_T4_eq :
    Tser (K := K) 4 = ∑' m : ℤ, ((pp : K⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
      (pp : K⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2)) := by
  have s1 := n73a_summable_pp (K := K) (fun n ↦ 15 * n ^ 2 + (5 - 3 * 4) * n) 15
    (fun n ↦ by linarith [n73a_abs_le (-7) 0 (by norm_num) le_rfl n])
  have s2 := n73a_summable_pp (K := K) (fun n ↦ 15 * n ^ 2 + (5 + 3 * 4) * n + 4) 15
    (fun n ↦ by linarith [n73a_abs_le 17 4 (by norm_num) (by norm_num) n])
  have s3 := n73a_summable_pp (K := K) (fun m ↦ 15 * m ^ 2 + 7 * m) 15
    (fun n ↦ by linarith [n73a_abs_le 7 0 (by norm_num) le_rfl n])
  have s4 := n73a_summable_pp (K := K) (fun m ↦ 15 * m ^ 2 + 13 * m + 2) 15
    (fun n ↦ by linarith [n73a_abs_le 13 2 (by norm_num) (by norm_num) n])
  rw [Tser, show (fun n ↦ Tt (K := K) 4 n) = fun n ↦ (pp : K⸨X⸩) ^ (15 * n ^ 2 + (5 - 3 * 4) * n) -
      (pp : K⸨X⸩) ^ (15 * n ^ 2 + (5 + 3 * 4) * n + 4) from funext fun n ↦ rfl,
    s1.tsum_sub s2, s3.tsum_sub s4]
  congr 1
  · rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; funext m; simp only [Equiv.neg_apply]; congr 1; ring
  · let e : ℤ ≃ ℤ := ⟨fun m ↦ -m - 1, fun n ↦ -n - 1, fun m ↦ by simp, fun m ↦ by simp⟩
    rw [← e.tsum_eq]
    congr 1; funext m; simp only [e, Equiv.coe_fn_mk]; congr 1; ring

/-- **Observation M2 (ii)** of v85: `(Q;Q)∞·Σ_{k≥1} Q^{k²}/(Q;Q)_{2k−1}
= Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞ = Q·Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2})`, and Rogers' identity
`Σ_{n≥0} Q^{n²+2n}/(Q)_{2n+1} = 1/((Q;Q²)∞(Q⁸, Q¹²; Q²⁰)∞)`.

Scope: identities in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`), the sums unordered in the
`X`-adic topology (`Σ_{k≥1}` as a sum over `k − 1 ∈ ℕ`); v85's numerical checks at complex `Q`
are not restated. The series–theta equality is Theorem 118 of v107; the product form comes from
the quintuple product identity.

[formalises: v85 Observation M2 (ii)] -/
theorem n73a_obsM2_ii :
    ((pp : K⸨X⸩); pp)_∞ * ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / ((pp : K⸨X⸩); pp)_(2 * k + 1) =
      pp * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ /
        (((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞)) ∧
    pp * (((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ /
        (((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞)) =
      pp * ∑' m : ℤ, ((pp : K⸨X⸩) ^ (15 * m ^ 2 + 7 * m) -
        (pp : K⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 2)) ∧
    ∑' n : ℕ, (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) / ((pp : K⸨X⸩); pp)_(2 * n + 1) =
      1 / (((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_∞ * ((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ *
        ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞) := by
  have hT := (theorem118 (K := K)).2.2.2
  have hne : ∀ k : ℕ, k ≠ 0 → ∀ a : ℕ, a ≠ 0 →
      (((pp : K⸨X⸩) ^ a; (pp : K⸨X⸩) ^ k)_∞) ≠ 0 := fun k hk a ha ↦
    (isUnit_qPochhammerInf (n73a_pp_tn a ha) (n73a_pp_tn k hk)).ne_zero
  have h8 := hne 20 (by norm_num) 8 (by norm_num)
  have h12 := hne 20 (by norm_num) 12 (by norm_num)
  have hP : Tser (K := K) 4 = ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ /
      (((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞) := by
    rw [n73a_T4_prod, n73a_poch_split]
    field_simp
  have hz : ∑' k : ℕ, (pp : K⸨X⸩) ^ ((k + 1) ^ 2) / ((pp : K⸨X⸩); pp)_(2 * k + 1) =
      pp * zR 1 1 := by
    rw [zR, ← tsum_mul_left]
    congr 1; funext k
    rw [mul_div_assoc', ← pow_succ']
    congr 2; ring
  have hz2 : ∑' n : ℕ, (pp : K⸨X⸩) ^ (n ^ 2 + 2 * n) / ((pp : K⸨X⸩); pp)_(2 * n + 1) =
      zR 1 1 := by
    rw [zR]; congr 1; funext n; congr 2; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hz, mul_left_comm, hT, hP]
  · rw [← hP, n73a_T4_eq]
  · rw [hz2]
    have hsplit := qPochhammerInf_eq_mul_sq (pp : K⸨X⸩) isTopNil_pp
    rw [← pow_two] at hsplit
    have h2 := hne 2 (by norm_num) 2 (by norm_num)
    have h1 : ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_∞ ≠ 0 := by
      have := hne 2 (by norm_num) 1 (by norm_num); rwa [pow_one] at this
    rw [hsplit, hP] at hT
    have h3 : ((pp : K⸨X⸩); (pp : K⸨X⸩) ^ 2)_∞ * ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ * zR 1 1 *
        (((pp : K⸨X⸩) ^ 8; (pp : K⸨X⸩) ^ 20)_∞ * ((pp : K⸨X⸩) ^ 12; (pp : K⸨X⸩) ^ 20)_∞) =
        ((pp : K⸨X⸩) ^ 2; (pp : K⸨X⸩) ^ 2)_∞ := by
      rw [hT]; field_simp
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h1 h8) h12)]
    refine mul_left_cancel₀ h2 ?_
    linear_combination h3

end MockTheta.N73
