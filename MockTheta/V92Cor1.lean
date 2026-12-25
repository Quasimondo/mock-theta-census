module

public import MockTheta.V92T95
public import MockTheta.Characters
public import QSeries.Identities.Expand
import Mathlib.Tactic

/-!
# v92 Corollary 1 without hypothesis: the boundary sum is `𝔇`

The sum over the boundary `|10n + 3| = |6ν + 1|` of the cone is
`Σ_m (Q^{15m²+23m+9} − Q^{15m²+13m+3})` (the two lines `(n, ν) = (3m+1, 5m+2)` and
`(3m+2, −5m−4)`), which is `Q·T₄(Q)`; and `𝔇 = Q·(Q)∞·z₁₁(Q) = Q·T₄(Q)` by Theorem 118 of v107
(`MockTheta.V104.theorem118`, there with `q = X`; here `Q = X⁴`, through `X ↦ X⁴`,
`QSeries.Identities.expandL`).
-/

@[expose] public section

open Finset PowerSeries Filter WithZero Function
open scoped QTheory LaurentSeries

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85 QSeries.Identities

variable {K : Type*} [Field K]

lemma ve_v_pp_zpow (z : ℤ) : Valued.v ((pp : K⸨X⸩) ^ z) = exp (-z) := by
  rw [map_zpow₀, v_pp, ← exp_zsmul]
  simp

/-- A family over `ℤ` with `v(f n) ≤ e^{−|n|}` is summable. -/
lemma ve_summable_int {f : ℤ → K⸨X⸩} (h : ∀ n, Valued.v (f n) ≤ exp (-|n|)) :
    Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  have hfin : (Set.Icc (-D) D).Finite := Set.finite_Icc _ _
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  simp only [Set.mem_Icc, not_and_or, not_le] at hn
  refine (h n).trans (exp_le_exp.mpr ?_)
  have := le_abs_self n
  have := neg_le_abs n
  omega

lemma ve_quad (n b c : ℤ) (hc0 : 0 ≤ c) (hc : c ≤ 15) (hb : |b| ≤ 14 + c) :
    |n| ≤ 15 * n ^ 2 + b * n + c := by
  have h1 : -(|b| * |n|) ≤ b * n := by rw [← abs_mul]; exact neg_abs_le _
  have h2 : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
  have h3 := mul_le_mul_of_nonneg_right hb (abs_nonneg n)
  rcases (show |n| = 0 ∨ 1 ≤ |n| by have := abs_nonneg n; omega) with h | h
  · rw [abs_eq_zero.mp h]; simpa using hc0
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℤ) ≤ 15 * |n| - c)]

lemma ve_eX : expandL 4 (pp : K⸨X⸩) = ve_Q := expandL_X (N := 4)

lemma ve_expand_zpow (z : ℤ) : expandL 4 ((pp : K⸨X⸩) ^ z) = (ve_Q : K⸨X⸩) ^ z := by
  rw [map_zpow₀, ve_eX]

lemma ve_expand_qPoch (n : ℕ) : expandL 4 (((pp : K⸨X⸩); pp)_n) = ((ve_Q : K⸨X⸩); ve_Q)_n := by
  simp only [qPochhammer, map_prod, map_sub, map_one, map_mul, map_pow, ve_eX]

lemma ve_expand_E : expandL 4 (((pp : K⸨X⸩); pp)_∞) = (ve_E : K⸨X⸩) := by
  rw [expandL_qPochhammerInf (N := 4) _ V104.isTopNil_pp, ve_eX]

lemma ve_v_zpow_le {z : ℤ} {D : ℤ} (h : D ≤ z) : Valued.v ((pp : K⸨X⸩) ^ z) ≤ exp (-D) := by
  rw [ve_v_pp_zpow, exp_le_exp]; omega

/-! ### `𝔇 = Q·T₄(Q)` -/

/-- The terms of `z₁₁`. -/
noncomputable def ve_zt (j : ℕ) : K⸨X⸩ :=
  (pp : K⸨X⸩) ^ (j ^ 2 + 1 * j + 1 * j) / (pp; pp)_(2 * j + 1)

lemma ve_expand_zt (j : ℕ) :
    expandL 4 (ve_zt (K := K) j) = ve_Q ^ (j ^ 2 + 2 * j) / (ve_Q; ve_Q)_(2 * j + 1) := by
  rw [ve_zt, map_div₀, map_pow, ve_eX, ve_expand_qPoch]
  congr 2; ring

lemma ve_summable_zt : Summable (ve_zt (K := K)) := by
  refine LaurentSeries.summable_of_valuation_le 0 fun j ↦ ?_
  rw [add_zero]
  refine (valuation_expandL_le_iff (N := 4) (ve_zt j) j).mp ?_
  rw [ve_expand_zt, map_div₀, v_qPoch, div_one, ve_v_Qpow, exp_le_exp]
  push_cast; nlinarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]

lemma ve_summable_Tt : Summable (V104.Tt (K := K) 4) := by
  refine ve_summable_int fun n ↦ ?_
  rw [V104.Tt]
  refine Valuation.map_sub_le _ (ve_v_zpow_le ?_) (ve_v_zpow_le ?_)
  · have := ve_quad n (-7) 0 le_rfl (by norm_num) (by norm_num); linarith
  · have := ve_quad n 17 4 (by norm_num) (by norm_num) (by norm_num); linarith

lemma ve_D_eq_T4 : (ve_D : K⸨X⸩) = ve_Q * expandL 4 (V104.Tser 4) := by
  rw [← (V104.theorem118 (K := K)).2.2.2, map_mul, ve_expand_E,
    show V104.zR (K := K) 1 1 = ∑' j, ve_zt j from rfl, expandL_tsum ve_summable_zt, ve_D,
    ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  rw [ve_expand_zt, ve_g, show a + a + 1 = 2 * a + 1 by ring,
    show (a + 1) * (a + 1) = (a ^ 2 + 2 * a) + 1 by ring, pow_succ]
  ring

lemma ve_vQz {z D : ℤ} (h : D ≤ 4 * z) : Valued.v ((ve_Q : K⸨X⸩) ^ z) ≤ exp (-D) := by
  rw [map_zpow₀, map_pow, v_pp, ← exp_nsmul, ← exp_zsmul, exp_le_exp]
  simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; omega

/-- `𝔇 = Σ_m Q^{15m²+23m+9} − Σ_m Q^{15m²+13m+3}`. -/
lemma ve_D_eq_sums :
    (ve_D : K⸨X⸩) = ∑' n : ℤ, (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 23 * n + 9) -
      ∑' n : ℤ, (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 13 * n + 3) := by
  have hQ : (ve_Q : K⸨X⸩) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have sA : Summable fun n : ℤ ↦ (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + (5 - 3 * 4) * n) :=
    ve_summable_int fun n ↦ ve_vQz (by
      have := ve_quad n (-7) 0 le_rfl (by norm_num) (by norm_num)
      have := abs_nonneg n; linarith)
  have sB : Summable fun n : ℤ ↦ (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + (5 + 3 * 4) * n + 4) :=
    ve_summable_int fun n ↦ ve_vQz (by
      have := ve_quad n 17 4 (by norm_num) (by norm_num) (by norm_num)
      have := abs_nonneg n; linarith)
  rw [ve_D_eq_T4, V104.Tser, expandL_tsum ve_summable_Tt]
  simp only [V104.Tt, map_sub, ve_expand_zpow]
  rw [sA.tsum_sub sB, mul_sub, ← tsum_mul_left, ← tsum_mul_left]
  congr 1
  · rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.coe_addRight, ← zpow_one_add₀ hQ]
    congr 1; ring
  · rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    rw [Equiv.subLeft_apply, ← zpow_one_add₀ hQ]
    congr 1; ring

/-! ### The boundary sum -/

/-- The two lines of the boundary. -/
def ve_bd : ℤ ⊕ ℤ → ℤ × ℤ := Sum.elim (fun m ↦ (3 * m + 1, 5 * m + 2))
  (fun m ↦ (3 * m + 2, -5 * m - 4))

lemma ve_bd_inj : Injective ve_bd := by
  rintro (a | a) (b | b) h <;> simp only [ve_bd, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
  · congr 1; omega
  · omega
  · omega
  · congr 1; omega

/-- The summand of the boundary sum. -/
noncomputable def ve_bt (p : ℤ × ℤ) : K⸨X⸩ :=
  if |10 * p.1 + 3| = |6 * p.2 + 1| then ve_ct p else 0

lemma ve_bt_zero (p : ℤ × ℤ) (hp : p ∉ Set.range ve_bd) : ve_bt (K := K) p = 0 := by
  rw [ve_bt]
  refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hp
  rcases abs_eq_abs.mp h with h | h
  · exact ⟨Sum.inl (p.1 / 3), by simp only [ve_bd, Sum.elim_inl]; ext <;> simp <;> omega⟩
  · exact ⟨Sum.inr (p.1 / 3), by simp only [ve_bd, Sum.elim_inr]; ext <;> simp <;> omega⟩

lemma ve_bt_inl (m : ℤ) :
    ve_bt (K := K) (ve_bd (Sum.inl m)) = -(ve_Q : K⸨X⸩) ^ (15 * m ^ 2 + 13 * m + 3) := by
  have h : |10 * (3 * m + 1) + 3| = |6 * (5 * m + 2) + 1| := by congr 1; ring
  simp only [ve_bt, ve_bd, Sum.elim_inl, h, reduceIte]
  rw [ve_ct, ve_e,
    show 3 * (5 * m + 2) ^ 2 + (5 * m + 2) - 5 * (3 * m + 1) ^ 2 - 3 * (3 * m + 1) =
      2 * (15 * m ^ 2 + 13 * m + 3) by ring, Int.mul_ediv_cancel_left _ two_ne_zero,
    Odd.neg_one_zpow ⟨4 * m + 1, by ring⟩]
  ring

lemma ve_bt_inr (m : ℤ) :
    ve_bt (K := K) (ve_bd (Sum.inr m)) = (ve_Q : K⸨X⸩) ^ (15 * m ^ 2 + 23 * m + 9) := by
  have h : |10 * (3 * m + 2) + 3| = |6 * (-5 * m - 4) + 1| := by
    rw [show 6 * (-5 * m - 4) + 1 = -(10 * (3 * m + 2) + 3) by ring, abs_neg]
  simp only [ve_bt, ve_bd, Sum.elim_inr, h, reduceIte]
  rw [ve_ct, ve_e,
    show 3 * (-5 * m - 4) ^ 2 + (-5 * m - 4) - 5 * (3 * m + 2) ^ 2 - 3 * (3 * m + 2) =
      2 * (15 * m ^ 2 + 23 * m + 9) by ring, Int.mul_ediv_cancel_left _ two_ne_zero,
    Even.neg_one_zpow ⟨-m - 1, by ring⟩]
  ring

/-- **The boundary sum is `𝔇`** (M2 (ii) of v85 in the form used by v92 Corollary 1). -/
theorem ve_Bd_eq_D : (ve_Bd : K⸨X⸩) = ve_D := by
  have sA : Summable fun n : ℤ ↦ (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 23 * n + 9) :=
    ve_summable_int fun n ↦ ve_vQz (by
      have := ve_quad n 23 9 (by norm_num) (by norm_num) (by norm_num)
      have := abs_nonneg n; linarith)
  have sB : Summable fun n : ℤ ↦ (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 13 * n + 3) :=
    ve_summable_int fun n ↦ ve_vQz (by
      have := ve_quad n 13 3 (by norm_num) (by norm_num) (by norm_num)
      have := abs_nonneg n; linarith)
  have h1 : HasSum (ve_bt (K := K) ∘ ve_bd) (-∑' n : ℤ, (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 13 * n + 3) +
      ∑' n : ℤ, (ve_Q : K⸨X⸩) ^ (15 * n ^ 2 + 23 * n + 9)) :=
    HasSum.sum (sB.hasSum.neg.congr_fun fun m ↦ by simp [ve_bt_inl])
      (sA.hasSum.congr_fun fun m ↦ by simp [ve_bt_inr])
  have h2 := (ve_bd_inj.hasSum_iff ve_bt_zero).mp h1
  rw [ve_Bd, ve_D_eq_sums]
  change ∑' p, ve_bt p = _
  rw [h2.tsum_eq]
  ring

/-- **Corollary 1** (v92), unconditional: Observation M2 (i) of v85 is equivalent to
(open cone sum) `= −½(𝔐 + 𝔇)`, and M2 is equivalent to `P = −½𝔐`.

Scope: in `K⸨X⸩`, `Q = X⁴`, `2 ≠ 0` in `K`, as `corollary1`; the boundary identity
`𝔇 = ` boundary sum, a hypothesis there, is proved here (`ve_Bd_eq_D`, from v107 Theorem 118).
[formalises: v92 Corollary 1] -/
theorem corollary1_whole (hK : (2 : K) ≠ 0) :
    ((ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = 2 * (ve_O : K⸨X⸩)) ↔
        (ve_O : K⸨X⸩) = -((ve_M + ve_D) / 2)) ∧
      ((ve_HiE (-1) * ve_TtE 1 + ve_HiE 1 * ve_TtE (-1) = 2 * (ve_O : K⸨X⸩) ∧
          (ve_D : K⸨X⸩) = ve_Bd) ↔
          (ve_O : K⸨X⸩) + ve_Bd / 2 = -((ve_M : K⸨X⸩) / 2)) :=
  ⟨(corollary1 hK).1, (corollary1 hK).2 ve_Bd_eq_D⟩

end MockTheta.V92
