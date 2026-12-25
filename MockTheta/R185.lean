module

public import MockTheta.R166
import Mathlib.Tactic

/-!
# v185 Lemma P181, the series identity

`Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j`.
Both sides solve `X(z) + (1 + zq)·X(zq) = 2` and tend to `1` along `z q^n`.
-/

@[expose] public section

open Filter Topology WithZero Finset
open scoped QTheory LaurentSeries

namespace MockTheta.RK

open MockTheta.Theorem31 MockTheta.PropN

variable {K : Type*} [Field K]

lemma rk_eq_zero_of_v {x : K⸨X⸩} (h : ∀ n : ℕ, Valued.v x ≤ exp (-(n : ℤ))) : x = 0 := by
  have ht : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 0) :=
    LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ by
      filter_upwards [eventually_ge_atTop D.toNat] with n hn
      exact (h n).trans (exp_le_exp.2 (by omega))
  exact tendsto_nhds_unique tendsto_const_nhds ht

lemma rk_v_le_one_pp {w : K⸨X⸩} (hw : Valued.v w ≤ 1) (k : ℕ) :
    Valued.v (w * (pp : K⸨X⸩) ^ k) ≤ 1 := by
  rw [map_mul, ← zpow_natCast, rk_v_pp_zpow]
  exact mul_le_one' hw (by rw [← exp_zero]; exact exp_le_exp.2 (by omega))

lemma rk_v_poch_le {a : K⸨X⸩} (ha : Valued.v a ≤ 1) (j : ℕ) :
    Valued.v ((-a; (pp : K⸨X⸩))_j) ≤ 1 := by
  rw [qPochhammer, map_prod]
  refine prod_le_one fun i _ ↦ ?_
  rw [sub_eq_add_neg]
  refine rk_v_add_le (by simp) ?_
  rw [Valuation.map_neg, neg_mul, Valuation.map_neg]
  exact rk_v_le_one_pp ha i

/-- The terms of the left side. -/
noncomputable def rk_Ft (z : K⸨X⸩) (m : ℕ) : K⸨X⸩ := (-z) ^ m * pp ^ (m + 1).choose 2 / rk_p m

/-- The terms of the sum on the right side. -/
noncomputable def rk_Rt (z : K⸨X⸩) (j : ℕ) : K⸨X⸩ := (-1) ^ j * pp ^ (j + 1) * (-(z * pp); pp)_j

lemma rk_v_Ft {z : K⸨X⸩} (hz : Valued.v z ≤ 1) (m : ℕ) :
    Valued.v (rk_Ft z m) ≤ exp (-(((m + 1).choose 2 : ℕ) : ℤ)) := by
  rw [rk_Ft, map_div₀, map_mul, rk_p, rk_v_poch, div_one, ← zpow_natCast (pp : K⸨X⸩),
    rk_v_pp_zpow, map_pow, Valuation.map_neg]
  calc _ ≤ 1 * exp (-(((m + 1).choose 2 : ℕ) : ℤ)) := by gcongr; exact pow_le_one₀ zero_le hz
    _ = _ := one_mul _

lemma rk_summable_Ft {z : K⸨X⸩} (hz : Valued.v z ≤ 1) : Summable (rk_Ft z) :=
  LaurentSeries.summable_of_valuation_le 0 fun m ↦ (rk_v_Ft hz m).trans (exp_le_exp.2 (by
    have := rk_two_choose m; nlinarith))

lemma rk_v_Rt {z : K⸨X⸩} (hz : Valued.v z ≤ 1) (j : ℕ) :
    Valued.v (rk_Rt z j) ≤ exp (-((j : ℤ) + 1)) := by
  rw [rk_Rt, map_mul, map_mul, rk_v_neg_one_pow, one_mul, ← zpow_natCast (pp : K⸨X⸩),
    rk_v_pp_zpow]
  calc _ ≤ exp (-(((j + 1 : ℕ) : ℤ))) * 1 := by
        gcongr; exact rk_v_poch_le (rk_v_le_one_pp hz 1 |>.trans_eq' (by rw [pow_one])) j
    _ = _ := by push_cast; rw [mul_one]

lemma rk_summable_Rt {z : K⸨X⸩} (hz : Valued.v z ≤ 1) : Summable (rk_Rt z) :=
  LaurentSeries.summable_of_valuation_le 0 fun j ↦ (rk_v_Rt hz j).trans (exp_le_exp.2 (by omega))

/-- The left side `F(z)`. -/
noncomputable def rk_FF (z : K⸨X⸩) : K⸨X⸩ := ∑' m, rk_Ft z m

/-- The right side `R(z)`. -/
noncomputable def rk_RR (z : K⸨X⸩) : K⸨X⸩ := 1 - z * ∑' j, rk_Rt z j

/-- `A(w) + (1 + wq)·A(wq) = 2`, whenever both series converge. -/
lemma rk_FF_eq' {w : K⸨X⸩} (s1 : Summable (rk_Ft w)) (s2 : Summable (rk_Ft (w * pp))) :
    rk_FF w + (1 + w * pp) * rk_FF (w * pp) = 2 := by
  have key : rk_FF w + rk_FF (w * pp) = 2 - w * pp * rk_FF (w * pp) := by
    rw [rk_FF, rk_FF, ← s1.tsum_add s2, (s1.add s2).tsum_eq_zero_add, ← tsum_mul_left]
    have h0 : rk_Ft w 0 + rk_Ft (w * pp) 0 = 2 := by
      simp [rk_Ft, rk_p, qPochhammer_zero]; norm_num
    rw [h0, sub_eq_add_neg, ← tsum_neg]
    congr 1
    refine tsum_congr fun m ↦ ?_
    have h1 := rk_one_add_ne (K := K) m
    have h2 := rk_poch_ne (K := K) m
    rw [← rk_p] at h2
    simp only [rk_Ft]
    rw [rk_p_succ, show (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring, pow_add (pp : K⸨X⸩)]
    field_simp
    ring
  linear_combination key

lemma rk_FF_eq {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    rk_FF w + (1 + w * pp) * rk_FF (w * pp) = 2 :=
  rk_FF_eq' (rk_summable_Ft hw) (rk_summable_Ft (by simpa using rk_v_le_one_pp hw 1))

/-- `R(w) + (1 + wq)·R(wq) = 2`, whenever the series of `R(w)` converges. -/
lemma rk_RR_eq' {w : K⸨X⸩} (s1 : Summable (rk_Rt w)) :
    rk_RR w + (1 + w * pp) * rk_RR (w * pp) = 2 := by
  have hstep : ∀ j : ℕ, (1 + w * pp) * (pp * rk_Rt (w * pp) j) = -rk_Rt w (j + 1) := fun j ↦ by
    rw [rk_Rt, rk_Rt, qPochhammer_succ, show -(w * pp) * pp = -(w * pp * pp) by ring]
    ring
  have e : (1 + w * pp) * (w * pp * ∑' j, rk_Rt (w * pp) j) = -(w * ∑' j, rk_Rt w (j + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_neg]
    exact tsum_congr fun j ↦ by linear_combination w * hstep j
  rw [rk_RR, rk_RR, s1.tsum_eq_zero_add]
  have h0 : rk_Rt w 0 = pp := by simp [rk_Rt, qPochhammer_zero]
  rw [h0]
  linear_combination -e

lemma rk_RR_eq {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    rk_RR w + (1 + w * pp) * rk_RR (w * pp) = 2 :=
  rk_RR_eq' (rk_summable_Rt hw)

lemma rk_FF_sub_one {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    Valued.v (rk_FF w - 1) ≤ Valued.v w := by
  have hs := rk_summable_Ft hw
  rw [rk_FF, hs.tsum_eq_zero_add]
  have h0 : rk_Ft w 0 = 1 := by simp [rk_Ft, rk_p, qPochhammer_zero]
  rw [h0, add_sub_cancel_left]
  rcases eq_or_ne (Valued.v w) 0 with h | h
  · have : w = 0 := (Valuation.zero_iff _).1 h
    subst this
    simp [rk_Ft]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 h
  have hexp : Valued.v w = exp (Multiplicative.toAdd a) := by rw [← ha]; rfl
  rw [hexp]
  refine LaurentSeries.valuation_le_of_hasSum ((summable_nat_add_iff 1).2 hs).hasSum _
    fun m ↦ ?_
  rw [← hexp, rk_Ft, map_div₀, map_mul, rk_p, rk_v_poch, div_one, map_pow, Valuation.map_neg,
    pow_succ, ← zpow_natCast (pp : K⸨X⸩), rk_v_pp_zpow]
  calc _ ≤ 1 * Valued.v w * 1 := by
        gcongr
        · exact pow_le_one₀ zero_le hw
        · rw [← exp_zero]; exact exp_le_exp.2 (by omega)
    _ = _ := by rw [one_mul, mul_one]

lemma rk_RR_sub_one {w : K⸨X⸩} (hw : Valued.v w ≤ 1) :
    Valued.v (rk_RR w - 1) ≤ Valued.v w := by
  have hs := rk_summable_Rt hw
  have hS : Valued.v (∑' j, rk_Rt w j) ≤ 1 := by
    have := LaurentSeries.valuation_le_of_hasSum hs.hasSum 0 fun j ↦ (rk_v_Rt hw j).trans
      (exp_le_exp.2 (by omega))
    simpa using this
  rw [rk_RR, sub_sub_cancel_left, Valuation.map_neg, map_mul]
  calc _ ≤ Valued.v w * 1 := by gcongr
    _ = _ := mul_one _

/-- **Lemma P181** (v185), the series identity, for `v(z) ≤ 1`. -/
lemma rk_P181 {z : K⸨X⸩} (hz : Valued.v z ≤ 1) : rk_FF z = rk_RR z := by
  have hzn : ∀ n : ℕ, Valued.v (z * (pp : K⸨X⸩) ^ n) ≤ 1 := rk_v_le_one_pp hz
  have hD : ∀ n : ℕ, ∃ c : K⸨X⸩, Valued.v c ≤ 1 ∧
      rk_FF z - rk_RR z = c * (rk_FF (z * pp ^ n) - rk_RR (z * pp ^ n)) := by
    intro n
    induction n with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, h⟩ := ih
      have e1 := rk_FF_eq (hzn n)
      have e2 := rk_RR_eq (hzn n)
      rw [mul_assoc, ← pow_succ] at e1 e2
      refine ⟨c * -(1 + z * pp ^ (n + 1)), ?_, ?_⟩
      · rw [map_mul, Valuation.map_neg]
        exact mul_le_one' hc (rk_v_add_le (by simp) (hzn _))
      · rw [h]; linear_combination c * (e1 - e2)
  refine sub_eq_zero.1 (rk_eq_zero_of_v fun n ↦ ?_)
  obtain ⟨c, hc, h⟩ := hD n
  have hv : Valued.v (z * (pp : K⸨X⸩) ^ n) ≤ exp (-(n : ℤ)) := by
    rw [map_mul, ← zpow_natCast, rk_v_pp_zpow]
    calc _ ≤ 1 * exp (-(n : ℤ)) := by gcongr
      _ = _ := one_mul _
  rw [h, map_mul, show rk_FF (z * pp ^ n) - rk_RR (z * pp ^ n) =
    (rk_FF (z * pp ^ n) - 1) - (rk_RR (z * pp ^ n) - 1) by ring]
  calc _ ≤ 1 * Valued.v ((rk_FF (z * pp ^ n) - 1) - (rk_RR (z * pp ^ n) - 1)) := by gcongr
    _ ≤ _ := by
      rw [one_mul]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · exact (rk_FF_sub_one (hzn n)).trans hv
      · exact (rk_RR_sub_one (hzn n)).trans hv

/-- **Lemma P181** (v185), the series identity:
`Σ_{m≥0} (−z)^m q^{m(m+1)/2}/(−q; q)_m = 1 − z·Σ_{j≥0} (−1)^j q^{j+1}(−zq; q)_j`.

Scope: in `K((q))`, `K` any field, for every `z` with `v(z) ≤ 1` (the text: `|q| < 1` and all
complex `z`); `q^{m(m+1)/2}` is `q^{C(m+1, 2)}`. The decomposition `d437 = E − U·V₀` (with its
explicit `E`) is not formalised.

[formalises: v185 Lemma P181 (the series identity)] -/
theorem lemmaP181 (z : K⸨X⸩) (hz : Valued.v z ≤ 1) :
    ∑' m : ℕ, (-z) ^ m * (pp : K⸨X⸩) ^ (m + 1).choose 2 / rk_p m =
      1 - z * ∑' j : ℕ, (-1) ^ j * (pp : K⸨X⸩) ^ (j + 1) * (-(z * pp); pp)_j :=
  rk_P181 hz

end MockTheta.RK
