module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Power-log sums are not exponentially small

`powLog_coeff_zero`: if `‖Σ_{q ∈ S} β_q y^{a_q} (log y)^{m_q}‖ ≤ C e^{−δy}` for all large `y`
(`S` a finite set of pairs `(a, m) ∈ ℝ × ℕ`, `δ > 0`), then `β_q = 0` for every `q ∈ S`.
(The largest pair in the lexicographic order dominates.)
-/

@[expose] public section

open Filter Topology Real

noncomputable section

namespace QSeries.Analytic

/-- The function `y^a (log y)^m`. -/
def powLog (q : ℝ × ℕ) (y : ℝ) : ℝ := y ^ q.1 * Real.log y ^ q.2

lemma powLog_ratio_tendsto {q q' : ℝ × ℕ} (h : toLex q < toLex q') :
    Tendsto (fun y ↦ powLog q y / powLog q' y) atTop (𝓝 0) := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with h1 | ⟨h1, h2⟩
  · -- a smaller power of `y`
    have ho := (isLittleO_log_rpow_rpow_atTop (q.2 : ℝ) (by linarith : 0 < q'.1 - q.1))
    have ht := ho.tendsto_div_nhds_zero
    have htn : Tendsto (fun y ↦ ‖Real.log y ^ (q.2 : ℝ) / y ^ (q'.1 - q.1)‖) atTop (𝓝 0) := by
      simpa using ht.norm
    refine squeeze_zero_norm' ?_ htn
    · filter_upwards [eventually_ge_atTop (Real.exp 1)] with y hy
      have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy
      have hl : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
      have hl0 : 0 < Real.log y := by linarith
      simp only [powLog]
      rw [Real.rpow_natCast, norm_div, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < y ^ q.1 *
          Real.log y ^ q.2), abs_of_pos (by positivity : 0 < y ^ q'.1 * Real.log y ^ q'.2),
        abs_of_pos (by positivity : 0 < Real.log y ^ q.2),
        abs_of_pos (by positivity : 0 < y ^ (q'.1 - q.1)), Real.rpow_sub hy0]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ Real.log y ^ q'.2 := one_le_pow₀ hl
      have hp : 0 < y ^ q.1 * Real.log y ^ q.2 * y ^ q'.1 := by positivity
      field_simp
      nlinarith
  · -- the same power of `y`, a smaller power of `log y`
    have hk : 1 ≤ q'.2 - q.2 := by omega
    have hlog : Tendsto (fun y ↦ (Real.log y ^ (q'.2 - q.2))⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by omega)).comp tendsto_log_atTop).inv_tendsto_atTop
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with y hy
    have hy0 : 0 < y := by linarith
    have hl0 : 0 < Real.log y := Real.log_pos hy
    simp only [powLog, h1]
    have : Real.log y ^ q'.2 = Real.log y ^ q.2 * Real.log y ^ (q'.2 - q.2) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    field_simp

/-- **Power-log sums are not exponentially small.** -/
theorem powLog_coeff_zero (S : Finset (ℝ × ℕ)) (β : ℝ × ℕ → ℂ) {C δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ y in atTop, ‖∑ q ∈ S, β q * (powLog q y : ℂ)‖ ≤ C * Real.exp (-(δ * y))) :
    ∀ q ∈ S, β q = 0 := by
  by_contra hne
  push Not at hne
  set S' := S.filter fun q ↦ β q ≠ 0
  have hS' : S'.Nonempty := by
    obtain ⟨q, hq, hb⟩ := hne
    exact ⟨q, Finset.mem_filter.2 ⟨hq, hb⟩⟩
  obtain ⟨q₀, hq₀, hmax⟩ := S'.exists_max_image toLex hS'
  have hβ0 : β q₀ ≠ 0 := (Finset.mem_filter.1 hq₀).2
  -- the sum over `S` is the sum over `S'`
  have hsum : ∀ y, ∑ q ∈ S, β q * (powLog q y : ℂ) = ∑ q ∈ S', β q * (powLog q y : ℂ) := by
    intro y
    rw [Finset.sum_filter_of_ne]
    intro q _ hq hb
    exact hq (by rw [hb, zero_mul])
  -- divided by the dominant term it tends to `β q₀`
  have hlim : Tendsto (fun y ↦ ∑ q ∈ S', β q * ((powLog q y / powLog q₀ y : ℝ) : ℂ)) atTop
      (𝓝 (∑ q ∈ S', β q * (if q = q₀ then 1 else 0))) := by
    refine tendsto_finsetSum _ fun q hq ↦ (tendsto_const_nhds.mul ?_)
    by_cases hqq : q = q₀
    · subst hqq
      simp only [ite_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with y hy
      have hl0 : 0 < Real.log y := Real.log_pos hy
      have : powLog q y ≠ 0 := by simp only [powLog]; positivity
      rw [div_self this, Complex.ofReal_one]
    · simp only [hqq, ite_false]
      have hlt : toLex q < toLex q₀ := lt_of_le_of_ne (hmax q hq) (by
        intro e; exact hqq (toLex.injective e))
      have := (powLog_ratio_tendsto hlt)
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa only [Function.comp_def, Complex.ofReal_zero] using this
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hq₀, ite_true] at hlim
  -- but it also tends to `0`
  have hzero : Tendsto (fun y ↦ ∑ q ∈ S', β q * ((powLog q y / powLog q₀ y : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    have hdec : Tendsto (fun y ↦ |C| * (y ^ (-q₀.1) * Real.exp (-δ * y))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-q₀.1) δ hδ).const_mul |C|
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with y hy hye
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hye
    have hl : 1 ≤ Real.log y := by rwa [Real.le_log_iff_exp_le hy0]
    have hw : 0 < powLog q₀ y := by simp only [powLog]; positivity
    have e : ∑ q ∈ S', β q * ((powLog q y / powLog q₀ y : ℝ) : ℂ) =
        (∑ q ∈ S, β q * (powLog q y : ℂ)) * ((powLog q₀ y)⁻¹ : ℝ) := by
      rw [hsum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      push_cast; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hw]
    have h1 : 1 ≤ Real.log y ^ q₀.2 := one_le_pow₀ hl
    have h2 : powLog q₀ y ≥ y ^ q₀.1 := by
      simp only [powLog]
      nlinarith [Real.rpow_pos_of_pos hy0 q₀.1]
    calc ‖∑ q ∈ S, β q * (powLog q y : ℂ)‖ * (powLog q₀ y)⁻¹
        ≤ |C| * Real.exp (-(δ * y)) * (y ^ q₀.1)⁻¹ := by
          have hb : ‖∑ q ∈ S, β q * (powLog q y : ℂ)‖ ≤ |C| * Real.exp (-(δ * y)) :=
            hy.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
          have hp := Real.rpow_pos_of_pos hy0 q₀.1
          gcongr
      _ = |C| * (y ^ (-q₀.1) * Real.exp (-δ * y)) := by
          rw [Real.rpow_neg hy0.le]; ring_nf
  exact hβ0 (tendsto_nhds_unique hlim hzero)

end QSeries.Analytic
