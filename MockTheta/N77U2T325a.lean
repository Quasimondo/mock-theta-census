module

public import Mathlib
import Mathlib.Tactic

/-!
# Transfer lemmas for growth exponents along a ray

For functions `F, G : ℝ → ℂ` of `r > 0` with `‖G − F‖ ≤ K/√r`:

* `n77_u2_lim_transfer`: if `2πr log‖F‖ → m > 0` then `2πr log‖G‖ → m`;
* `n77_u2_limsup_transfer`: if `2πr log‖F‖ → 0` then `limsup 2πr log‖G‖ ≤ 0`;
* `n77_u2_absorb`: `B = T(1 + η) + E` with `|T| ≥ (p/√r)e^{g/(2πr)}`, `g > 0`, gives
  `B = T(1 + η′)` with `|η′ − η| ≤ (K/p)(2π/g)r`.
-/

@[expose] public section

open Complex Filter Topology Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `(K/√r)e^{−c/r} ≤ (2K/c²)r` for `0 < r ≤ 1`, `c > 0`, `K ≥ 0`. -/
lemma n77_u2_exp_small {K c r : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1) :
    K / Real.sqrt r * Real.exp (-(c / r)) ≤ 2 * K / c ^ 2 * r := by
  have hsr : r ≤ Real.sqrt r := by
    have := Real.sqrt_le_sqrt hr1
    rw [Real.sqrt_one] at this
    nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
  have hs0 : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / r by positivity)
  have he : Real.exp (-(c / r)) ≤ 2 * r ^ 2 / c ^ 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans ?_ hq
    rw [inv_div, div_pow]
    have : c ^ 2 / (2 * r ^ 2) = (c ^ 2 / r ^ 2) / 2 := by ring
    rw [this]; nlinarith [div_pos hc hr]
  calc K / Real.sqrt r * Real.exp (-(c / r)) ≤ K / r * (2 * r ^ 2 / c ^ 2) := by
        apply mul_le_mul (div_le_div_of_nonneg_left hK hr hsr) he (Real.exp_pos _).le
        positivity
    _ = 2 * K / c ^ 2 * r := by field_simp

lemma n77_u2_tendsto_r : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

/-- If `2πr log‖F‖ → m > 0` and `‖G − F‖ ≤ K/√r` near `0⁺`, then `2πr log‖G‖ → m`. -/
theorem n77_u2_lim_transfer {F G : ℝ → ℂ} {m K : ℝ} (hm : 0 < m)
    (hF : Tendsto (fun r ↦ 2 * π * r * Real.log ‖F r‖) (𝓝[>] 0) (𝓝 m))
    (hG : ∀ᶠ r in 𝓝[>] 0, ‖G r - F r‖ ≤ K / Real.sqrt r) :
    Tendsto (fun r ↦ 2 * π * r * Real.log ‖G r‖) (𝓝[>] 0) (𝓝 m) := by
  have hpi := Real.pi_pos
  set c := m / (4 * π) with hc
  have hc0 : 0 < c := by positivity
  have hF2 : ∀ᶠ r in 𝓝[>] 0, m / 2 < 2 * π * r * Real.log ‖F r‖ :=
    hF.eventually (lt_mem_nhds (by linarith))
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact ⟨hr.1, hr.2.le⟩
  have hK : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ K := by
    filter_upwards [hG, hpos] with r h1 h2
    have := (norm_nonneg _).trans h1
    exact (div_nonneg_iff.1 this).elim (fun h ↦ h.1) fun h ↦ by
      have := Real.sqrt_pos.2 h2.1; linarith [h.2]
  -- `‖F‖ ≥ e^{c/r}`
  have hFbig : ∀ᶠ r in 𝓝[>] (0 : ℝ), Real.exp (c / r) ≤ ‖F r‖ := by
    filter_upwards [hF2, hpos] with r h1 h2
    have hlog : c / r < Real.log ‖F r‖ := by
      rw [hc, div_lt_iff₀ h2.1]
      have : m / 2 < 2 * π * (r * Real.log ‖F r‖) := by linarith
      field_simp; nlinarith
    have hF0 : 0 < ‖F r‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (F r)) with h | h
      · rw [← h, Real.log_zero] at hlog; exact absurd hlog (not_lt.2 (div_pos hc0 h2.1).le)
      · exact h
    exact (Real.exp_lt_exp.2 hlog |>.trans_eq (Real.exp_log hF0)).le
  -- the ratio `‖G‖/‖F‖ → 1`
  have hdev : Tendsto (fun r ↦ K / Real.sqrt r * Real.exp (-(c / r))) (𝓝[>] 0) (𝓝 0) := by
    have hup : Tendsto (fun r : ℝ ↦ 2 * K / c ^ 2 * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using n77_u2_tendsto_r.const_mul (2 * K / c ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hK] with r h'
      exact mul_nonneg (div_nonneg h' (Real.sqrt_nonneg _)) (Real.exp_pos _).le
    · filter_upwards [hpos, hK] with r h h' using n77_u2_exp_small h' hc0 h.1 h.2
  have hratio : Tendsto (fun r ↦ ‖G r‖ / ‖F r‖) (𝓝[>] 0) (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdev
    filter_upwards [hFbig, hG, hpos, hK] with r h1 h2 h3 h4
    have hF0 : 0 < ‖F r‖ := (Real.exp_pos _).trans_le h1
    rw [Real.norm_eq_abs, div_sub_one hF0.ne', abs_div, abs_of_pos hF0]
    have h5 : |‖G r‖ - ‖F r‖| ≤ K / Real.sqrt r :=
      (abs_norm_sub_norm_le _ _).trans h2
    rw [div_le_iff₀ hF0]
    calc |‖G r‖ - ‖F r‖| ≤ K / Real.sqrt r := h5
      _ = K / Real.sqrt r * Real.exp (-(c / r)) * Real.exp (c / r) := by
        rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ K / Real.sqrt r * Real.exp (-(c / r)) * ‖F r‖ := by
        apply mul_le_mul_of_nonneg_left h1
        have := Real.sqrt_pos.2 h3.1; positivity
  have hlog : Tendsto (fun r ↦ Real.log (‖G r‖ / ‖F r‖)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at this
    exact this
  have hprod : Tendsto (fun r ↦ 2 * π * r * Real.log (‖G r‖ / ‖F r‖)) (𝓝[>] 0) (𝓝 0) := by
    have := (n77_u2_tendsto_r.const_mul (2 * π)).mul hlog
    simpa [mul_assoc] using this
  have hsum := hF.add hprod
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  have hGpos : ∀ᶠ r in 𝓝[>] 0, (1 / 2 : ℝ) < ‖G r‖ / ‖F r‖ :=
    hratio.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [hGpos, hFbig] with r h1 h2
  have hF0 : 0 < ‖F r‖ := (Real.exp_pos _).trans_le h2
  have hG0 : ‖G r‖ ≠ 0 := by
    intro h; rw [h, zero_div] at h1; norm_num at h1
  rw [Real.log_div hG0 hF0.ne']
  ring

/-- If `2πr log‖F‖ → 0` and `‖G − F‖ ≤ K/√r`, then `limsup 2πr log‖G‖ ≤ 0`. -/
theorem n77_u2_limsup_transfer {F G : ℝ → ℂ} {K : ℝ}
    (hF : Tendsto (fun r ↦ 2 * π * r * Real.log ‖F r‖) (𝓝[>] 0) (𝓝 0))
    (hG : ∀ᶠ r in 𝓝[>] 0, ‖G r - F r‖ ≤ K / Real.sqrt r) :
    ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, 2 * π * r * Real.log ‖G r‖ ≤ η := by
  intro η hη
  have hpi := Real.pi_pos
  set c := η / (4 * π) with hc
  have hc0 : 0 < c := by positivity
  have hF2 : ∀ᶠ r in 𝓝[>] 0, 2 * π * r * Real.log ‖F r‖ < η / 2 :=
    hF.eventually (gt_mem_nhds (by linarith))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set x₀ := min 1 (min (η / (4 * π * Real.log 2)) (c ^ 2 / (2 * (|K| + 1)))) with hx₀
  have hx0 : 0 < x₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  filter_upwards [hF2, hG, Ioo_mem_nhdsGT hx0] with r h1 h2 h3
  have hr := h3.1
  have hr1 : r ≤ 1 := h3.2.le.trans (min_le_left _ _)
  have hr2 : r ≤ η / (4 * π * Real.log 2) :=
    h3.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ c ^ 2 / (2 * (|K| + 1)) :=
    h3.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- `‖F‖ ≤ e^{c/r}`
  have hFle : ‖F r‖ ≤ Real.exp (c / r) := by
    rcases eq_or_lt_of_le (norm_nonneg (F r)) with h | h
    · rw [← h]; exact (Real.exp_pos _).le
    · have : Real.log ‖F r‖ < c / r := by
        rw [hc, lt_div_iff₀ hr]
        have : 2 * π * (r * Real.log ‖F r‖) < η / 2 := by linarith
        field_simp; nlinarith
      exact (Real.exp_log h).symm.le.trans (Real.exp_le_exp.2 this.le)
  -- `K/√r ≤ e^{c/r}`
  have hKle : K / Real.sqrt r ≤ Real.exp (c / r) := by
    have hsr : r ≤ Real.sqrt r := by
      have := Real.sqrt_le_sqrt hr1
      rw [Real.sqrt_one] at this
      nlinarith [Real.sq_sqrt hr.le, Real.sqrt_nonneg r]
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / r by positivity)
    have h4 : K / Real.sqrt r ≤ (|K| + 1) / r := by
      calc K / Real.sqrt r ≤ |K| / Real.sqrt r :=
            div_le_div_of_nonneg_right (le_abs_self K) (Real.sqrt_nonneg _)
        _ ≤ |K| / r := div_le_div_of_nonneg_left (abs_nonneg K) hr hsr
        _ ≤ (|K| + 1) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    have h5 : (|K| + 1) / r ≤ (c / r) ^ 2 / 2 := by
      rw [div_pow, div_div, div_le_div_iff₀ hr (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hr3
      nlinarith [mul_le_mul_of_nonneg_right hr3 hr.le]
    nlinarith [sq_nonneg (c / r), div_pos hc0 hr]
  have hGle : ‖G r‖ ≤ 2 * Real.exp (c / r) := by
    have := norm_le_norm_add_norm_sub' (G r) (F r)
    linarith [norm_sub_rev (G r) (F r)]
  rcases eq_or_lt_of_le (norm_nonneg (G r)) with h | h
  · rw [← h, Real.log_zero]; rw [mul_zero]; exact hη.le
  · have hlog : Real.log ‖G r‖ ≤ Real.log 2 + c / r := by
      have := Real.log_le_log h hGle
      rwa [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at this
    have : 2 * π * r * Real.log ‖G r‖ ≤ 2 * π * r * (Real.log 2 + c / r) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have e : 2 * π * r * (Real.log 2 + c / r) = 2 * π * r * Real.log 2 + η / 2 := by
      rw [hc]; field_simp; ring
    have h6 : 2 * π * r * Real.log 2 ≤ η / 2 := by
      rw [le_div_iff₀ (by positivity)] at hr2
      nlinarith
    linarith

/-- Absorbing a small error into `T(1 + η)`. -/
theorem n77_u2_absorb {T B E η : ℂ} {p g C K r : ℝ} (hp : 0 < p) (hg : 0 < g) (hr : 0 < r)
    (hT : p / Real.sqrt r * Real.exp (g / (2 * π * r)) ≤ ‖T‖) (hB : B = T * (1 + η) + E)
    (hη : ‖η‖ ≤ C * r) (hE : ‖E‖ ≤ K / Real.sqrt r) :
    ∃ η' : ℂ, B = T * (1 + η') ∧ ‖η'‖ ≤ (C + K / p * (2 * π / g)) * r := by
  have hpi := Real.pi_pos
  have hs := Real.sqrt_pos.2 hr
  have hT0 : 0 < ‖T‖ := lt_of_lt_of_le (by positivity) hT
  have hTne : T ≠ 0 := norm_pos_iff.1 hT0
  have hK : 0 ≤ K := by
    by_contra h
    push Not at h
    have : K / Real.sqrt r < 0 := div_neg_of_neg_of_pos h hs
    linarith [norm_nonneg E]
  refine ⟨η + E / T, by rw [hB]; field_simp; ring, ?_⟩
  have hy : g / (2 * π * r) ≤ Real.exp (g / (2 * π * r)) := by
    linarith [Real.add_one_le_exp (g / (2 * π * r))]
  have hET : ‖E / T‖ ≤ K / p * (2 * π / g) * r := by
    rw [norm_div, div_le_iff₀ hT0]
    calc ‖E‖ ≤ K / Real.sqrt r := hE
      _ = K / p * (2 * π / g) * r * (p / Real.sqrt r * (g / (2 * π * r))) := by
        field_simp
      _ ≤ K / p * (2 * π / g) * r * (p / Real.sqrt r * Real.exp (g / (2 * π * r))) := by
        gcongr
      _ ≤ K / p * (2 * π / g) * r * ‖T‖ := by gcongr
  calc ‖η + E / T‖ ≤ ‖η‖ + ‖E / T‖ := norm_add_le _ _
    _ ≤ C * r + K / p * (2 * π / g) * r := add_le_add hη hET
    _ = (C + K / p * (2 * π / g)) * r := by ring

end MockTheta.N77
