module

public import MockTheta.N77P9C3
import Mathlib.Tactic

/-!
# Corollary 147 (3), the real-analysis part: the growth rate of a dominated sum

`n77_p9_lim_main`: if `f = A(1 + η) + E + c₀ + R` along `r → 0⁺` with `η, R → 0`, `c₀ ≠ 0`,
`|A| = p_A r^{−1/2} e^{g_A/(2πr)}`, `|B| = u·p_B r^{−1/2} e^{g_B/(2πr)}` (`u → 1`),
`|E| ≤ 2|B|`, `E = B(1 + o(1))` when `g_B ≥ 0`, and not both `g_A, g_B ≥ 0`, then
`2πr·log|f| → max(g_A, g_B, 0)`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

lemma n77_p9_tendsto_id0 : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma n77_p9_tendsto_sqrt0 : Tendsto (fun r : ℝ ↦ Real.sqrt r) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

lemma n77_p9_tendsto_mul_log0 : Tendsto (fun r : ℝ ↦ r * Real.log r) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- `e^{g/(2πr)} ≤ r/c` with `c = −g/(2π)` for `g < 0`. -/
lemma n77_p9_exp_neg_le {g r : ℝ} (hg : g < 0) (hr : 0 < r) :
    Real.exp (g / (2 * π * r)) ≤ r / (-g / (2 * π)) := by
  have hpi := Real.pi_pos
  have h := n77_p9_exp_le (c := -g / (2 * π)) (by have : 0 < -g := by linarith
                                                  positivity) hr
  have e : g / (2 * π * r) = -(-g / (2 * π) / r) := by field_simp
  rw [e]; exact h

/-- If `|D| = u·p·r^{−1/2}·e^{g/(2πr)}` with `p > 0`, `u → 1`, then `2πr·log|D| → g`. -/
lemma n77_p9_log_form {D : ℝ → ℂ} {u : ℝ → ℝ} {p g : ℝ} (hp : 0 < p)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 1))
    (hD : ∀ᶠ r in 𝓝[>] 0, ‖D r‖ = u r * p / Real.sqrt r * Real.exp (g / (2 * π * r))) :
    Tendsto (fun r ↦ 2 * π * r * Real.log ‖D r‖) (𝓝[>] 0) (𝓝 g) ∧ ∀ᶠ r in 𝓝[>] 0, D r ≠ 0 := by
  have hpi := Real.pi_pos
  have hu0 : ∀ᶠ r in 𝓝[>] 0, 0 < u r := hu.eventually (lt_mem_nhds one_pos)
  have hpos : ∀ᶠ r in 𝓝[>] 0, (0 : ℝ) < r := self_mem_nhdsWithin
  have hlogu : Tendsto (fun r ↦ Real.log (u r)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hu
    rw [Real.log_one] at this; exact this
  have hlim : Tendsto (fun r ↦ 2 * π * (r * Real.log (u r)) + 2 * π * Real.log p * r -
      π * (r * Real.log r) + g) (𝓝[>] 0) (𝓝 (2 * π * (0 * 0) + 2 * π * Real.log p * 0 -
      π * 0 + g)) :=
    ((((n77_p9_tendsto_id0.mul hlogu).const_mul _).add
      (n77_p9_tendsto_id0.const_mul _)).sub (n77_p9_tendsto_mul_log0.const_mul _)).add_const _
  simp only [mul_zero, sub_zero, zero_add] at hlim
  refine ⟨hlim.congr' ?_, ?_⟩
  · filter_upwards [hD, hu0, hpos] with r h1 h2 h3
    rw [h1, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_div (by positivity) (Real.sqrt_pos.2 h3).ne', Real.log_mul h2.ne' hp.ne',
      Real.log_sqrt h3.le]
    field_simp
  · filter_upwards [hD, hu0, hpos] with r h1 h2 h3
    intro h0
    rw [h0, norm_zero] at h1
    have : 0 < u r * p / Real.sqrt r * Real.exp (g / (2 * π * r)) := by
      have := Real.sqrt_pos.2 h3
      positivity
    linarith

/-- Domination: if `(f − D)/D → 0` and `2πr·log|D| → g`, then `2πr·log|f| → g`. -/
lemma n77_p9_lim_dom {f D : ℝ → ℂ} {g : ℝ} (hD0 : ∀ᶠ r in 𝓝[>] 0, D r ≠ 0)
    (hDlim : Tendsto (fun r ↦ 2 * π * r * Real.log ‖D r‖) (𝓝[>] 0) (𝓝 g))
    (hratio : Tendsto (fun r ↦ (f r - D r) / D r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ 2 * π * r * Real.log ‖f r‖) (𝓝[>] 0) (𝓝 g) := by
  have h1 : Tendsto (fun r ↦ ‖1 + (f r - D r) / D r‖) (𝓝[>] 0) (𝓝 1) := by
    have := (continuous_norm.tendsto _).comp (hratio.const_add 1)
    rw [add_zero, norm_one] at this; exact this
  have hl : Tendsto (fun r ↦ Real.log ‖1 + (f r - D r) / D r‖) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at this; exact this
  have hpos : ∀ᶠ r in 𝓝[>] 0, 0 < ‖1 + (f r - D r) / D r‖ := h1.eventually (lt_mem_nhds one_pos)
  have hlim := hDlim.add ((n77_p9_tendsto_id0.const_mul (2 * π)).mul hl)
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hD0, hpos] with r h0 hp
  have e : ‖f r‖ = ‖D r‖ * ‖1 + (f r - D r) / D r‖ := by
    rw [← norm_mul]; congr 1; field_simp; ring
  rw [e, Real.log_mul (norm_ne_zero_iff.2 h0) hp.ne']
  ring

/-- **The growth rate of a dominated sum.** -/
theorem n77_p9_lim_main {f A B E η R : ℝ → ℂ} {c0 : ℂ} {pA pB gA gB : ℝ} {uB : ℝ → ℝ}
    (hc0 : c0 ≠ 0) (hpA : 0 < pA) (hpB : 0 < pB) (hdisj : ¬ (0 ≤ gA ∧ 0 ≤ gB))
    (hrep : ∀ᶠ r in 𝓝[>] 0, f r = A r * (1 + η r) + E r + c0 + R r)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) (hR : Tendsto R (𝓝[>] 0) (𝓝 0))
    (hA : ∀ᶠ r in 𝓝[>] 0, ‖A r‖ = pA / Real.sqrt r * Real.exp (gA / (2 * π * r)))
    (hB : ∀ᶠ r in 𝓝[>] 0, ‖B r‖ = uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r)))
    (huB : Tendsto uB (𝓝[>] 0) (𝓝 1)) (hE : ∀ᶠ r in 𝓝[>] 0, ‖E r‖ ≤ 2 * ‖B r‖)
    (hEB : 0 ≤ gB → Tendsto (fun r ↦ (E r - B r) / B r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ 2 * π * r * Real.log ‖f r‖) (𝓝[>] 0) (𝓝 (max (max gA gB) 0)) := by
  have hpi := Real.pi_pos
  have hpos : ∀ᶠ r in 𝓝[>] 0, (0 : ℝ) < r := self_mem_nhdsWithin
  have hA' : ∀ᶠ r in 𝓝[>] 0, ‖A r‖ = 1 * pA / Real.sqrt r * Real.exp (gA / (2 * π * r)) := by
    filter_upwards [hA] with r h; rw [h, one_mul]
  obtain ⟨hAlim, hA0⟩ := n77_p9_log_form hpA tendsto_const_nhds hA'
  obtain ⟨hBlim, hB0⟩ := n77_p9_log_form hpB huB hB
  have hu0 : ∀ᶠ r in 𝓝[>] 0, 1 / 2 < uB r := huB.eventually (lt_mem_nhds (by norm_num))
  have hu2 : ∀ᶠ r in 𝓝[>] 0, uB r < 2 := huB.eventually (gt_mem_nhds (by norm_num))
  have hsq := n77_p9_tendsto_sqrt0
  have hR1 : Tendsto (fun r ↦ ‖R r‖) (𝓝[>] 0) (𝓝 0) := by simpa using hR.norm
  have hη1 : Tendsto (fun r ↦ ‖η r‖) (𝓝[>] 0) (𝓝 0) := by simpa using hη.norm
  rcases le_or_gt 0 gA with hgA | hgA
  · -- `A` dominates
    have hgB : gB < 0 := by by_contra h; push Not at h; exact hdisj ⟨hgA, h⟩
    rw [show max (max gA gB) 0 = gA by
      rw [max_eq_left (by linarith : gB ≤ gA), max_eq_left hgA]]
    refine n77_p9_lim_dom hA0 hAlim ?_
    set c := (gA - gB) / (2 * π) with hc
    have hc0 : 0 < c := by
      have : 0 < gA - gB := by linarith
      positivity
    have hb : Tendsto (fun r ↦ ‖η r‖ + 2 * (2 * pB / pA) * (r / c) +
        (‖c0‖ + ‖R r‖) * Real.sqrt r / pA) (𝓝[>] 0)
        (𝓝 (0 + 2 * (2 * pB / pA) * (0 / c) + (‖c0‖ + 0) * 0 / pA)) :=
      (hη1.add ((n77_p9_tendsto_id0.div_const c).const_mul _)).add
        ((((tendsto_const_nhds.add hR1).mul hsq).div_const pA))
    simp only [zero_div, mul_zero, add_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hrep, hA, hB, hE, hpos, hu2, hA0] with r hf hA1 hB1 hE1 hr hu hAr
    have hsr := Real.sqrt_pos.2 hr
    have e : (f r - A r) / A r = η r + (E r + c0 + R r) / A r := by
      rw [hf]; field_simp; ring
    rw [e]
    have hAn : 0 < ‖A r‖ := norm_pos_iff.2 hAr
    have hexpA : 1 ≤ Real.exp (gA / (2 * π * r)) := Real.one_le_exp (by positivity)
    have h1 : ‖E r‖ / ‖A r‖ ≤ 2 * (2 * pB / pA) * (r / c) := by
      rw [div_le_iff₀ hAn]
      have hx : Real.exp (gB / (2 * π * r)) = Real.exp ((gB - gA) / (2 * π * r)) *
          Real.exp (gA / (2 * π * r)) := by rw [← Real.exp_add]; congr 1; field_simp; ring
      have hle := n77_p9_exp_neg_le (g := gB - gA) (by linarith) hr
      rw [show -(gB - gA) / (2 * π) = c by rw [hc]; ring] at hle
      have hub : uB r * pB ≤ 2 * pB := by nlinarith
      calc ‖E r‖ ≤ 2 * ‖B r‖ := hE1
        _ = 2 * (uB r * pB / Real.sqrt r * Real.exp ((gB - gA) / (2 * π * r)) *
            Real.exp (gA / (2 * π * r))) := by rw [hB1, hx]; ring
        _ ≤ 2 * (2 * pB / Real.sqrt r * (r / c) * Real.exp (gA / (2 * π * r))) := by
            gcongr
        _ = 2 * (2 * pB / pA) * (r / c) * (pA / Real.sqrt r * Real.exp (gA / (2 * π * r))) := by
            field_simp
        _ = _ := by rw [hA1]
    have h2 : (‖c0‖ + ‖R r‖) / ‖A r‖ ≤ (‖c0‖ + ‖R r‖) * Real.sqrt r / pA := by
      rw [hA1, div_le_div_iff₀ (by positivity) hpA]
      have : 0 ≤ ‖c0‖ + ‖R r‖ := by positivity
      have h3 : (‖c0‖ + ‖R r‖) * pA ≤ (‖c0‖ + ‖R r‖) * pA * Real.exp (gA / (2 * π * r)) :=
        le_mul_of_one_le_right (by positivity) hexpA
      calc (‖c0‖ + ‖R r‖) * pA ≤ (‖c0‖ + ‖R r‖) * pA * Real.exp (gA / (2 * π * r)) := h3
        _ = (‖c0‖ + ‖R r‖) * Real.sqrt r * (pA / Real.sqrt r * Real.exp (gA / (2 * π * r))) := by
            field_simp
    calc ‖η r + (E r + c0 + R r) / A r‖ ≤ ‖η r‖ + ‖E r + c0 + R r‖ / ‖A r‖ := by
          rw [← norm_div]; exact norm_add_le _ _
      _ ≤ ‖η r‖ + (‖E r‖ + ‖c0‖ + ‖R r‖) / ‖A r‖ := by gcongr; exact norm_add₃_le
      _ = ‖η r‖ + (‖E r‖ / ‖A r‖ + (‖c0‖ + ‖R r‖) / ‖A r‖) := by rw [add_assoc, add_div]
      _ ≤ _ := by linarith
  rcases le_or_gt 0 gB with hgB | hgB
  · -- `B` dominates
    rw [show max (max gA gB) 0 = gB by
      rw [max_eq_right (by linarith : gA ≤ gB), max_eq_left hgB]]
    refine n77_p9_lim_dom hB0 hBlim ?_
    set c := (gB - gA) / (2 * π) with hc
    have hc0 : 0 < c := by
      have : 0 < gB - gA := by linarith
      positivity
    have hEB' := hEB hgB
    have hb : Tendsto (fun r ↦ 2 * (2 * pA / pB) * (1 + ‖η r‖) * (r / c) +
        2 * (‖c0‖ + ‖R r‖) * Real.sqrt r / pB + ‖(E r - B r) / B r‖) (𝓝[>] 0)
        (𝓝 (2 * (2 * pA / pB) * (1 + 0) * (0 / c) + 2 * (‖c0‖ + 0) * 0 / pB + 0)) :=
      ((((hη1.const_add 1).const_mul _).mul (n77_p9_tendsto_id0.div_const c)).add
        ((((tendsto_const_nhds.add hR1).const_mul 2).mul hsq).div_const pB)).add
        (by simpa using hEB'.norm)
    simp only [zero_div, mul_zero, add_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hrep, hA, hB, hpos, hu0, hB0] with r hf hA1 hB1 hr hu hBr
    have hsr := Real.sqrt_pos.2 hr
    have e : (f r - B r) / B r = (A r * (1 + η r) + c0 + R r) / B r + (E r - B r) / B r := by
      rw [hf]; field_simp; ring
    rw [e]
    have hBn : 0 < ‖B r‖ := norm_pos_iff.2 hBr
    have hexpB : 1 ≤ Real.exp (gB / (2 * π * r)) := Real.one_le_exp (by positivity)
    have hn1 : ‖1 + η r‖ ≤ 1 + ‖η r‖ := (norm_add_le _ _).trans (by rw [norm_one])
    have h1 : ‖A r‖ * (1 + ‖η r‖) / ‖B r‖ ≤ 2 * (2 * pA / pB) * (1 + ‖η r‖) * (r / c) := by
      rw [div_le_iff₀ hBn]
      have hx : Real.exp (gA / (2 * π * r)) = Real.exp ((gA - gB) / (2 * π * r)) *
          Real.exp (gB / (2 * π * r)) := by rw [← Real.exp_add]; congr 1; field_simp; ring
      have hle := n77_p9_exp_neg_le (g := gA - gB) (by linarith) hr
      rw [show -(gA - gB) / (2 * π) = c by rw [hc]; ring] at hle
      have h1η : 0 ≤ 1 + ‖η r‖ := by positivity
      calc ‖A r‖ * (1 + ‖η r‖) = pA / Real.sqrt r * Real.exp ((gA - gB) / (2 * π * r)) *
            Real.exp (gB / (2 * π * r)) * (1 + ‖η r‖) := by rw [hA1, hx]; ring
        _ ≤ pA / Real.sqrt r * (r / c) * Real.exp (gB / (2 * π * r)) * (1 + ‖η r‖) := by
            gcongr
        _ ≤ 2 * (2 * pA / pB) * (1 + ‖η r‖) * (r / c) *
            (uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r))) := by
            have : pA ≤ 2 * pA * uB r := by nlinarith
            have e1 : 2 * (2 * pA / pB) * (1 + ‖η r‖) * (r / c) *
                (uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r))) =
                (2 * pA * uB r) / Real.sqrt r * (r / c) * Real.exp (gB / (2 * π * r)) *
                (1 + ‖η r‖) * 2 := by field_simp
            rw [e1]
            have : pA / Real.sqrt r * (r / c) * Real.exp (gB / (2 * π * r)) * (1 + ‖η r‖) ≤
                (2 * pA * uB r) / Real.sqrt r * (r / c) * Real.exp (gB / (2 * π * r)) *
                (1 + ‖η r‖) := by gcongr
            have : 0 ≤ pA / Real.sqrt r * (r / c) * Real.exp (gB / (2 * π * r)) *
                (1 + ‖η r‖) := by positivity
            linarith
        _ = _ := by rw [hB1]
    have h2 : (‖c0‖ + ‖R r‖) / ‖B r‖ ≤ 2 * (‖c0‖ + ‖R r‖) * Real.sqrt r / pB := by
      rw [hB1, div_le_div_iff₀ (by positivity) hpB]
      have : 0 ≤ ‖c0‖ + ‖R r‖ := by positivity
      have e1 : 2 * (‖c0‖ + ‖R r‖) * Real.sqrt r *
          (uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r))) =
          (‖c0‖ + ‖R r‖) * pB * (2 * uB r) * Real.exp (gB / (2 * π * r)) := by field_simp
      rw [e1]
      have h21 : 1 ≤ 2 * uB r * Real.exp (gB / (2 * π * r)) := by nlinarith
      have := mul_le_mul_of_nonneg_left h21 (show 0 ≤ (‖c0‖ + ‖R r‖) * pB by positivity)
      linarith
    calc ‖(A r * (1 + η r) + c0 + R r) / B r + (E r - B r) / B r‖
        ≤ (‖A r‖ * (1 + ‖η r‖) + (‖c0‖ + ‖R r‖)) / ‖B r‖ + ‖(E r - B r) / B r‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_div (A r * (1 + η r) + c0 + R r)]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [← add_assoc]
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ = ‖A r‖ * (1 + ‖η r‖) / ‖B r‖ + (‖c0‖ + ‖R r‖) / ‖B r‖ + ‖(E r - B r) / B r‖ := by
          rw [add_div]
      _ ≤ _ := by linarith
  · -- the constant dominates
    rw [show max (max gA gB) 0 = 0 by
      rw [max_eq_right (max_le hgA.le hgB.le)]]
    have hD0 : ∀ᶠ r in 𝓝[>] 0, (fun _ : ℝ ↦ c0) r ≠ 0 := Eventually.of_forall fun _ ↦ hc0
    have hDlim : Tendsto (fun r ↦ 2 * π * r * Real.log ‖(fun _ : ℝ ↦ c0) r‖) (𝓝[>] 0) (𝓝 0) := by
      have := (n77_p9_tendsto_id0.const_mul (2 * π)).mul_const (Real.log ‖c0‖)
      simpa using this
    refine n77_p9_lim_dom hD0 hDlim ?_
    set cA := -gA / (2 * π)
    set cB := -gB / (2 * π)
    have hcA : 0 < cA := by
      have : 0 < -gA := by linarith
      positivity
    have hcB : 0 < cB := by
      have : 0 < -gB := by linarith
      positivity
    have hb : Tendsto (fun r ↦ (pA * Real.sqrt r / cA * (1 + ‖η r‖) +
        2 * (2 * pB * Real.sqrt r / cB) + ‖R r‖) / ‖c0‖) (𝓝[>] 0)
        (𝓝 ((pA * 0 / cA * (1 + 0) + 2 * (2 * pB * 0 / cB) + 0) / ‖c0‖)) :=
      (((((hsq.const_mul pA).div_const cA).mul (hη1.const_add 1)).add
        ((((hsq.const_mul (2 * pB)).div_const cB)).const_mul 2)).add hR1).div_const _
    simp only [mul_zero, zero_div, zero_mul, add_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hrep, hA, hB, hE, hpos, hu2] with r hf hA1 hB1 hE1 hr hu
    have hsr := Real.sqrt_pos.2 hr
    have hc0n : 0 < ‖c0‖ := norm_pos_iff.2 hc0
    have e : (f r - c0) / c0 = (A r * (1 + η r) + E r + R r) / c0 := by
      rw [hf]; ring
    rw [e, norm_div]
    apply div_le_div_of_nonneg_right _ hc0n.le
    have hrs : r / Real.sqrt r = Real.sqrt r := Real.div_sqrt
    have hAb : ‖A r‖ ≤ pA * Real.sqrt r / cA := by
      rw [hA1]
      have := n77_p9_exp_neg_le hgA hr
      calc pA / Real.sqrt r * Real.exp (gA / (2 * π * r)) ≤ pA / Real.sqrt r * (r / cA) := by
            gcongr
        _ = pA * (r / Real.sqrt r) / cA := by ring
        _ = _ := by rw [hrs]
    have hBb : ‖B r‖ ≤ 2 * pB * Real.sqrt r / cB := by
      rw [hB1]
      have := n77_p9_exp_neg_le hgB hr
      have hu0' : 0 ≤ uB r := by
        by_contra h; push Not at h
        have := norm_nonneg (B r); rw [hB1] at this
        have : uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r)) < 0 := by
          apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
          exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hpB) hsr
        linarith
      calc uB r * pB / Real.sqrt r * Real.exp (gB / (2 * π * r)) ≤
            uB r * pB / Real.sqrt r * (r / cB) := by gcongr
        _ ≤ 2 * pB / Real.sqrt r * (r / cB) := by gcongr
        _ = 2 * pB * (r / Real.sqrt r) / cB := by ring
        _ = _ := by rw [hrs]
    have hn1 : ‖1 + η r‖ ≤ 1 + ‖η r‖ := (norm_add_le _ _).trans (by rw [norm_one])
    calc ‖A r * (1 + η r) + E r + R r‖ ≤ ‖A r‖ * ‖1 + η r‖ + ‖E r‖ + ‖R r‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ pA * Real.sqrt r / cA * (1 + ‖η r‖) + 2 * (2 * pB * Real.sqrt r / cB) + ‖R r‖ := by
          gcongr
          exact hE1.trans (by gcongr)

end MockTheta.N77
