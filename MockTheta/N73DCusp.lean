module

public import MockTheta.N65ATheorem55D
public import QSeries.Analytic.PolyGrowth
import Mathlib.Tactic

/-!
# Entire functions of `Z` bounded at the cusp `1`

Two consequences of the covering of a neighbourhood of `Z = ∞` by the points `1 − 1/w`,
`|Re w| ≤ ½`, `Im w` large (`MockTheta.N65.n65a_cover`), used for v72 Theorem 63 (c) and v84
Theorem 85 (c): if `E` is entire and `E(Z(1 − 1/w))` is bounded for large `Im w`, `E` is
constant (`n73d_E_const_of_bound`); if it decays like `e^{−a·Im w}`, `a > 0`, then `E = 0`
(`n73d_E_zero_of_decay`).
-/

@[expose] public section

open Complex Set Metric Filter Topology QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N65

/-- An entire `E` with `E(Z(1 − 1/w))` bounded for `Im w ≥ Y₁`, `|Re w| ≤ ½` is constant. -/
lemma n73d_E_const_of_bound {E : ℂ → ℂ} (hE : Differentiable ℂ E) {Y₁ K : ℝ}
    (hb : ∀ w : ℂ, Y₁ ≤ w.im → |w.re| ≤ 1 / 2 → ‖E (weberZ (1 - 1 / w))‖ ≤ K) :
    ∀ z, E z = E 0 := by
  obtain ⟨M, -, hcov⟩ := n65a_cover Y₁
  have hg : ∀ c : ℂ, M ≤ ‖c‖ → ‖E c‖ ≤ K * ‖c‖ ^ (0 : ℝ) := by
    intro c hc
    obtain ⟨w, hw0, -, hre, rfl⟩ := hcov c hc
    rw [Real.rpow_zero, mul_one]
    exact hb w hw0 hre
  obtain ⟨p, hp, hEp⟩ := QSeries.Analytic.exists_polynomial_of_growth hE hg
  have hpC : p = Polynomial.C (p.coeff 0) := by
    ext n
    rcases n with _ | n
    · simp
    · rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
      exact hp _ (by positivity)
  intro z
  rw [hEp, hEp, hpC, Polynomial.eval_C, Polynomial.eval_C]

/-- An entire `E` with `|E(Z(1 − 1/w))| ≤ K·e^{−a·Im w}`, `a > 0`, for `Im w ≥ Y₁`,
`|Re w| ≤ ½` vanishes. -/
lemma n73d_E_zero_of_decay {E : ℂ → ℂ} (hE : Differentiable ℂ E) {Y₁ K a : ℝ} (ha : 0 < a)
    (hb : ∀ w : ℂ, Y₁ ≤ w.im → |w.re| ≤ 1 / 2 →
      ‖E (weberZ (1 - 1 / w))‖ ≤ K * Real.exp (-(a * w.im))) : E = 0 := by
  have hb' : ∀ w : ℂ, max Y₁ 0 ≤ w.im → |w.re| ≤ 1 / 2 →
      ‖E (weberZ (1 - 1 / w))‖ ≤ max K 0 := by
    intro w hw hre
    have h0 : 0 ≤ w.im := le_trans (le_max_right _ _) hw
    have h1 := hb w (le_trans (le_max_left _ _) hw) hre
    have h2 : Real.exp (-(a * w.im)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 := Real.exp_pos (-(a * w.im))
    have h4 : K * Real.exp (-(a * w.im)) ≤ max K 0 := by
      rcases le_total K 0 with hK | hK
      · nlinarith [le_max_right K 0]
      · nlinarith [le_max_left K 0]
    linarith
  have hc := n73d_E_const_of_bound hE hb'
  have hle : ∀ Y : ℝ, max Y₁ 0 ≤ Y → ‖E 0‖ ≤ K * Real.exp (-(a * Y)) := by
    intro Y hY
    have hw : (I * Y : ℂ).im = Y := by simp
    have hwr : (I * Y : ℂ).re = 0 := by simp
    have h := hb (I * Y) (by rw [hw]; exact le_trans (le_max_left _ _) hY)
      (by rw [hwr]; norm_num)
    rw [hc, hw] at h
    exact h
  have ht : Tendsto (fun Y : ℝ ↦ K * Real.exp (-(a * Y))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℝ ↦ -(a * Y)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
  have h0 : ‖E 0‖ ≤ 0 := ge_of_tendsto ht (eventually_atTop.2 ⟨max Y₁ 0, hle⟩)
  funext z
  rw [hc, norm_le_zero_iff.1 h0]
  rfl

end MockTheta.N73
