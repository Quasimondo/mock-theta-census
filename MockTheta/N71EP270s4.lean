module

public import MockTheta.N71EP270
public import MockTheta.N52P268b
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 4: the integrand of Lemma P184 against the model `𝔐`

For `τ = ρe^{iφ}` (`ρ > 0`, `0 < φ < π/2`) and `u` with `Im u > 0`, `û = u + π/2 ∈ D_φ`:

* `n71_e_FI_mul_dual`: `𝔦(u)·Π_{k≤0}(1 − z̃_k) = 𝔐(u)`, where `𝔦 = V211.FI τ` is the integrand of
  Lemma P184 of v189 at `c = i`, `Π_{k≤0}(1 − z̃_k) = (z̃₀; p)_∞`, `p = e^{−2π²/τ}`, and
  `𝔐 = n71_e_model τ φ` (Lemma P268 (b) of v218, `N52.n52_rot_P268_b`);
* `n71_e_FI_sub_model`: `|𝔦(u) − 𝔐(u)| ≤ 2e²·|𝔦(u)|·|z̃₀|` when `|z̃₀| ≤ 1` and `|p| ≤ ½`
  (the estimate `|𝔦 − 𝔐| = |𝔦|·|1 − Π(1 − z̃_k)| ≤ C|𝔦||z̃₀|` of step 4);
* `n71_e_norm_zt0`: `|z̃₀| = exp(−π·Re(ûe^{−iφ})/ρ)`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric

noncomputable section

namespace MockTheta.N71

open V211 (A1)

/-- `𝔦(u)·Π_{k≤0}(1 − z̃_k) = 𝔐(u)` on `D_φ ∩ {Im u > 0}` (Lemma P268 (b) of v218). -/
theorem n71_e_FI_mul_dual {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : 0 < u.im) (hD : u + π / 2 ∈ N52.n52_rot_Dphi φ) :
    V211.FI (ρ * cexp (φ * I)) u *
        qPochhammerInf (N52.n52_rot_zt (ρ * cexp (φ * I)) (u + π / 2) 0)
          (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
      n71_e_model (ρ * cexp (φ * I)) φ u := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  have hτre : 0 < ((ρ : ℂ) * cexp (φ * I)).re := N52.n52_rot_tau_re hρ hc
  have hτ0 : (ρ : ℂ) * cexp (φ * I) ≠ 0 := fun h ↦ by
    rw [h, zero_re] at hτre; exact lt_irrefl _ hτre
  obtain ⟨-, h268⟩ := N52.n52_rot_P268_b hρ hφ0 hφ1
  obtain ⟨-, heq, -⟩ := h268 _ hD
  have hwim : 0 < (u + π / 2 : ℂ).im := by simpa using hu
  have hz : I * cexp (I * u) = cexp (I * (u + π / 2)) := V211.I_mul_cexp u
  have hzn : ‖cexp (I * (u + π / 2))‖ < 1 := V210.norm_exp_Iu_lt hwim
  have hQ : ‖cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))‖ < 1 := by
    rw [Complex.norm_exp]
    refine (Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul]
    linarith
  have hprod : (∏' k : ℕ, (1 - I * cexp (I * u) * cexp (-2 * ((ρ : ℂ) * cexp (φ * I))) ^ k)) =
      qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))) := by
    rw [hz, QSeries.Analytic.qPochhammerInf_eq_tprod _ hQ]
  have hne : qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))) ≠
      0 := by
    refine QSeries.Analytic.qPochhammerInf_ne_zero _ hQ fun i h ↦ ?_
    have h1 : ‖cexp (I * (u + π / 2)) * cexp (-2 * ((ρ : ℂ) * cexp (φ * I))) ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      calc ‖cexp (I * (u + π / 2))‖ * ‖cexp (-2 * ((ρ : ℂ) * cexp (φ * I)))‖ ^ i
          ≤ ‖cexp (I * (u + π / 2))‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hQ.le) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hzn
    rw [h, norm_one] at h1; exact lt_irrefl _ h1
  have hPP := inv_mul_cancel₀ hne
  rw [heq, V211.FI, hprod, n71_e_model, V210.Aamp, V211.PhiW, add_sub_cancel_right,
    V189.PhiIc, hz]
  have e1 : cexp (-(π / 4 : ℂ) * I) * cexp (I * (u + π / 2) / 2) = cexp (I * u / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-u ^ 2 / (2 * ((ρ : ℂ) * cexp (φ * I)))) *
      cexp (V189.Li2c (cexp (I * (u + π / 2))) / (2 * ((ρ : ℂ) * cexp (φ * I)))) =
      cexp ((-u ^ 2 / 2 + V189.Li2c (cexp (I * (u + π / 2))) / 2) /
        ((ρ : ℂ) * cexp (φ * I))) := by
    rw [← Complex.exp_add]; congr 1; field_simp
  rw [← e1, ← e2]
  linear_combination (cexp (-(π / 4 : ℂ) * I) * cexp (I * (u + π / 2) / 2) *
    cexp (-u ^ 2 / (2 * ((ρ : ℂ) * cexp (φ * I)))) *
    (1 - cexp (I * (u + π / 2))) ^ (-1 / 2 : ℂ) *
    cexp (V189.Li2c (cexp (I * (u + π / 2))) / (2 * ((ρ : ℂ) * cexp (φ * I)))) *
    N48.n48_fB ((ρ : ℂ) * cexp (φ * I)) φ (u + π / 2)) * hPP

/-- `|z̃₀| = exp(−π·Re(ûe^{−iφ})/ρ)` for `τ = ρe^{iφ}`. -/
lemma n71_e_norm_zt0 (ρ φ : ℝ) (w : ℂ) :
    ‖N52.n52_rot_zt (ρ * cexp (φ * I)) w 0‖ =
      Real.exp (-(π * (w * cexp (-(φ * I))).re / ρ)) := by
  rw [N52.n52_rot_zt, Complex.norm_exp]
  congr 1
  have hne : cexp (φ * I) ≠ 0 := Complex.exp_ne_zero _
  have e : -(↑π * (w - 2 * ↑π * ((0 : ℤ) : ℂ))) / (↑ρ * cexp (↑φ * I)) =
      ((-(π / ρ) : ℝ) : ℂ) * (w * cexp (-(φ * I))) := by
    rw [Complex.exp_neg]; push_cast; field_simp; simp
  rw [e, re_ofReal_mul]; ring

/-- Step 4 of the proof of Lemma P270: `|𝔦(u) − 𝔐(u)| ≤ 2e²·|𝔦(u)|·|z̃₀|` on
`D_φ ∩ {Im u > 0}`, when `|z̃₀| ≤ 1` and `|p| ≤ ½`. -/
theorem n71_e_FI_sub_model {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) {u : ℂ}
    (hu : 0 < u.im) (hD : u + π / 2 ∈ N52.n52_rot_Dphi φ)
    (hz1 : ‖N52.n52_rot_zt (ρ * cexp (φ * I)) (u + π / 2) 0‖ ≤ 1)
    (hp : ‖cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))‖ ≤ 1 / 2) :
    ‖V211.FI (ρ * cexp (φ * I)) u - n71_e_model (ρ * cexp (φ * I)) φ u‖ ≤
      2 * Real.exp 2 * ‖V211.FI (ρ * cexp (φ * I)) u‖ *
        ‖N52.n52_rot_zt (ρ * cexp (φ * I)) (u + π / 2) 0‖ := by
  rw [← n71_e_FI_mul_dual hρ hφ0 hφ1 hu hD]
  set a := N52.n52_rot_zt (ρ * cexp (φ * I)) (u + π / 2) 0
  set F := V211.FI (ρ * cexp (φ * I)) u
  have h := QSeries.Analytic.norm_qPochhammerInf_sub_one_le_mul hz1 hp
  have e : F - F * qPochhammerInf a (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
      -(F * (qPochhammerInf a (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) - 1)) := by ring
  rw [e, norm_neg, norm_mul]
  calc ‖F‖ * ‖qPochhammerInf a (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) - 1‖
      ≤ ‖F‖ * (2 * Real.exp 2 * ‖a‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

end MockTheta.N71
