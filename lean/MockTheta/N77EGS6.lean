module

public import MockTheta.N77EGData
public import MockTheta.N71E2S6
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 6

`n77_e_S6_of`: the proof of `N71E2S6` (v218) for a Morse coordinate with values in `G″`
(`ρ > 0.3975`), `0.35 ≤ σ ≤ 20` and `γ` of v225. The pairs `(û, s)` of the part `|ξ| + |s| ≤ γ`
lie in `Ω` because `|s| ≤ γ − |f(u)| < π|û|` (Lemma P281 (c) of v222, `n77_e_Gpp_props`).
-/

@[expose] public section

open Complex Set Filter MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71 MockTheta.N76
open V211 (A1)

/-- **Step 6 of the proof of Lemma P286** (v225), given the line condition on the lifts. -/
theorem n77_e_S6_of {ρ : ℝ} (hρ : 0.3975 < ρ) (M : n77_e_MorseInv ρ) (hG : n77_e_GeomLift M) :
    n77_e_S6 M := by
  obtain ⟨ℓ, hℓ, hline⟩ := hG
  obtain ⟨hc0, hP268⟩ := N48.n48_fP268_c hℓ
  set c := N48.n48_fcl ℓ
  set r₀ := √(2 * 0.3975)
  have hr₀ : r₀ < √(2 * ρ) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  obtain ⟨Ma', hMa'⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn
    ((n77_e_gcontinuousOn_Af M).mono (closedBall_subset_ball hr₀))
  set Ma := max Ma' 0
  refine ⟨1 / 50, by norm_num, r₀ * (2 * Ma * (c * Real.exp c) * Real.exp 0.3975),
    fun t σ ht ht0 hσ0 hσ1 ↦ ?_⟩
  set φ := Real.arctan σ with hφ
  set ε : ℂ := cexp (((φ / 2 : ℝ) : ℂ) * I) with hεdef
  set ω : ℂ := cexp ((φ : ℂ) * I) with hωdef
  set τ := n71_tau t σ with hτdef
  set T := ‖τ‖ with hTdef
  set γ := n76_ss_gam σ with hγdef
  set r := √(2 * γ) with hrdef
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) (n77_e_gam_ge σ)
  have hγ1 : γ ≤ 0.3975 := (n76_ss_gam_lt hσ0 hσ1).le
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrr₀ : r ≤ r₀ := Real.sqrt_le_sqrt (by linarith)
  have hrρ : r < √(2 * ρ) := hrr₀.trans_lt hr₀
  have hr2 : r ^ 2 / 2 = γ := by rw [hrdef, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨hTt, hT9⟩ := n77_e_norm_tau_bounds ht (by linarith) hσ1
  have hT : 0 < T := lt_of_lt_of_le ht hTt
  have hT1 : T ≤ 1 / 2 := by linarith
  have hωτ : τ / (T : ℂ) = ω := n71_e2_omega_eq ht σ
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  have hτ : τ = (T : ℂ) * ω := by rw [← hωτ]; field_simp
  have hε1 : ‖ε‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hω1 : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hε0 : ε ≠ 0 := Complex.exp_ne_zero _
  have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hτ0 : τ ≠ 0 := by rw [hτ]; exact mul_ne_zero hT0 hω0
  have hεω : ε ^ 2 = ω := n71_e2_eps_sq φ
  have hωε : ω ^ (1 / 2 : ℂ) = ε := n71_e2_cpow_half
    (by linarith [Real.neg_pi_div_two_lt_arctan σ, Real.pi_pos])
    (by linarith [Real.arctan_lt_pi_div_two σ, Real.pi_pos])
  set a := n77_e_ga M ε r with hadef
  set P := n77_e_gP M ε r with hPdef
  -- the hypotheses of the generic step
  have hGg : n77_e_gG a P ω r := by
    refine ⟨hr, n77_e_gcontinuous_a hε1 hr.le hrρ, n77_e_gcontinuous_P hε1 hr.le hrρ, ?_⟩
    intro y hy s hs0 hs1
    have hb := n77_e_gmem_ball hε1 hr.le hrρ y
    have hP := (n77_e_Gpp_props (M.mapsTo hb)).1
    have hf : ‖n71_fi (M.u ((n77_e_gcl r y : ℂ) * ε))‖ = y ^ 2 / 2 := by
      rw [M.eq _ hb, n77_e_gcl_eq hy, norm_div, norm_pow, norm_mul, hε1, Complex.norm_real,
        Real.norm_eq_abs, mul_one, sq_abs]
      norm_num
    change ‖(s : ℂ) * ω‖ < π * infDist (P y) V210.S2pi
    rw [norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0]
    simp only [hPdef, n77_e_gP]
    linarith
  have hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma := by
    intro y _
    simp only [hadef, n77_e_ga]
    rw [norm_mul, hε1, mul_one]
    refine (hMa' _ ?_).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_mul, hε1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (n77_e_gcl_abs hr.le y).trans hrr₀
  have hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖V210.Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)) := by
    intro y hy x hx
    have hl := hline σ hσ0 hσ1 y (abs_le.2 hy)
    have h := (hP268 φ _ hl).2.1 x
    rw [abs_of_nonneg hx] at h
    rw [hPdef, n77_e_gP_eq ε hy]
    exact h
  have hgen := n77_e_ggeneric hGg hω1 hc0 hMa hE hT hT1
  rw [hr2] at hgen
  -- the integral over the lifts
  have hlift : n77_e_liftI M t σ = cexp (-(π / 4 : ℂ) * I) * cexp (A1 / τ) *
      ∫ y in (-r)..r, n77_e_gK a P ω T y := by
    rw [n77_e_liftI, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    have hs : (y : ℂ) * ε ∈ ball (0 : ℂ) (√(2 * ρ)) := by
      have := n77_e_gmem_ball hε1 hr.le hrρ y
      rwa [n77_e_gcl_eq hy] at this
    have hPhi : cexp (V211.PhiW (M.u ((y : ℂ) * ε) + π / 2) / τ) =
        cexp (A1 / τ) * cexp (-(y : ℂ) ^ 2 / (2 * (T : ℂ))) := by
      have h := M.eq _ hs
      rw [n71_fi] at h
      have e : V211.PhiW (M.u ((y : ℂ) * ε) + π / 2) = A1 - ((y : ℂ) * ε) ^ 2 / 2 := by
        rw [V211.PhiW, add_sub_cancel_right]; linear_combination -h
      rw [e, ← Complex.exp_add]
      congr 1
      rw [mul_pow, hεω, hτ]
      field_simp
      ring
    have hB : N48.n48_fB τ φ (M.u ((y : ℂ) * ε) + π / 2) = 1 + ω * n77_e_gLap P ω T y := by
      rw [N48.n48_fB, n77_e_gLap, hPdef, n77_e_gP_eq ε hy, mul_comm ω, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [show -((x : ℂ) * ω) / τ = -(x : ℂ) / (T : ℂ) by rw [hτ]; field_simp]
    have ha : a y = V210.Aamp (M.u ((y : ℂ) * ε) + π / 2) * deriv M.u ((y : ℂ) * ε) * ε := by
      rw [hadef, n77_e_ga, n77_e_gcl_eq hy, n77_e_gAf]
    rw [n71_e_model, hPhi, hB, n77_e_gK, ha]
    ring
  -- the ray integral
  have hlap : n71_e_lap (n77_e_bM M) γ τ = cexp (-(π / 4 : ℂ) * I) *
      ∫ x in (0 : ℝ)..γ, cexp (-(x : ℂ) / (T : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
        n77_e_gBg a P ω (√(2 * x)) := by
    rw [n71_e_lap, hωτ, hωε, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hγ0.le] at hx
    have hW : √(2 * x) ∈ Icc 0 r := ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by linarith [hx.2])⟩
    have hBw := n77_e_gBw_eq (M := M) hεω hW
    rw [n77_e_bM, V210.bB, n71_e2_cpow_two_mul hω0 hωε hx.1, ← hadef, ← hPdef] at *
    rw [← hBw, show -((x : ℂ) * ω) / τ = -(x : ℂ) / (T : ℂ) by rw [hτ]; field_simp]
    ring
  rw [hlift, hlap]
  have e1 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set I1 := ∫ y in (-r)..r, n77_e_gK a P ω T y
  set I2 := ∫ x in (0 : ℝ)..γ, cexp (-(x : ℂ) / (T : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
    n77_e_gBg a P ω (√(2 * x))
  have hMa0 : 0 ≤ Ma := le_max_right _ _
  calc ‖cexp (-(π / 4 : ℂ) * I) * cexp (A1 / τ) * I1 -
        cexp (A1 / τ) * (cexp (-(π / 4 : ℂ) * I) * I2)‖
      = ‖cexp (A1 / τ)‖ * ‖I1 - I2‖ := by
        rw [show cexp (-(π / 4 : ℂ) * I) * cexp (A1 / τ) * I1 -
            cexp (A1 / τ) * (cexp (-(π / 4 : ℂ) * I) * I2) =
            cexp (-(π / 4 : ℂ) * I) * (cexp (A1 / τ) * (I1 - I2)) by ring,
          norm_mul, e1, one_mul, norm_mul]
    _ ≤ ‖cexp (A1 / τ)‖ * (r * (2 * Ma * (c * Real.exp c) * Real.exp γ) *
          Real.exp (-(γ / T))) := by gcongr
    _ ≤ ‖cexp (A1 / τ)‖ * (r₀ * (2 * Ma * (c * Real.exp c) * Real.exp 0.3975) *
          Real.exp (-(γ / T))) := by gcongr
    _ = r₀ * (2 * Ma * (c * Real.exp c) * Real.exp 0.3975) * ‖cexp (A1 / τ)‖ *
          Real.exp (-(γ / T)) := by ring

end MockTheta.N77
