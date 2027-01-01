module

public import MockTheta.N76OSetup
public import MockTheta.N71E2Geo
import Mathlib.Tactic

/-!
# v229 Lemma P297, steps 1 and 4: the integral over the two lifts of `[0, v₀]`

Setting: `τ = ρe^{iφ}`, `0 < ρ ≤ 1/2`, `ψ₀ ≤ φ < π/2`; `T = τ/ω = ρe^{i(φ−ψ₀)}`, so that
`e^{−xω/τ} = e^{−x/T}` and `Re(1/T) = 𝗄 = cos(φ − ψ₀)/ρ ≥ 1.857`.

On the lifts `u = u(yε)`, `|y| ≤ r₀` (in `G″`, so `0 < Re û < 2π` and all continuations are
principal), with the distances of Lemma P296 (a) (`n76_o_P296h`, first part) the point `û` lies
in `S^{ψ₀}`, so `𝔐 = n76_Mt τ` is the product of Lemma P292 (b) with `θ = ψ₀` (`n76_o_MG`):
`𝔐(u)u′ε = e^{−iπ/4}e^{iV/(2τ)}·e^{−y²/(2T)}a(y)(1 + ωL(y))` with `a(y) = A(û)u′(yε)ε`,
`f(u(yε)) = y²ω/2` and `𝔅_{ψ₀}(û) = 1 + ωL(y)`. The generic step `n76_o_generic`
(`MockTheta.N76ONear`) with the bound of Lemma P268 (c) on the lines `û + e^{iψ₀}ℝ` gives
(`n76_o_lift_main`):

`∫_{lifts} 𝔐 du = e^{iV/(2τ)}[∫₀^{v₀} e^{−ξ/τ}ξ^{−1/2}𝔟_i(ξ) dξ + O(|τ|e^{−γ₀𝗄})]`,

with `𝔟_i = n75_c2_b` (Lemma P282 of v222): the main term is `e^{−iπ/4}` times the Laplace
integral `n76_nl_lap`, since `ε·Bw(Wε) = 𝔟(W)` and `ω^{1/2} = ε`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189
  MockTheta.N71 MockTheta.N75

/-- The clamp of `y` to `[−r₀, r₀]`. -/
def n76_o_cl (y : ℝ) : ℝ := max (-n76_o_r0) (min n76_o_r0 y)

/-- `a(y) = A(û(yε))u′(yε)ε` (clamped). -/
def n76_o_a (y : ℝ) : ℂ := aS n75_c2_uh ((n76_o_cl y : ℂ) * n76_o_eps) * n76_o_eps

/-- `P(y) = û(yε)` (clamped). -/
def n76_o_P (y : ℝ) : ℂ := n75_c2_uh ((n76_o_cl y : ℂ) * n76_o_eps)

lemma n76_o_cl_abs (y : ℝ) : |n76_o_cl y| ≤ n76_o_r0 := by
  have := n76_o_r0_pos
  unfold n76_o_cl
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

lemma n76_o_cl_eq {y : ℝ} (hy : y ∈ Icc (-n76_o_r0) n76_o_r0) : n76_o_cl y = y := by
  unfold n76_o_cl; rw [min_eq_right hy.2, max_eq_right hy.1]

lemma n76_o_continuous_cl : Continuous n76_o_cl := by unfold n76_o_cl; fun_prop

lemma n76_o_ball_R {y : ℝ} (hy : |y| ≤ n76_o_r0) : (y : ℂ) * n76_o_eps ∈ ball (0 : ℂ) n75_c2_R :=
  n76_o_mem_ball hy

lemma n76_o_continuous_a : Continuous n76_o_a := by
  have hc : Continuous fun y : ℝ ↦ (n76_o_cl y : ℂ) * n76_o_eps :=
    (Complex.continuous_ofReal.comp n76_o_continuous_cl).mul continuous_const
  have hA : ContinuousOn (aS n75_c2_uh) (ball 0 n75_c2_R) := fun s hs ↦
    (n75_c2_dAS n75_c2_hypW hs).continuousAt.continuousWithinAt
  exact (hA.comp_continuous hc fun y ↦ n76_o_ball_R (n76_o_cl_abs y)).mul continuous_const

lemma n76_o_continuous_P : Continuous n76_o_P := by
  have hc : Continuous fun y : ℝ ↦ (n76_o_cl y : ℂ) * n76_o_eps :=
    (Complex.continuous_ofReal.comp n76_o_continuous_cl).mul continuous_const
  exact n75_c2_hypW.diff.continuousOn.comp_continuous hc fun y ↦ n76_o_ball_R (n76_o_cl_abs y)

lemma n76_o_P_eq {y : ℝ} (hy : y ∈ Icc (-n76_o_r0) n76_o_r0) :
    n76_o_P y = n76_o_lift y + π / 2 := by
  rw [n76_o_P, n76_o_cl_eq hy, n75_c2_uh, n76_o_lift]

lemma n76_o_aS_eq {v : ℝ} (hv : v ∈ Icc (-n76_o_r0) n76_o_r0) :
    n76_o_eps * aS n75_c2_uh ((v : ℂ) * n76_o_eps) = n76_o_a v := by
  rw [n76_o_a, n76_o_cl_eq hv]; ring

lemma n76_o_mS_eq {v : ℝ} (hv : v ∈ Icc (-n76_o_r0) n76_o_r0) (s : ℝ) :
    n76_o_eps * mS n75_c2_uh ((v : ℂ) * n76_o_eps) ((s : ℂ) * n76_nl_om) =
      n76_o_mS n76_o_a n76_o_P n76_nl_om v s := by
  have hv' : -v ∈ Icc (-n76_o_r0) n76_o_r0 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have e : -((v : ℂ) * n76_o_eps) = ((-v : ℝ) : ℂ) * n76_o_eps := by push_cast; ring
  have hP1 : n76_o_P v = n75_c2_uh ((v : ℂ) * n76_o_eps) := by rw [n76_o_P, n76_o_cl_eq hv]
  have hP2 : n76_o_P (-v) = n75_c2_uh (((-v : ℝ) : ℂ) * n76_o_eps) := by
    rw [n76_o_P, n76_o_cl_eq hv']
  rw [mS, e, n76_o_mS, ← n76_o_aS_eq hv, ← n76_o_aS_eq hv', hP1, hP2]
  ring

lemma n76_o_Bw_eq {W : ℝ} (hW : W ∈ Icc 0 n76_o_r0) :
    n76_o_eps * Bw n75_c2_uh ((W : ℂ) * n76_o_eps) = n76_o_Bg n76_o_a n76_o_P n76_nl_om W := by
  have hW1 : W ∈ Icc (-n76_o_r0) n76_o_r0 := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-n76_o_r0) n76_o_r0 := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have hI : n76_o_eps * ∫ y in (0 : ℝ)..1, mS n75_c2_uh ((y : ℂ) * ((W : ℂ) * n76_o_eps))
        ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * n76_o_eps) ^ 2 / 2) / (√2 : ℂ) =
      n76_o_Jf n76_o_a n76_o_P n76_nl_om W / (√2 : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, n76_o_Jf, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    have hyW : y * W ∈ Icc (-n76_o_r0) n76_o_r0 :=
      ⟨by nlinarith [hy.1, hy.2, hW.1, hW.2], by nlinarith [hy.1, hy.2, hW.1, hW.2]⟩
    have e1 : (y : ℂ) * ((W : ℂ) * n76_o_eps) = ((y * W : ℝ) : ℂ) * n76_o_eps := by
      push_cast; ring
    have e2 : (1 - (y : ℂ) ^ 2) * ((W : ℂ) * n76_o_eps) ^ 2 / 2 =
        (((1 - y ^ 2) * W ^ 2 / 2 : ℝ) : ℂ) * n76_nl_om := by
      rw [← n76_o_eps_sq]; push_cast; ring
    rw [e1, e2, ← n76_o_mS_eq hyW]
    ring
  have e3 : -((W : ℂ) * n76_o_eps) = ((-W : ℝ) : ℂ) * n76_o_eps := by push_cast; ring
  rw [Bw, n76_o_Bg, mul_add, ← mul_div_assoc, mul_add, e3, n76_o_aS_eq hW1, n76_o_aS_eq hW2]
  rw [show n76_o_eps * (((W : ℂ) * n76_o_eps) ^ 2 * ∫ y in (0 : ℝ)..1, mS n75_c2_uh
        ((y : ℂ) * ((W : ℂ) * n76_o_eps)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * n76_o_eps) ^ 2 / 2) /
          (√2 : ℂ)) =
      ((W : ℂ) ^ 2 * n76_o_eps ^ 2) * (n76_o_eps * ∫ y in (0 : ℝ)..1, mS n75_c2_uh
        ((y : ℂ) * ((W : ℂ) * n76_o_eps)) ((1 - (y : ℂ) ^ 2) * ((W : ℂ) * n76_o_eps) ^ 2 / 2) /
          (√2 : ℂ)) by ring,
    hI, n76_o_eps_sq]
  ring

/-- The data satisfy the hypotheses of the generic step on `[−r₀, r₀]`. -/
lemma n76_o_GD_holds : n76_o_GD n76_o_a n76_o_P n76_nl_om n76_o_r0 := by
  refine ⟨n76_o_r0_pos, n76_o_continuous_a, n76_o_continuous_P, ?_⟩
  intro y hy s hs0 hs1
  have hy' : |y| ≤ n76_o_r0 := abs_le.2 hy
  have hb := n76_o_ball_R hy'
  rw [n76_o_P, n76_o_cl_eq hy]
  refine n75_c2_hypW.omega _ hb _ ?_
  rw [norm_mul, n76_nl_norm_om, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0, norm_mul,
    n76_o_eps_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, n75_c2_R_sq]
  rw [n76_o_r0_sq] at hs1
  linarith

/-- `e^{iu/2}(1 − e^{iû})^{−1/2} = e^{−iπ/4}A(û)` on `0 < Re û < 2π`. -/
lemma n76_o_amp_eq {u : ℂ} (hu : u + π / 2 ∈ n76_W) :
    cexp (I * u / 2) * n76_sq (u + π / 2) = cexp (-(π / 4 : ℂ) * I) * Aamp (u + π / 2) := by
  rw [n76_sq_eq_W hu, Aamp, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- **Steps 1 and 4 of the proof of Lemma P297**: the integral over the lifts. -/
theorem n76_o_lift_main
    (ha : ∀ y ∈ Icc (-n76_o_r0) n76_o_r0, 0.004 ≤ n76_o_d (n76_o_lift y + π / 2) ∧
      0.17 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (n76_o_lift y + π / 2)) :
    ∃ C : ℝ, ∀ ρ φ : ℝ, 0 < ρ → ρ ≤ 1 / 2 → n76_nl_psi ≤ φ → φ < π / 2 →
      ‖(∫ y in (-n76_o_r0)..n76_o_r0, n76_Mt (ρ * cexp (φ * I)) (n76_o_lift y) *
          (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps)) -
        cexp (I * Vcl / (2 * (ρ * cexp (φ * I)))) * n76_nl_lap (ρ * cexp (φ * I))‖ ≤
      C * ρ * ‖cexp (I * Vcl / (2 * (ρ * cexp (φ * I))))‖ *
        Real.exp (-(0.39 * n76_nl_k ρ φ)) := by
  have hpi := Real.pi_pos
  have hs := n76_o_sin_pos
  have hℓ : (0 : ℝ) < 0.004 := by norm_num
  obtain ⟨hc0, -⟩ := n48_fP268_c hℓ
  set c := n48_fcl 0.004
  obtain ⟨Ma', hMa'⟩ :=
    (isCompact_Icc (a := -n76_o_r0) (b := n76_o_r0)).exists_bound_of_continuousOn
    n76_o_continuous_a.continuousOn
  set Ma := max Ma' 0
  have hMa0 : 0 ≤ Ma := le_max_right _ _
  refine ⟨n76_o_r0 * (2 * Ma * (c * Real.exp c) * Real.exp 0.39) * 2.4,
    fun ρ φ hρ hρ2 hφ1 hφ2 ↦ ?_⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτdef
  set T : ℂ := τ / n76_nl_om with hTdef
  set k := n76_nl_k ρ φ with hkdef
  have hkT : (1 / T).re = k := n76_o_T_re hρ
  obtain ⟨hk1, hk2⟩ := n76_o_k_bounds hρ hρ2 hφ1 hφ2.le
  have hτ0 : τ ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have hτT : τ = T * n76_nl_om := by rw [hTdef]; field_simp [n76_o_om_ne]
  have hae : 0 < (cexp ((n76_nl_psi : ℂ) * I) / τ).re := by
    rw [n76_re_exp_div hρ]
    exact div_pos (by linarith [n76_nl_cos_ge hφ1 hφ2.le]) hρ
  -- the line condition on the lifts
  have hline : ∀ y ∈ Icc (-n76_o_r0) n76_o_r0, n48_fLine 0.004 n76_nl_psi (n76_o_P y) := by
    intro y hy
    rw [n76_o_P_eq hy]
    exact n76_o_line hs (by norm_num) (ha y hy).1
      (by have := (ha y hy).2; simp only [n76_o_d] at this; linarith)
  have hE : ∀ y ∈ Icc (-n76_o_r0) n76_o_r0, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (n76_o_P y, (x : ℂ) * n76_nl_om)‖ ≤ c * Real.exp (2 * √(c * x)) :=
    fun y hy x hx ↦ (n76_P292c hℓ hae (hline y hy)).1 x hx
  have hMa : ∀ y ∈ Icc (-n76_o_r0) n76_o_r0, ‖n76_o_a y‖ ≤ Ma :=
    fun y hy ↦ (hMa' y hy).trans (le_max_left _ _)
  have hgen := n76_o_generic n76_o_GD_holds n76_nl_norm_om hc0 hMa hE (T := T)
    (by rw [hkT]; linarith)
  rw [n76_o_r0_sq, hkT] at hgen
  -- the integrand on the lifts
  have hlift : ∫ y in (-n76_o_r0)..n76_o_r0, n76_Mt τ (n76_o_lift y) *
        (deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps) =
      cexp (-(π / 4 : ℂ) * I) * cexp (I * Vcl / (2 * τ)) *
        ∫ y in (-n76_o_r0)..n76_o_r0, n76_o_K n76_o_a n76_o_P n76_nl_om T y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith [n76_o_r0_pos])] at hy
    have hy' : |y| ≤ n76_o_r0 := abs_le.2 hy
    have hW := n76_o_lift_W hy'
    have hS : n76_o_lift y + π / 2 ∈ n76_Sphi n76_nl_psi :=
      n76_o_mem_S hs (by have := (ha y hy).1; unfold n76_o_d at this; linarith)
        (by have := (ha y hy).2; unfold n76_o_d at this; linarith)
    rw [n76_o_MG hρ hφ1 hφ2 _ hS, n76_o_G]
    have hPhi : cexp (n76_gp_Phi (n76_o_lift y) / τ) =
        cexp (I * Vcl / (2 * τ)) * cexp (-(y : ℂ) ^ 2 / (2 * T)) := by
      have h1 : n76_gp_Phi (n76_o_lift y) = V211.A1 - ((y ^ 2 / 2 : ℝ) : ℂ) * n76_nl_om := by
        have := n76_o_fc_eq hW
        rw [n76_o_fc, n76_o_f_lift hy'] at this
        linear_combination -this
      rw [h1, ← Complex.exp_add, V211.A1, hτT]
      congr 1
      field_simp [n76_o_om_ne]
      push_cast; ring
    have hB : n48_fB τ n76_nl_psi (n76_o_lift y + π / 2) =
        1 + n76_nl_om * n76_o_Lap n76_o_P n76_nl_om T y := by
      rw [n48_fB, n76_o_Lap, n76_o_P_eq hy, ← n76_nl_om, mul_comm n76_nl_om,
        ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only
      rw [(show -((x : ℂ) * n76_nl_om) / τ = -(x : ℂ) / T by rw [hτT]; field_simp [n76_o_om_ne])]
    have hA : n76_o_a y = Aamp (n76_o_lift y + π / 2) *
        deriv n75_c2_U ((y : ℂ) * n76_o_eps) * n76_o_eps := by
      rw [n76_o_a, n76_o_cl_eq hy, aS,
        show n75_c2_uh = fun s ↦ n75_c2_U s + (Real.pi : ℂ) / 2 from rfl,
        deriv_add_const, n76_o_lift]
    rw [show cexp (I * n76_o_lift y / 2) * n76_sq (n76_o_lift y + π / 2) *
        n48_fB τ n76_nl_psi (n76_o_lift y + π / 2) * cexp (n76_gp_Phi (n76_o_lift y) / τ) =
        (cexp (I * n76_o_lift y / 2) * n76_sq (n76_o_lift y + π / 2)) *
        n48_fB τ n76_nl_psi (n76_o_lift y + π / 2) * cexp (n76_gp_Phi (n76_o_lift y) / τ) by
      ring, n76_o_amp_eq hW, hPhi, hB, n76_o_K, hA]
    ring
  -- the main term
  have hlap : n76_nl_lap τ = cexp (-(π / 4 : ℂ) * I) *
      ∫ x in (0 : ℝ)..0.39, cexp (-(x : ℂ) / T) * (((√x)⁻¹ : ℝ) : ℂ) *
        n76_o_Bg n76_o_a n76_o_P n76_nl_om (√(2 * x)) := by
    rw [n76_nl_lap, n76_o_om_half, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hW : √(2 * x) ∈ Icc 0 n76_o_r0 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (by linarith [hx.2])⟩
    have hBw := n76_o_Bw_eq hW
    have h2 : (2 * (n76_nl_om * (x : ℂ))) ^ (1 / 2 : ℂ) = ((√(2 * x) : ℝ) : ℂ) * n76_o_eps := by
      rw [mul_comm n76_nl_om]
      exact n71_e2_cpow_two_mul n76_o_om_ne n76_o_om_half hx.1
    rw [n75_c2_b, bB, h2, ← hBw,
      (show -(n76_nl_om * (x : ℂ)) / τ = -(x : ℂ) / T by rw [hτT]; field_simp [n76_o_om_ne])]
    ring
  rw [hlift, hlap]
  have e1 : ‖cexp (-(π / 4 : ℂ) * I)‖ = 1 := by
    rw [show -(π / 4 : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set I1 := ∫ y in (-n76_o_r0)..n76_o_r0, n76_o_K n76_o_a n76_o_P n76_nl_om T y
  set I2 := ∫ x in (0 : ℝ)..0.39, cexp (-(x : ℂ) / T) * (((√x)⁻¹ : ℝ) : ℂ) *
    n76_o_Bg n76_o_a n76_o_P n76_nl_om (√(2 * x))
  set E := cexp (I * Vcl / (2 * τ))
  have hk3 : 0 < k - 1 := by linarith
  calc ‖cexp (-(π / 4 : ℂ) * I) * E * I1 - E * (cexp (-(π / 4 : ℂ) * I) * I2)‖
      = ‖E‖ * ‖I1 - I2‖ := by
        rw [show cexp (-(π / 4 : ℂ) * I) * E * I1 - E * (cexp (-(π / 4 : ℂ) * I) * I2) =
            cexp (-(π / 4 : ℂ) * I) * (E * (I1 - I2)) by ring, norm_mul, e1, one_mul, norm_mul]
    _ ≤ ‖E‖ * (n76_o_r0 * (2 * Ma * (c * Real.exp c) * Real.exp 0.39) / (k - 1) *
          Real.exp (-(0.39 * k))) := by gcongr
    _ = ‖E‖ * (n76_o_r0 * (2 * Ma * (c * Real.exp c) * Real.exp 0.39)) * (1 / (k - 1)) *
          Real.exp (-(0.39 * k)) := by ring
    _ ≤ ‖E‖ * (n76_o_r0 * (2 * Ma * (c * Real.exp c) * Real.exp 0.39)) * (2.4 * ρ) *
          Real.exp (-(0.39 * k)) := by
        have : 0 ≤ ‖E‖ * (n76_o_r0 * (2 * Ma * (c * Real.exp c) * Real.exp 0.39)) := by
          have := n76_o_r0_pos; positivity
        gcongr
    _ = _ := by ring

end MockTheta.N76
