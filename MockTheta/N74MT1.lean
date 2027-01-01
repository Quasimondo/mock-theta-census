module

public import MockTheta.N74MMc
public import MockTheta.N74FT1M
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the main part `T₁` of Theorem 123, uniformly for `−0.2/|t| ≤ c ≤ 0`

Notation of `MockTheta.N74FT1L`, `MockTheta.N74FT1M`: `T₁ = ∫_{−∞}^0 E₀(s − iπ) ds`, moved to the
contour `L″` (`n74_f_f1`, `n74_f_f1_integral`), `M = |e^{V(v₋)/t}|`, `T = |t|`.

* `n74_m_f1_le`: on all of `L″`, `|f₁(s)| ≤ C_L·M·e^{−min(s², |s|)/(400T)}` for
  `−0.2/T ≤ c ≤ 0`: on the imaginary axis `|e^{cv}| = 1`, on the left half-line the factor
  `e^{|c||Re v|}` is absorbed by the drop `2·Cl₂·a` (`n74_m_L1_T1c`);
* `n74_m_T1_le`: **`|T₁| ≤ C·T^{1/2}·M`** (Step 5 of Theorem 123 as an upper bound, v121 §3 (ii)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N49 MockTheta.N46

variable {x : ℂ}

/-- **The integrand on `L″`**, uniformly for `−0.2/|t| ≤ c ≤ 0`. -/
theorem n74_m_f1_le {CL : ℝ} (hCL : ∀ v : ℂ, v.re ≤ 0 → |v.im| ≤ π →
      ‖cexp (fadInt x v (1 / 2))‖ ≤ CL * ‖cexp (-(Li2c (-cexp v)) / (-2 * π * I * x))‖)
    (hCL0 : 0 ≤ CL) (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ Real.arctan (1 / 2))
    {c : ℝ} (hcT : -c * ‖-2 * π * I * x‖ ≤ 0.2) (s : ℝ) :
    ‖n74_f_f1 x c s‖ ≤ CL * ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ *
      Real.exp (-(1 / 400 * min (s ^ 2) |s|) / ‖-2 * π * I * x‖) := by
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hpi := Real.pi_pos
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hL := n74_m_L1_T1c hx0 ha hb.le hba hab s
  have hnV := n74_m_norm_exp_V hx0 (n74_f_Vc1 x s) (n74_f_V (-n74_f_ws))
  set ψ := ((n74_f_Vc1 x s - n74_f_V (-n74_f_ws)) *
    (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re
  have hexp0 := Real.exp_pos (-(1 / 400 * min (s ^ 2) |s|) / T)
  by_cases h1 : s ≤ -(4 * π / 3)
  · have hfe : n74_f_f1 x c s = I * (cexp (c * n74_f_ws) *
        n74_f_E0 x c (n74_f_ws + ((s + 4 * π / 3 : ℝ) : ℂ))) := by
      simp only [n74_f_f1, h1, ↓reduceIte, min_eq_left h1]; ring
    have hVe : n74_f_Vc1 x s = n74_f_V (n74_f_ws + ((s + 4 * π / 3 : ℝ) : ℂ)) := by
      simp only [n74_f_Vc1, h1, ↓reduceIte, min_eq_left h1]
    have hv := n74_f_E0_le_V hCL c (v := n74_f_ws + ((s + 4 * π / 3 : ℝ) : ℂ))
      (by rw [add_re, n74_f_ws_re, ofReal_re]; linarith)
      (by rw [add_im, n74_f_ws_im, ofReal_im, add_zero, abs_of_pos (by positivity)]; linarith)
    rw [add_re, n74_f_ws_re, ofReal_re, zero_add, ← hVe, hnV] at hv
    rw [hfe, norm_mul, norm_I, one_mul]
    have hmax : max (-(s + 4 * π / 3)) 0 = -(s + 4 * π / 3) := max_eq_left (by linarith)
    rw [hmax] at hL
    have hcs : c * (s + 4 * π / 3) ≤ 0.2 * (-(s + 4 * π / 3)) / T := by
      rw [le_div_iff₀ hT0]; nlinarith
    have hsum : c * (s + 4 * π / 3) + ψ / T ≤ -(1 / 400 * min (s ^ 2) |s|) / T := by
      have e : 0.2 * (-(s + 4 * π / 3)) / T + ψ / T = (ψ + 0.2 * (-(s + 4 * π / 3))) / T := by
        ring
      have := div_le_div_of_nonneg_right hL hT0.le
      linarith
    calc ‖cexp (c * n74_f_ws) * n74_f_E0 x c (n74_f_ws + ((s + 4 * π / 3 : ℝ) : ℂ))‖
        ≤ CL * Real.exp (c * (s + 4 * π / 3)) * (M * Real.exp (ψ / T)) := hv
      _ = CL * M * Real.exp (c * (s + 4 * π / 3) + ψ / T) := by
          rw [Real.exp_add (c * _)]; ring
      _ ≤ _ := by gcongr
  by_cases h2 : s ≤ π / 3
  · have h3 : max (-(4 * π / 3)) s = s := max_eq_right (by linarith)
    have hfe : n74_f_f1 x c s = cexp (c * n74_f_ws) *
        n74_f_E0 x c (((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I) := by
      simp only [n74_f_f1, h1, h2, ↓reduceIte, min_eq_left h2, h3]
    have hVe : n74_f_Vc1 x s =
        n74_f_V (((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I) := by
      simp only [n74_f_Vc1, h1, h2, ↓reduceIte]
      rw [ofReal_zero, zero_add, n74_f_V_axis (by linarith) (by linarith)]
      congr 3; ring_nf
    have hv := n74_f_E0_le_V hCL c (v := ((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I)
      (by simp) (by simp; exact abs_le.2 ⟨by linarith, by linarith⟩)
    have hre0 : (((0 : ℝ) : ℂ) + ((-(2 * π / 3) - s : ℝ) : ℂ) * I).re = 0 := by simp
    rw [hre0, mul_zero, Real.exp_zero, mul_one, ← hVe, hnV] at hv
    rw [hfe]
    have hmax : max (-(s + 4 * π / 3)) 0 = 0 := max_eq_right (by linarith)
    rw [hmax, mul_zero, add_zero] at hL
    calc _ ≤ CL * (M * Real.exp (ψ / T)) := hv
      _ = CL * M * Real.exp (ψ / T) := by ring
      _ ≤ _ := by gcongr
  · simp only [n74_f_f1, h1, h2, ↓reduceIte, norm_zero]
    positivity

/-- **v121 Lemma P102 (ii) for `T₁`**: `|T₁| ≤ C·|t|^{1/2}·|e^{V(v₋)/t}|` uniformly for
`0 < arg x ≤ arctan ½`, `|x| ≤ 1/(8π)` and `−0.2/|t| ≤ c ≤ 0`. -/
theorem n74_m_T1_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖-2 * π * I * x‖ ≤ 1 / 4 → ∀ c : ℝ, c ≤ 0 →
    -c * ‖-2 * π * I * x‖ ≤ 0.2 →
    ‖∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I)‖ ≤
      C * √‖-2 * π * I * x‖ * ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨CL, hCL0, hCL⟩ := n74_f_UB_left
  refine ⟨CL * (√(400 * π) + 800), by positivity, fun x hx0 h0 h1 hT4 c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    rw [htn] at hT4; have := Real.pi_gt_three; nlinarith [norm_nonneg x]
  have hCLx := hCL x hx0 hx4 harg
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  -- measurability (as in `n74_f_T1_asymp`)
  have hfm : AEStronglyMeasurable (n74_f_f1 x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_f1
    refine Measurable.ite measurableSet_Iic ?_ (Measurable.ite measurableSet_Iic ?_
      measurable_const)
    · refine Continuous.measurable (continuous_const.mul (hE0c.comp_continuous (by fun_prop)
        fun s ↦ n74_f_strip_sub hxr ?_))
      rw [add_im, n74_f_ws_im, ofReal_im, add_zero, abs_of_pos (by positivity)]; linarith
    · refine Continuous.measurable (continuous_const.mul (hE0c.comp_continuous (by fun_prop)
        fun s ↦ n74_f_strip_sub hxr ?_))
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
      have h1 := le_max_left (-(4 * π / 3)) (min s (π / 3))
      have h2 := max_le (by linarith : -(4 * π / 3) ≤ π / 3) (min_le_right s (π / 3))
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hpt := n74_m_f1_le hCLx hCL0 hx0 h0 h1 hcT
  set k := 1 / 400 / T with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨hgi, hg⟩ := n74_m_expmin hk0
  have hpt' : ∀ s : ℝ, ‖n74_f_f1 x c s‖ ≤ CL * M * Real.exp (-(k * min (s ^ 2) |s|)) := by
    intro s
    refine (hpt s).trans (le_of_eq ?_)
    congr 2; simp only [k]; ring
  have hgi' : Integrable fun s : ℝ ↦ CL * M * Real.exp (-(k * min (s ^ 2) |s|)) :=
    hgi.const_mul _
  have hfi : Integrable (n74_f_f1 x c) := hgi'.mono' hfm (Eventually.of_forall hpt')
  have hI := n74_f_f1_integral hx0 hxi hx4 harg c hfi
  have hnorm : ‖I * cexp (c * n74_f_ws)‖ = 1 := by
    rw [norm_mul, norm_I, one_mul, n74_f_norm_exp_c_ws]
  have hT1 : ‖∫ s in Iic (0 : ℝ), n74_f_E0 x c (s + (-π : ℝ) * I)‖ =
      ‖∫ s, n74_f_f1 x c s‖ := by
    rw [hI, norm_mul, hnorm, one_mul]
  rw [hT1]
  have hb := norm_integral_le_of_norm_le hgi' (Eventually.of_forall hpt')
  rw [integral_const_mul] at hb
  refine hb.trans ?_
  have hCM : 0 ≤ CL * M := by positivity
  have hsq : √(π / k) = √(400 * π) * √T := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; simp only [k]; field_simp
  have h2k : 2 / k ≤ 800 * √T := by
    have hT1 : T ≤ 1 := by linarith
    have hsT : T ≤ √T := by
      rw [Real.le_sqrt' hT0]; nlinarith
    have : 2 / k = 800 * T := by simp only [k]; field_simp; ring
    rw [this]; linarith
  calc CL * M * ∫ s : ℝ, Real.exp (-(k * min (s ^ 2) |s|))
      ≤ CL * M * (√(π / k) + 2 / k) := by gcongr
    _ ≤ CL * M * (√(400 * π) * √T + 800 * √T) := by rw [hsq]; gcongr
    _ = CL * (√(400 * π) + 800) * √T * M := by ring

end MockTheta.N74
