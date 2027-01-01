module

public import MockTheta.N74FC123f
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the remainders `T₂`, `T₃` of Theorem 123 uniformly in `c`

Copies of `n74_f_T2`, `n74_f_T3a`, `n74_f_T3b` (`MockTheta.N74FC123e`, `MockTheta.N74FC123f`)
with the constants independent of `c`: for `T₂` under `(|c| + 1)|t| ≤ 4` (the proof is the
same), for `T₃` on the segment and on the ray under `c ≤ 0`, where `|e^{cv}| ≤ 1` because
`Re v ≥ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- **`T₂` is exponentially small**, with a constant independent of `c` (`(|c| + 1)|t| ≤ 4`). -/
theorem n74_m_T2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ 1 / 4 → (|c| + 1) * (2 * π * ‖x‖) ≤ 4 →
    IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
      (cexp (s / x) / (1 + cexp (s / x)))) (Iic 0) ∧
    ‖∫ s in Iic (0 : ℝ), n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
      (cexp (s / x) / (1 + cexp (s / x)))‖ ≤
      C * Real.exp (-(3 / 20) / (2 * π * ‖x‖)) *
        ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨CL, hCL0, hCL⟩ := n74_f_UB_left
  refine ⟨2 * CL, by positivity, fun c x hx0 h0 h1 hx4 hxc ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hir : x.im ≤ x.re / 2 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : b * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : a / 2 * ‖x‖ = x.re / 2 := by simp only [a]; field_simp
    linarith
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hCLx := hCL x hx0 hx4 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  set f := fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) *
    (cexp (s / x) / (1 + cexp (s / x)))
  have hfm : AEStronglyMeasurable f (volume.restrict (Iic 0)) := by
    refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
    · refine Continuous.measurable (hE0c.comp_continuous (by fun_prop) fun s ↦
        n74_f_strip_sub hxr ?_)
      simp [abs_of_pos hpi]
    · exact Measurable.div (by fun_prop) (by fun_prop)
  have hpt : ∀ s : ℝ, s ≤ 0 → ‖f s‖ ≤ 2 * CL * Real.exp (-(3 / 20) / T) * M * Real.exp s := by
    intro s hs
    set v : ℂ := (s : ℂ) + ((-π : ℝ) : ℂ) * I
    have hvre : v.re = s := by simp [v]
    have hv := n74_f_E0_le_V hCLx c (v := v) (by rw [hvre]; exact hs)
      (by simp [v, abs_of_pos hpi])
    rw [norm_mul, n74_f_norm_exp_c_ws, one_mul, hvre] at hv
    have hden := n74_f_one_add_exp_left hxi.le hir hs
    have hk : ‖cexp (s / x) / (1 + cexp (s / x))‖ ≤ 2 * ‖cexp (s / x)‖ := by
      rw [norm_div, div_le_iff₀ (by linarith [n74_f_exp_pi_bd])]
      have := n74_f_exp_pi_bd
      have hn := norm_nonneg (cexp (s / x))
      nlinarith
    -- the height
    have hQ := n74_f_Q_low a b s hs
    have hL := n74_f_Li2c_real (Real.exp_pos s).le (Real.exp_le_one_iff.2 hs)
    have hre := n74_f_re_div_t_ab hx0 (n74_f_V v - n74_f_V (-n74_f_ws))
    rw [hQ] at hre
    have hsx : ((s : ℂ) / x).re = 2 * π * s * a / T := by
      rw [n74_f_div_x_re, Complex.normSq_eq_norm_sq, hT]; simp only [a]; field_simp
    have hnum := n74_f_num_low ha hb.le hba hL.2.1 hs
    set X := b * (π ^ 2 / 6 - s ^ 2 / 4 - (Li2c (Real.exp s)).re) -
      a * (π * s / 2 + Cl2 (π / 3)) with hX
    have hexp : c * s + (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re +
        ((s : ℂ) / x).re) ≤ -(3 / 20) / T + s := by
      rw [hre, hsx]
      have h4 : |c| + 1 ≤ 4 / T := by rw [le_div_iff₀ hT0]; linarith
      have hsum : X / T + 2 * π * s * a / T ≤ -(3 / 20) / T + 4 / T * s := by
        have := div_le_div_of_nonneg_right hnum hT0.le
        calc X / T + 2 * π * s * a / T = (X + 2 * π * s * a) / T := by ring
          _ ≤ (-(3 / 20) + 4 * s) / T := this
          _ = _ := by ring
      have h5 : c * s + 4 / T * s ≤ s := by
        have : 0 ≤ (c - 1 + 4 / T) := by linarith [neg_abs_le c]
        nlinarith
      linarith
    have hEV : ‖cexp (n74_f_V v / (-2 * π * I * x))‖ * ‖cexp (s / x)‖ =
        M * Real.exp (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re +
          ((s : ℂ) / x).re) := by
      simp only [M, Complex.norm_exp, ← Real.exp_add]
      congr 1
      rw [sub_div, sub_re]; ring
    calc ‖f s‖ = ‖n74_f_E0 x c v‖ * ‖cexp (s / x) / (1 + cexp (s / x))‖ := norm_mul _ _
      _ ≤ (CL * Real.exp (c * s) * ‖cexp (n74_f_V v / (-2 * π * I * x))‖) *
          (2 * ‖cexp (s / x)‖) := mul_le_mul hv hk (norm_nonneg _) (by positivity)
      _ = 2 * CL * Real.exp (c * s) * (‖cexp (n74_f_V v / (-2 * π * I * x))‖ *
          ‖cexp (s / x)‖) := by ring
      _ = 2 * CL * Real.exp (c * s) * (M * Real.exp
          (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re + ((s : ℂ) / x).re)) := by
          rw [hEV]
      _ = 2 * CL * M * Real.exp (c * s +
          (((n74_f_V v - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re + ((s : ℂ) / x).re)) := by
          rw [Real.exp_add (c * s)]; ring
      _ ≤ 2 * CL * M * Real.exp (-(3 / 20) / T + s) := by
          gcongr
      _ = _ := by rw [Real.exp_add]; ring
  have hbi : IntegrableOn (fun s ↦ 2 * CL * Real.exp (-(3 / 20) / T) * M * Real.exp s)
      (Iic 0) := (integrableOn_exp_Iic 0).const_mul _
  have hfi : IntegrableOn f (Iic 0) :=
    hbi.mono' hfm ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hpt))
  refine ⟨hfi, ?_⟩
  refine (norm_integral_le_of_norm_le hbi
    ((ae_restrict_iff' measurableSet_Iic).2 (Eventually.of_forall hpt))).trans ?_
  rw [integral_const_mul, integral_exp_Iic_zero]
  ring_nf
  rfl


/-- **`T₃` on the segment `0 < s ≤ 2` is exponentially small**, uniformly for `c ≤ 0`. -/
theorem n74_m_T3a : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c ≤ 0 → ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ 1 / 4 →
    IntegrableOn (fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) /
      (1 + cexp (s / x))) (Ioc 0 2) ∧
    ‖∫ s in Ioc (0 : ℝ) 2, n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))‖ ≤
      C * Real.exp (-(89 / 100) / (2 * π * ‖x‖)) *
        ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  obtain ⟨CR, hCR0, hCR⟩ := n74_f_UB_right
  refine ⟨4 * CR, by positivity, fun c hc x hx0 h0 h1 hx4 ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hir : x.im ≤ x.re / 2 := by
    have h := mul_le_mul_of_nonneg_right hba hxn.le
    have e1 : b * ‖x‖ = x.im := div_mul_cancel₀ _ hxn.ne'
    have e2 : a / 2 * ‖x‖ = x.re / 2 := by simp only [a]; field_simp
    linarith
  set M := ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖
  have hCRx := hCR x hx0 hx4 harg
  have hcx := half_lt_inv_re_cone hx0 hx4 hcone
  have hE0c := (n74_f_E0_diff hxr hcx c).continuousOn
  set f := fun s : ℝ ↦ n74_f_E0 x c ((s : ℂ) + ((-π : ℝ) : ℂ) * I) / (1 + cexp (s / x))
  have hfm : AEStronglyMeasurable f (volume.restrict (Ioc 0 2)) := by
    refine Measurable.aestronglyMeasurable (Measurable.div ?_ (by fun_prop))
    refine Continuous.measurable (hE0c.comp_continuous (by fun_prop) fun s ↦
      n74_f_strip_sub hxr ?_)
    simp [abs_of_pos hpi]
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 2, ‖f s‖ ≤ 2 * CR *
      Real.exp (-(89 / 100) / T) * M := by
    intro s hs
    set v : ℂ := (s : ℂ) + ((-π : ℝ) : ℂ) * I
    have hvre : v.re = s := by simp [v]
    set Z := v ^ 2 / 4 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))
    have hF := hCRx v (by rw [hvre]; exact hs.1.le) (by simp [v, abs_of_pos hpi])
    have hE : ‖n74_f_E0 x c v‖ ≤ CR * ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (c * s) := by
      rw [n74_f_E0, norm_mul, norm_mul]
      have h1 : ‖cexp (((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) /
          (-2 * π * I * x)))‖ * ‖cexp (-(v ^ 2 / (4 * (-2 * π * I * x))))‖ =
          ‖cexp (Z / (-2 * π * I * x))‖ := by
        rw [← norm_mul, ← Complex.exp_add]; congr 2; simp only [Z]; field_simp; ring
      have h2 : ‖cexp (c * v)‖ = Real.exp (c * s) := by
        rw [Complex.norm_exp, re_ofReal_mul, hvre]
      rw [h2, ← h1]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (norm_nonneg _))
        (Real.exp_pos _).le).trans (le_of_eq (by ring))
    have hden := n74_f_one_add_exp_right hxi.le hir hs.1.le
    have hk : 1 / ‖1 + cexp (s / x)‖ ≤ 2 * Real.exp (-((s : ℂ) / x).re) := by
      have := n74_f_exp_pi_bd
      have hp : 0 < (1 - Real.exp (-π)) * Real.exp (((s : ℂ) / x).re) := by
        exact mul_pos (by linarith) (Real.exp_pos _)
      rw [div_le_iff₀ (hp.trans_le hden), Real.exp_neg]
      have h3 : Real.exp (((s : ℂ) / x).re) * (Real.exp (((s : ℂ) / x).re))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.exp_pos _).ne'
      have h4 := mul_le_mul_of_nonneg_left hden
        (by positivity : (0 : ℝ) ≤ 2 * (Real.exp (((s : ℂ) / x).re))⁻¹)
      nlinarith
    have hQ := n74_f_Q_up a b s hs.1.le
    have hL := n74_f_Li2c_real (Real.exp_pos (-s)).le (Real.exp_le_one_iff.2 (by linarith [hs.1]))
    have hre := n74_f_re_div_t_ab hx0 (Z - n74_f_V (-n74_f_ws))
    rw [hQ] at hre
    have hsx : ((s : ℂ) / x).re = 2 * π * s * a / T := by
      rw [n74_f_div_x_re, Complex.normSq_eq_norm_sq, hT]; simp only [a]; field_simp
    have hnum := n74_f_num_up ha hb.le hba hL.2.2 hs.1.le hs.2
    have hexp : c * s + (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re -
        ((s : ℂ) / x).re) ≤ -(89 / 100) / T := by
      rw [hre, hsx]
      have h1 : c * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hs.1.le
      have h2 := div_le_div_of_nonneg_right hnum hT0.le
      have e : (b * (s ^ 2 / 4 - π ^ 2 / 6 + (Li2c (Real.exp (-s))).re) -
          a * (-(π * s / 2) + Cl2 (π / 3))) / T - 2 * π * s * a / T =
          (b * (s ^ 2 / 4 - π ^ 2 / 6 + (Li2c (Real.exp (-s))).re) -
          a * (-(π * s / 2) + Cl2 (π / 3)) - 2 * π * s * a) / T := by ring
      linarith
    have hEV : ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (-((s : ℂ) / x).re) =
        M * Real.exp (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re -
          ((s : ℂ) / x).re) := by
      simp only [M, Complex.norm_exp, ← Real.exp_add]
      congr 1
      rw [sub_div, sub_re]; ring
    have hfs : ‖f s‖ = ‖n74_f_E0 x c v‖ * (1 / ‖1 + cexp (s / x)‖) := by
      simp only [f, norm_div]; ring
    rw [hfs]
    calc ‖n74_f_E0 x c v‖ * (1 / ‖1 + cexp (s / x)‖)
        ≤ (CR * ‖cexp (Z / (-2 * π * I * x))‖ * Real.exp (c * s)) *
          (2 * Real.exp (-((s : ℂ) / x).re)) := mul_le_mul hE hk (by positivity) (by positivity)
      _ = 2 * CR * Real.exp (c * s) * (‖cexp (Z / (-2 * π * I * x))‖ *
          Real.exp (-((s : ℂ) / x).re)) := by ring
      _ = 2 * CR * Real.exp (c * s) * (M * Real.exp
          (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re - ((s : ℂ) / x).re)) := by
          rw [hEV]
      _ = 2 * CR * M * Real.exp (c * s +
          (((Z - n74_f_V (-n74_f_ws)) / (-2 * π * I * x)).re - ((s : ℂ) / x).re)) := by
          rw [Real.exp_add (c * s)]; ring
      _ ≤ 2 * CR * M * Real.exp (-(89 / 100) / T) := by gcongr
      _ = _ := by ring
  have hfin : volume (Ioc (0 : ℝ) 2) < ⊤ := measure_Ioc_lt_top
  refine ⟨IntegrableOn.of_bound hfin hfm _
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt)), ?_⟩
  refine (norm_setIntegral_le_of_norm_le_const hfin hpt).trans ?_
  rw [Real.volume_real_Ioc_of_le (by norm_num)]
  ring_nf
  rfl

/-- **The ray part is exponentially small**, uniformly for `c ≤ 0`. -/
theorem n74_m_T3b : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, c ≤ 0 → ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ 1 / 4 → 2 * (2 * π * ‖x‖) ≤ π →
    IntegrableOn (n74_f_Fhat2 x (n74_f_u2 x c)) (Ioi 2) ∧
    ‖∫ s in Ioi (2 : ℝ), n74_f_Fhat2 x (n74_f_u2 x c) s‖ ≤
      C * Real.exp (-8 / (2 * π * ‖x‖)) *
        ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  refine ⟨Real.exp (21 * π + 1 + π), by positivity, fun c hc x hx0 h0 h1 hx4 hxc ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  set KM := ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hee := n74_f_e_eq hx0
  set C₀ := Real.exp (21 * π + 1 + π)
  have hpt : ∀ s ∈ Ioi (2 : ℝ), ‖n74_f_Fhat2 x (n74_f_u2 x c) s‖ ≤
      C₀ * Real.exp (-8 / T) * KM * Real.exp (-(s - 2)) := by
    intro s hs
    have hs' : ¬ s ≤ 2 := not_le.2 hs
    set ρ := s - 2 with hρdef
    have hρ : 0 ≤ ρ := by simp only [ρ]; linarith [hs.out]
    set w := n74_f_wv + 2 + (ρ : ℂ) * ((a : ℂ) + b * I)
    have hw : n74_f_wv + 2 + ((s - 2 : ℝ) : ℂ) * n74_f_e x = w := by rw [hee]
    have hwre : w.re = 2 + ρ * a := by rw [n74_f_ray2_re _ (ofReal_im ρ), ofReal_re]
    have hwim : w.im = π + ρ * b := by rw [n74_f_ray2_im _ (ofReal_im ρ), ofReal_re]
    simp only [n74_f_Fhat2, hs', ↓reduceIte]
    rw [hw, n74_f_F2_eq hxi, norm_mul _ (n74_f_e x), n74_f_norm_e hx0, mul_one, norm_mul,
      norm_mul, norm_mul]
    have hρa : 0 ≤ ρ * a := mul_nonneg hρ (by linarith)
    have hρb : 0 ≤ ρ * b := mul_nonneg hρ hb.le
    have hP := n74_f_P_ray_le hxi hx4 h89 harg (w := w) (by rw [hwre]; linarith)
      (by rw [hwim]; linarith)
    have hcw : ‖cexp (c * w)‖ = Real.exp (c * (2 + ρ * a)) := by
      rw [Complex.norm_exp, re_ofReal_mul, hwre]
    have hcomb : ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ *
        ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * ‖cexp (π * I * w / (-2 * π * I * x))‖ =
        KM * Real.exp (n74_f_psi a b ρ / T) := by
      rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add,
        n74_f_norm_exp_eq _ ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))]
      congr 2
      rw [n74_f_psi, ← n74_f_re_div_t_ab hx0]
      congr 1
      simp only [w, n74_f_Vp]
      field_simp
      ring
    have hψ := n74_f_psi_le ha hb.le hba hab hρ
    have hexp0 := n74_f_ray_exp (c := 0) ha hb.le hab hρ hT0 (by simpa using hxc) hψ
    have hexp : π + ρ * b + c * (2 + ρ * a) + n74_f_psi a b ρ / T ≤ π + -8 / T + -ρ := by
      have : c * (2 + ρ * a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
      simp only [abs_zero, zero_mul, mul_zero, add_zero] at hexp0
      linarith
    calc ‖n74_f_P x w‖ * ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * ‖cexp (c * w)‖ *
          ‖cexp (π * I * w / (-2 * π * I * x))‖
        ≤ (Real.exp (21 * π + 1) * Real.exp w.im *
            ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖) *
          ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * ‖cexp (c * w)‖ *
          ‖cexp (π * I * w / (-2 * π * I * x))‖ := by gcongr
      _ = Real.exp (21 * π + 1) * Real.exp w.im * ‖cexp (c * w)‖ *
          (‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ *
            ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ *
            ‖cexp (π * I * w / (-2 * π * I * x))‖) := by ring
      _ = Real.exp (21 * π + 1) * KM *
          Real.exp (π + ρ * b + c * (2 + ρ * a) + n74_f_psi a b ρ / T) := by
          rw [hcomb, hcw, hwim]; simp only [Real.exp_add]; ring
      _ ≤ Real.exp (21 * π + 1) * KM * Real.exp (π + -8 / T + -ρ) := by gcongr
      _ = C₀ * Real.exp (-8 / T) * KM * Real.exp (-ρ) := by
          simp only [C₀, Real.exp_add]; ring
  have hbi : IntegrableOn (fun s ↦ C₀ * Real.exp (-8 / T) * KM * Real.exp (-(s - 2)))
      (Ioi 2) := by
    have : (fun s : ℝ ↦ C₀ * Real.exp (-8 / T) * KM * Real.exp (-(s - 2))) =
        fun s ↦ (C₀ * Real.exp (-8 / T) * KM * Real.exp 2) * Real.exp (-s) := by
      funext s; rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
    rw [this]
    exact (integrableOn_exp_neg_Ioi 2).const_mul _
  have hfm : AEStronglyMeasurable (n74_f_Fhat2 x (n74_f_u2 x c)) (volume.restrict (Ioi 2)) :=
    (n74_f_measurable_Fhat2 hxi _).aestronglyMeasurable
  have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioi).2 (Eventually.of_forall hpt)
  refine ⟨hbi.mono' hfm hae, (norm_integral_le_of_norm_le hbi hae).trans (le_of_eq ?_)⟩
  have e : ∫ s in Ioi (2 : ℝ), C₀ * Real.exp (-8 / T) * KM * Real.exp (-(s - 2)) =
      C₀ * Real.exp (-8 / T) * KM * (Real.exp 2 * ∫ s in Ioi (2 : ℝ), Real.exp (-s)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext s
    rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
  rw [e, integral_exp_neg_Ioi, ← Real.exp_add (2 : ℝ), add_neg_cancel, Real.exp_zero, mul_one]

end MockTheta.N74
