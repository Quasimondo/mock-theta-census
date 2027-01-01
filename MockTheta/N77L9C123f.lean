module

public import MockTheta.N74FC123f
public import MockTheta.N77L9C122
import Mathlib.Tactic

/-!
# v120 Theorem 123: the remainder on the ray, for `0 < arg x ≤ arctan(4/5)`

A copy of `n74_f_T3b` (`MockTheta.N74FC123f`) for `tan(arg x) ≤ 4/5`: on the ray
`w = iπ + 2 + ρe` the function `ψ` of `MockTheta.N74FC123f` satisfies `ψ(0) ≤ −7` (instead of
`−8`) and `ψ′ ≤ −π`, with Step 4 (b) for `cos(arg x) ≥ 0.78` (`n77_l9_P_ray_le`).

* `n77_l9_T3b`: `∫_2^∞ F̂₂ = O(|e^{(V(v₋) − π²)/t}|·e^{−7/|t|})`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

variable {x : ℂ}

/-- `ψ(0) ≤ −7`. -/
lemma n77_l9_psi_zero {a b : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5) :
    n74_f_psi a b 0 ≤ -7 := by
  have hL := n74_f_Li2c_real (Real.exp_pos (-2)).le (Real.exp_le_one_iff.2 (by norm_num))
  have hCl := n74_d_Cl2_ge
  have hπ' := Real.pi_gt_three
  have e : n74_f_psi a b 0 =
      b * (1 - π ^ 2 / 6 + (Li2c (Real.exp (-2))).re) - a * (3 * π + Cl2 (π / 3)) := by
    rw [n74_f_psi, ofReal_zero, zero_mul, add_zero, n74_f_Vp, n74_f_neg_exp_neg_w0, n74_f_V_vm]
    simp only [n74_f_wv, mul_re, mul_im, sub_re, sub_im, neg_re, neg_im, div_re, div_im, add_re,
      add_im, ofReal_re, ofReal_im, I_re, I_im, pow_two, hL.1, re_ofNat, im_ofNat]
    norm_num
    ring
  rw [e]
  have h1 : b * (1 - π ^ 2 / 6 + (Li2c (Real.exp (-2))).re) ≤ b * 1 :=
    mul_le_mul_of_nonneg_left (by linarith [hL.2.2]) hb
  nlinarith

/-- **`ψ(ρ) ≤ −7 − πρ`** for `ρ ≥ 0`. -/
lemma n77_l9_psi_le {a b ρ : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hba : b ≤ 4 * a / 5)
    (hab : a ^ 2 + b ^ 2 = 1) (hρ : 0 ≤ ρ) : n74_f_psi a b ρ ≤ -7 - π * ρ := by
  have h0 := n77_l9_psi_zero ha hb hba
  have := n74_f_sub_le_of_deriv (p := 0) (q := ρ) hρ
    (fun s hs ↦ n74_f_hasDerivAt_psi (by linarith) hs.1)
    (ψ := fun s ↦ -(π * s)) (ψ' := fun _ ↦ -π)
    (fun s _ ↦ by convert ((hasDerivAt_id' s).const_mul π).neg using 1; ring)
    (fun s hs ↦ n74_f_dpsi (by linarith) hb hab hs.1.le)
  simp only [mul_zero, neg_zero, sub_zero] at this
  linarith

lemma n77_l9_ray_exp {a b c ρ T ψ : ℝ} (ha : 0.78 ≤ a) (hb : 0 ≤ b) (hab : a ^ 2 + b ^ 2 = 1)
    (hρ : 0 ≤ ρ) (hT0 : 0 < T) (hxc : (2 + |c|) * T ≤ π) (hψ : ψ ≤ -7 - π * ρ) :
    π + ρ * b + c * (2 + ρ * a) + ψ / T ≤ π + 2 * |c| + -7 / T + -ρ := by
  have h1 : ψ / T ≤ -7 / T - π / T * ρ := by
    rw [show -7 / T - π / T * ρ = (-7 - π * ρ) / T by ring]
    exact div_le_div_of_nonneg_right hψ hT0.le
  have h2 : 2 + |c| ≤ π / T := by rw [le_div_iff₀ hT0]; exact hxc
  have hb1 : b ≤ 1 := by nlinarith
  have ha1 : a ≤ 1 := by nlinarith
  have hbρ : ρ * b ≤ ρ := by nlinarith
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have hρa : 0 ≤ ρ * a := mul_nonneg hρ (by linarith)
  have hcρ : c * (2 + ρ * a) ≤ 2 * |c| + |c| * ρ := by
    have h3 : c * (2 + ρ * a) ≤ |c| * (2 + ρ * a) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have h5 : |c| * (ρ * a) ≤ |c| * ρ := mul_le_mul_of_nonneg_left (by nlinarith) hc0
    linarith
  have h4 : (1 + |c|) * ρ ≤ (π / T - 1) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ
  have e : (π / T - 1) * ρ = π / T * ρ - ρ := by ring
  have e2 : (1 + |c|) * ρ = ρ + |c| * ρ := by ring
  linarith

/-- **The ray part is exponentially small.** -/
theorem n77_l9_T3b (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (4 / 5) → ‖x‖ ≤ 1 / 4 → (2 + |c|) * (2 * π * ‖x‖) ≤ π →
    IntegrableOn (n74_f_Fhat2 x (n74_f_u2 x c)) (Ioi 2) ∧
    ‖∫ s in Ioi (2 : ℝ), n74_f_Fhat2 x (n74_f_u2 x c) s‖ ≤
      C * Real.exp (-7 / (2 * π * ‖x‖)) *
        ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  refine ⟨Real.exp (21 * π + 1 + π + 2 * |c|), by positivity, fun x hx0 h0 h1 hx4 hxc ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set T := 2 * π * ‖x‖ with hT
  have hT0 : 0 < T := by positivity
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  set KM := ‖cexp ((n74_f_V (-n74_f_ws) - (π : ℂ) ^ 2) / (-2 * π * I * x))‖
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hee := n74_f_e_eq hx0
  set C₀ := Real.exp (21 * π + 1 + π + 2 * |c|)
  have hpt : ∀ s ∈ Ioi (2 : ℝ), ‖n74_f_Fhat2 x (n74_f_u2 x c) s‖ ≤
      C₀ * Real.exp (-7 / T) * KM * Real.exp (-(s - 2)) := by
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
    have hP := n77_l9_P_ray_le hxi hx4 h78 harg (w := w) (by rw [hwre]; linarith)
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
    have hψ := n77_l9_psi_le ha hb.le hba hab hρ
    have hexp := n77_l9_ray_exp ha hb.le hab hρ hT0 hxc hψ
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
      _ ≤ Real.exp (21 * π + 1) * KM * Real.exp (π + 2 * |c| + -7 / T + -ρ) := by gcongr
      _ = C₀ * Real.exp (-7 / T) * KM * Real.exp (-ρ) := by
          simp only [C₀, Real.exp_add]; ring
  have hbi : IntegrableOn (fun s ↦ C₀ * Real.exp (-7 / T) * KM * Real.exp (-(s - 2)))
      (Ioi 2) := by
    have : (fun s : ℝ ↦ C₀ * Real.exp (-7 / T) * KM * Real.exp (-(s - 2))) =
        fun s ↦ (C₀ * Real.exp (-7 / T) * KM * Real.exp 2) * Real.exp (-s) := by
      funext s; rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
    rw [this]
    exact (integrableOn_exp_neg_Ioi 2).const_mul _
  have hfm : AEStronglyMeasurable (n74_f_Fhat2 x (n74_f_u2 x c)) (volume.restrict (Ioi 2)) :=
    (n74_f_measurable_Fhat2 hxi _).aestronglyMeasurable
  have hae := (ae_restrict_iff' (μ := volume) measurableSet_Ioi).2 (Eventually.of_forall hpt)
  refine ⟨hbi.mono' hfm hae, (norm_integral_le_of_norm_le hbi hae).trans (le_of_eq ?_)⟩
  have e : ∫ s in Ioi (2 : ℝ), C₀ * Real.exp (-7 / T) * KM * Real.exp (-(s - 2)) =
      C₀ * Real.exp (-7 / T) * KM * (Real.exp 2 * ∫ s in Ioi (2 : ℝ), Real.exp (-s)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    congr 1; funext s
    rw [neg_sub, Real.exp_sub, Real.exp_neg]; ring
  rw [e, integral_exp_neg_Ioi, ← Real.exp_add (2 : ℝ), add_neg_cancel, Real.exp_zero, mul_one]

end MockTheta.N77
