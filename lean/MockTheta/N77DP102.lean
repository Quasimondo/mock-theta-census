module

public import MockTheta.N74MP102
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii) with the constant of the text

Notation of `MockTheta.N74FL1`, `MockTheta.N74MMc`: `φ(r) = Re((V(w* + r) − V(w*))(b + ia))`,
`a = cos ε`, `b = sin ε`. On the left half-line `φ′(r) ≥ a·√3·sinh(|r|/2)/|z|` (Step 4 of
Theorem 122), which gives `φ(r) ≤ −0.385·a·r²` on `[−½, 0]` and slope `≥ 0.38·a` beyond; with
`a ≥ 2/√5` this yields `0.2|r| + φ(r) ≤ 0.0371·a + 0.1·min(r + 1, 0)` (`n77_phiL_left`),
the text's `0.2237|r| − 0.3374·r² ≤ 0.0371` in this form. Hence
`|M_c| ≤ C|t|^{−1/2}exp((−Cl₂ + 0.0371)·cos ε/|t|)` (`n77_Mc_le`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74

lemma n77_exp_quarter : Real.exp (1 / 4) ≤ 1.2841 := by
  have h : Real.exp (1 / 4) ^ 4 ≤ (1.2841 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
    exact (Real.exp_one_lt_d9.le).trans (by norm_num)
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).1 h

lemma n77_sinh_quarter : Real.sinh (1 / 4) ≤ 0.2527 := by
  have h := n77_exp_quarter
  have hp := Real.exp_pos (1 / 4)
  rw [Real.sinh_eq, Real.exp_neg]
  have : (Real.exp (1 / 4))⁻¹ ≥ 1 / 1.2841 := by
    rw [ge_iff_le, one_div]; exact inv_anti₀ hp h
  have h2 : (1 : ℝ) / 1.2841 ≥ 0.7787 := by norm_num
  linarith

/-- `φ′(r) ≥ a·√3·u/|z|`, `u = −sinh(r/2)`, on `r ≤ 0`. -/
lemma n77_dphiL_ge {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    a * (√3 * -Real.sinh (r / 2) / ‖n74_f_z r‖) ≤
      b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im := by
  have h1 := n74_f_re_V1_nonneg r
  have h2 := n74_f_im_V1_le hr
  have hb' : 0 ≤ b * (n74_f_V1 (n74_f_ws + r)).re := mul_nonneg hb h1
  have h3 := mul_le_mul_of_nonneg_left h2 ha
  have e : a * (√3 * -Real.sinh (r / 2) / ‖n74_f_z r‖) =
      -(a * (√3 * Real.sinh (r / 2) / ‖n74_f_z r‖)) := by ring
  rw [e]; linarith

lemma n77_dphiL_near {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) (hr1 : -(1 / 2) ≤ r) :
    0.77 * a * -r ≤ b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im := by
  refine le_trans ?_ (n77_dphiL_ge ha hb hr)
  set u := -Real.sinh (r / 2) with hu
  have hu0 : -r / 2 ≤ u := by
    have := Real.self_le_sinh_iff.2 (show 0 ≤ -(r / 2) by linarith)
    rw [Real.sinh_neg] at this; rw [hu]; linarith
  have hu1 : u ≤ 0.2527 := by
    have : u = Real.sinh (-(r / 2)) := by rw [Real.sinh_neg]
    rw [this]
    exact (Real.sinh_le_sinh.2 (by linarith)).trans n77_sinh_quarter
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hsq : Real.sinh (r / 2) ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hsq] at hz
  have hZ0 : 0 < Z := by linarith
  have hs3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs30 : 0 ≤ √3 := Real.sqrt_nonneg 3
  have key : 0.77 * -r * Z ≤ √3 * u := by
    have hpos : 0 ≤ √3 * u := by have : 0 ≤ u := by linarith
                                 positivity
    have h2 : (0.77 * -r * Z) ^ 2 ≤ (√3 * u) ^ 2 := by
      rw [mul_pow, mul_pow, hz, mul_pow, Real.sq_sqrt (by norm_num)]
      have hr2 : (-r) ^ 2 ≤ 4 * u ^ 2 := by nlinarith
      have hu2 : u ^ 2 ≤ 0.0639 := by nlinarith
      have : (0.77 : ℝ) ^ 2 * (-r) ^ 2 * (1 + 4 * u ^ 2) ≤
          0.77 ^ 2 * (4 * u ^ 2) * (1 + 4 * u ^ 2) := by gcongr
      nlinarith [sq_nonneg u]
    have h0 : 0 ≤ 0.77 * -r * Z := by have : 0 ≤ -r := by linarith
                                      positivity
    exact (pow_le_pow_iff_left₀ h0 hpos two_ne_zero).1 h2
  have : 0.77 * -r ≤ √3 * u / Z := by rw [le_div_iff₀ hZ0]; linarith
  calc 0.77 * a * -r = a * (0.77 * -r) := by ring
    _ ≤ a * (√3 * u / Z) := mul_le_mul_of_nonneg_left this ha

lemma n77_dphiL_far {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr1 : r ≤ -(1 / 2)) :
    0.38 * a ≤ b * (n74_f_V1 (n74_f_ws + r)).re - a * (n74_f_V1 (n74_f_ws + r)).im := by
  refine le_trans ?_ (n77_dphiL_ge ha hb (by linarith))
  set u := -Real.sinh (r / 2) with hu
  have hu0 : 1 / 4 ≤ u := by
    have := Real.self_le_sinh_iff.2 (show 0 ≤ -(r / 2) by linarith)
    rw [Real.sinh_neg] at this; rw [hu]; linarith
  have hz := n74_f_z_norm_sq r
  have hz1 := n74_f_one_le_z_norm r
  set Z := ‖n74_f_z r‖
  have hsq : Real.sinh (r / 2) ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hsq] at hz
  have hZ0 : 0 < Z := by linarith
  have key : 0.38 * Z ≤ √3 * u := by
    have hpos : 0 ≤ √3 * u := by positivity
    have h2 : (0.38 * Z) ^ 2 ≤ (√3 * u) ^ 2 := by
      rw [mul_pow, mul_pow, hz, Real.sq_sqrt (by norm_num)]
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hpos two_ne_zero).1 h2
  have : 0.38 ≤ √3 * u / Z := by rw [le_div_iff₀ hZ0]; linarith
  calc 0.38 * a = a * 0.38 := by ring
    _ ≤ a * (√3 * u / Z) := mul_le_mul_of_nonneg_left this ha

/-- **The left half-line with the factor `e^{|c||r|}`**: for `a ≥ 0.894`, `b ≥ 0`, `r ≤ 0`:
`φ(r) + 0.2·|r| ≤ 0.0371·a + 0.1·min(r + 1, 0)`. -/
theorem n77_phiL_left {a b r : ℝ} (ha : 0.894 ≤ a) (hb : 0 ≤ b) (hr : r ≤ 0) :
    n74_f_phiL a b r + 0.2 * -r ≤ 0.0371 * a + 0.1 * min (r + 1) 0 := by
  have ha0 : 0 ≤ a := by linarith
  have hd := n74_f_hasDerivAt_phiL a b
  have hnear : ∀ q, -(1 / 2) ≤ q → q ≤ 0 → n74_f_phiL a b q ≤ -(0.385 * a * q ^ 2) :=
    fun q hq1 hq0 ↦ by
    have := n74_f_sub_le_of_deriv (p := q) (q := 0) hq0 (φ := fun s ↦ -(0.385 * a * s ^ 2))
      (φ' := fun s ↦ -(0.77 * a * s))
      (fun s _ ↦ by
        convert ((hasDerivAt_pow 2 s).const_mul (0.385 * a)).neg using 1; push_cast; ring)
      (fun s _ ↦ hd s) (fun s hs ↦ by
        have := n77_dphiL_near ha0 hb hs.2.le (by linarith [hs.1]) (r := s)
        linarith)
    rw [n74_f_phiL_zero] at this
    linarith
  rcases le_or_gt (-(1 / 2)) r with h1 | h1
  · have := hnear r h1 hr
    rw [min_eq_right (by linarith)]
    nlinarith [sq_nonneg (0.77 * a * r + 0.2)]
  · have h2 := hnear (-(1 / 2)) le_rfl (by norm_num)
    have := n74_f_sub_le_of_deriv (p := r) (q := -(1 / 2)) h1.le (φ := fun s ↦ 0.38 * a * s)
      (φ' := fun _ ↦ 0.38 * a)
      (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul (0.38 * a))
      (fun s _ ↦ hd s) (fun s hs ↦ n77_dphiL_far ha0 hb hs.2.le)
    rcases le_or_gt (-1) r with h3 | h3
    · rw [min_eq_right (by linarith)]
      nlinarith
    · rw [min_eq_left (by linarith)]
      nlinarith

section Mc

variable {x : ℂ}

lemma n77_fc_le (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ Real.arctan (1 / 2))
    (hx4 : ‖x‖ ≤ 1 / 4)
    {CS : ℝ} (hCS : ∀ r : ℝ, ‖fadInt x (n74_f_ws + r) (1 / 2) +
      Li2c (-cexp (n74_f_ws + r)) / (-2 * π * I * x)‖ ≤ CS * ‖-2 * π * I * x‖)
    (htC : CS * ‖-2 * π * I * x‖ ≤ 1) (hT : ‖-2 * π * I * x‖ ≤ 1 / 66)
    {c : ℝ} (hc : c ≤ 0) (hcT : -c * ‖-2 * π * I * x‖ ≤ 0.2) (s : ℝ) :
    ‖n74_f_fc x c s‖ ≤ (3 * Real.exp 0.6 + Real.exp (21 * π + 4)) *
      ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖ *
      Real.exp (0.0371 * (x.re / ‖x‖) / ‖-2 * π * I * x‖) * Real.exp (-(0.1 * |s|)) := by
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  set M := ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have ha894 : 0.894 ≤ x.re / ‖x‖ := by nlinarith
  have hK1 : 1 ≤ Real.exp (0.0371 * (x.re / ‖x‖) / T) := Real.one_le_exp (by positivity)
  have hE1 := Real.exp_pos (21 * π + 4)
  have hE6 := Real.exp_pos 0.6
  have hL1 := n74_f_L1 hx0 ha hb.le hba hab s
  have hnV := n74_m_norm_exp_V hx0 (n74_f_Vc x s) (n74_f_V n74_f_ws)
  set φ := ((n74_f_Vc x s - n74_f_V n74_f_ws) *
    (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re
  rcases le_or_gt s 0 with hs0 | hs0
  · -- the left half-line
    have hl := n74_m_fc_line hxi hx4 hcone hCS htC c (by linarith : s ≤ 2)
    have hφ : φ + 0.2 * -s ≤ 0.0371 * (x.re / ‖x‖) + 0.1 * min (s + 1) 0 := by
      have h := n77_phiL_left ha894 hb.le hs0
      have e : φ = n74_f_phiL (x.re / ‖x‖) (x.im / ‖x‖) s := by
        simp only [φ, n74_f_phiL, n74_f_t_ratio hx0, n74_f_Vc, (by linarith : s ≤ 2),
          ↓reduceIte]
      rw [e]; exact h
    have hcs : c * s ≤ 0.2 * (-s) / T := by
      rw [le_div_iff₀ hT0]; nlinarith
    have hmin : min (s + 1) 0 ≤ 0 := min_le_right _ _
    have hmin' : min (s + 1) 0 ≤ s + 1 := min_le_left _ _
    have hexp : c * s + φ / T ≤ 0.0371 * (x.re / ‖x‖) / T + (0.1 - 0.1 * |s|) := by
      rw [abs_of_nonpos hs0]
      have h3 : 0.1 * min (s + 1) 0 / T ≤ 0.1 * min (s + 1) 0 := by
        rw [div_le_iff₀ hT0]
        have : T ≤ 1 := by linarith
        nlinarith
      have e1 : (φ + 0.2 * -s) / T = φ / T + 0.2 * (-s) / T := by ring
      have e2 : (φ + 0.2 * -s) / T ≤ (0.0371 * (x.re / ‖x‖) + 0.1 * min (s + 1) 0) / T :=
        div_le_div_of_nonneg_right hφ hT0.le
      have e3 : (0.0371 * (x.re / ‖x‖) + 0.1 * min (s + 1) 0) / T =
          0.0371 * (x.re / ‖x‖) / T + 0.1 * min (s + 1) 0 / T := by ring
      linarith
    calc ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (c * s) * (M * Real.exp (φ / T)) := by rwa [← hnV]
      _ = 3 * M * Real.exp (c * s + φ / T) := by rw [Real.exp_add]; ring
      _ ≤ 3 * M * Real.exp (0.0371 * (x.re / ‖x‖) / T + (0.1 - 0.1 * |s|)) := by gcongr
      _ = 3 * Real.exp 0.1 * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) *
            Real.exp (-(0.1 * |s|)) := by
          have e : Real.exp (0.0371 * (x.re / ‖x‖) / T + (0.1 - 0.1 * |s|)) =
              Real.exp 0.1 * Real.exp (0.0371 * (x.re / ‖x‖) / T) * Real.exp (-(0.1 * |s|)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [e]; ring
      _ ≤ _ := by
          have : 3 * Real.exp 0.1 ≤ 3 * Real.exp 0.6 + Real.exp (21 * π + 4) := by
            have := Real.exp_le_exp.2 (show (0.1 : ℝ) ≤ 0.6 by norm_num); linarith
          gcongr
  rcases le_or_gt s 2 with hs2 | hs2
  · -- the segment `0 < s ≤ 2`
    have hl := n74_m_fc_line hxi hx4 hcone hCS htC c hs2
    have hcs : Real.exp (c * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hφ : φ ≤ 0 := by
      have := le_min (sq_nonneg s) (abs_nonneg s); linarith
    have hφ' : Real.exp (φ / T) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hφ
      hT0.le)
    have h6 : 1 ≤ Real.exp 0.6 * Real.exp (-(0.1 * |s|)) := by
      rw [← Real.exp_add, abs_of_pos hs0]; exact Real.one_le_exp (by linarith)
    calc ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (c * s) * (M * Real.exp (φ / T)) := by rwa [← hnV]
      _ ≤ 3 * 1 * (M * 1) := by gcongr
      _ = 3 * M * 1 * 1 := by ring
      _ ≤ 3 * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) *
            (Real.exp 0.6 * Real.exp (-(0.1 * |s|))) := by gcongr
      _ = 3 * Real.exp 0.6 * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) *
            Real.exp (-(0.1 * |s|)) := by ring
      _ ≤ _ := by gcongr; linarith
  · -- the ray
    have hr := n74_m_fc_ray hxi hx4 h89 harg hc hs2
    have hm : min (s ^ 2) |s| = s := by
      rw [abs_of_pos hs0]; exact min_eq_right (by nlinarith)
    rw [hm] at hL1
    have hexp : s + φ / T ≤ -(0.3 * |s|) := by
      rw [abs_of_pos hs0]
      have : φ / T ≤ -(1 / 22 * s) / T := div_le_div_of_nonneg_right hL1 hT0.le
      have h66 : -(1 / 22 * s) / T ≤ -(3 * s) := by
        rw [div_le_iff₀ hT0]; nlinarith
      linarith
    calc ‖n74_f_fc x c s‖ ≤ Real.exp (21 * π + 4) * Real.exp s * (M * Real.exp (φ / T)) := by
          rwa [← hnV]
      _ = Real.exp (21 * π + 4) * M * Real.exp (s + φ / T) := by rw [Real.exp_add s]; ring
      _ ≤ Real.exp (21 * π + 4) * M * Real.exp (-(0.3 * |s|)) := by gcongr
      _ = Real.exp (21 * π + 4) * M * 1 * Real.exp (-(0.3 * |s|)) := by ring
      _ ≤ Real.exp (21 * π + 4) * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) *
            Real.exp (-(0.1 * |s|)) := by
          gcongr
          norm_num
      _ ≤ _ := by
          have h1 : Real.exp (21 * π + 4) ≤ 3 * Real.exp 0.6 + Real.exp (21 * π + 4) := by
            have := Real.exp_pos 0.6; linarith
          gcongr


theorem n77_Mc_le : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
    ‖cM x c‖ ≤ C / √‖n74_d_t x‖ * Real.exp (0.0371 * (x.re / ‖x‖) / ‖n74_d_t x‖) *
      ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨CS, hCS0, hCS⟩ := n74_f_fad_line
  set K₀ := 3 * Real.exp 0.6 + Real.exp (21 * π + 4)
  have hK₀ : 0 ≤ K₀ := by positivity
  set ρ : ℝ := min (1 / 66) (1 / (CS + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨3 * K₀ * (2 / 0.1) * √(2 * π) / (2 * π), ρ / (2 * π), by positivity, by positivity,
    fun x hx0 h0 h1 hxρ c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  have hTρ : T ≤ ρ := by
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have hT66 : T ≤ 1 / 66 := hTρ.trans (min_le_left _ _)
  have hTCS : T ≤ 1 / (CS + 1) := hTρ.trans (min_le_right _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    rw [htn] at hT66; have := Real.pi_gt_three; nlinarith [norm_nonneg x]
  have htC : CS * T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hTCS; nlinarith
  have hcT' : -c * T ≤ 0.2 := hcT
  have hCSx := hCS x hx0 hx4 harg
  set M := ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖
  -- measurability of the integrand (as in Theorem 122)
  have hfae : AEStronglyMeasurable (n74_f_fc x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_fc
    refine Measurable.ite ?_ ?_ ?_
    · refine measurableSet_Iic.inter (isClosed_eq ?_ continuous_const).measurableSet
      rw [show (fun s : ℝ ↦ fadD x (n74_f_ws + s)) = fun s : ℝ ↦ n74_f_D x (n74_f_ws + s) by
        funext s; rw [n74_f_D_eq hxi]]
      unfold n74_f_D
      exact (z9_differentiable_D hxi).continuous.comp (by fun_prop)
    · refine Measurable.mul ?_ (by fun_prop)
      refine Measurable.cexp (Measurable.div_const ?_ _)
      refine (Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_))
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
        (by fun_prop)
    · exact (n74_f_measurable_Fhat hxi _).const_mul _
  have hpt := n77_fc_le hx0 h0 h1 hx4 hCSx htC hT66 hc hcT'
  obtain ⟨hAi, hA⟩ := n74_m_expabs (k := 0.1) (by norm_num)
  set g := fun s : ℝ ↦ K₀ * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) * Real.exp (-(0.1 * |s|))
  have hgi : Integrable g := hAi.const_mul _
  have hfi : Integrable (n74_f_fc x c) := hgi.mono' hfae (Eventually.of_forall hpt)
  have hint : ‖∫ s, n74_f_fc x c s‖ ≤
      K₀ * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) * (2 / 0.1) := by
    refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    simp only [g]; rw [integral_const_mul, hA]
  -- the prefactor (as in Theorem 122)
  have hcM := n74_f_cM_eq hxi hxr c hfi
  have hmain := n74_f_main_term hxi c
  set Q := cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
    (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / (-2 * π * I * x))
  set q : ℂ := 1 / 48 + c / 2 with hq
  have hqn : ‖-2 * π * I * x * q‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖q‖ ≤ 1 / 48 + -c / 2 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hc]
      norm_num
    calc T * ‖q‖ ≤ T * (1 / 48 + -c / 2) := by gcongr
      _ ≤ 1 := by nlinarith
  have hE1 : ‖cexp (-2 * π * I * x * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 hqn).trans (by linarith [Real.exp_one_lt_d9]))
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hmain, norm_mul]
    have : ‖n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ = n74_d_κ * ‖n74_d_eC x‖ := by
      have h1 : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
    rw [this]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  have hB0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 (z9_b_ne_zero hxi)
  have hbsq : ‖z9_b x‖ ^ 2 = ‖x‖ := n74_f_norm_b_sq hxi
  have hMm : ‖Mm‖ = 2 * π * n74_d_κ * ‖z9_b x‖ * M := by
    simp only [Mm, M, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      (0 : ℝ) ≤ 2 * π * n74_d_κ)]
  have hsqT : √T = √(2 * π) * ‖z9_b x‖ := by
    rw [htn, ← hbsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hB0.le]
  have hQM' : ‖Q‖ * M ≤ 3 * ‖n74_d_eC x‖ / (2 * π * ‖z9_b x‖) := by
    rw [le_div_iff₀ (by positivity)]
    rw [hMm] at hQM
    have : ‖Q‖ * M * (2 * π * ‖z9_b x‖) * n74_d_κ ≤ 3 * ‖n74_d_eC x‖ * n74_d_κ := by
      nlinarith
    exact le_of_mul_le_mul_right this hκ
  rw [hcM, norm_mul]
  have hE := norm_nonneg (n74_d_eC x)
  have hexp := Real.exp_pos (0.0371 * (x.re / ‖x‖) / T)
  calc ‖Q‖ * ‖∫ s, n74_f_fc x c s‖
        ≤ ‖Q‖ * (K₀ * M * Real.exp (0.0371 * (x.re / ‖x‖) / T) * (2 / 0.1)) := by
        gcongr
    _ = (‖Q‖ * M) * (K₀ * Real.exp (0.0371 * (x.re / ‖x‖) / T) * (2 / 0.1)) := by ring
    _ ≤ 3 * ‖n74_d_eC x‖ / (2 * π * ‖z9_b x‖) *
          (K₀ * Real.exp (0.0371 * (x.re / ‖x‖) / T) * (2 / 0.1)) := by
        gcongr
    _ = 3 * K₀ * (2 / 0.1) * √(2 * π) / (2 * π) / √T * Real.exp (0.0371 * (x.re / ‖x‖) / T) *
          ‖n74_d_eC x‖ := by
        rw [hsqT]
        have : 0 < √(2 * π) := by positivity
        field_simp
    _ = _ := by rw [n74_d_t]


end Mc

/-- **v121 Lemma P102 (ii).** Let `0 < arg x ≤ arctan ½` and `c` real with
`−0.2/|t| ≤ c ≤ 0`. Then `|N_c| ≤ C·exp(Cl₂·cos ε/|t|)` and
`|M_c| ≤ C·|t|^{−1/2}·exp((−Cl₂ + 0.0371)·cos ε/|t|)`, with `C` independent of `c` and `x`
(`|x|` small). On a sector `ε₁ ≤ arg x ≤ arctan ½` (in particular on a fixed ray),
`|A_c| + |B_c| ≤ C·exp(Cl₂·cos ε/|t|)` for these `c`, and `|a_{−r−1}| ≤ C·exp(Cl₂·cos ε/|t|)`
for `0 ≤ r ≤ 0.4/|t|`.

Scope: `t = −2πix`, `ε = arg x`, `p = −e^{πix}`; the blocks as in v118–v120 (`cA`, `cB`, `cM`,
`n74_d_N`); the contour estimates of Theorems 122, 123 are proved (`MockTheta.N74MMc`,
`MockTheta.N74MT1`, `MockTheta.N74MT23`), not assumed. Supersedes `n74_m_P102_ii` (constant
`0.04` in place of `0.0371·cos ε`).

[formalises: v121 Lemma P102 (ii)] -/
theorem n77_P102_ii :
    (∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
      ‖n74_d_N x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖) ∧
      ‖cM x c‖ ≤ C / √‖n74_d_t x‖ *
        Real.exp ((-Cl2 (π / 3) + 0.0371) * Real.cos (arg x) / ‖n74_d_t x‖)) ∧
    (∀ ε₁ : ℝ, 0 < ε₁ → ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → ε₁ ≤ arg x →
      arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ →
      (∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
        ‖cA x c‖ + ‖cB x c‖ ≤ C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖)) ∧
      ∀ r : ℕ, (r : ℝ) * ‖n74_d_t x‖ ≤ 0.4 →
        ‖n74_d_a (n74_d_p x) (-(r : ℤ) - 1)‖ ≤
          C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / ‖n74_d_t x‖)) := by
  obtain ⟨⟨CN, ρN, hCN, hρN, hN⟩, hrest⟩ := n74_m_P102_ii
  refine ⟨?_, hrest⟩
  obtain ⟨CM, ρM, hCM, hρM, hM⟩ := n77_Mc_le
  refine ⟨max CM CN, min ρM ρN, le_max_of_le_left hCM, lt_min hρM hρN,
    fun x hx0 h0 h1 hxρ c hc hcT ↦ ⟨?_, ?_⟩⟩
  · refine ((hN x hx0 h0 h1 (hxρ.trans (min_le_right _ _)) c hc hcT).1).trans ?_
    gcongr; exact le_max_right _ _
  · refine (hM x hx0 h0 h1 (hxρ.trans (min_le_left _ _)) c hc hcT).trans ?_
    have hcos : Real.cos (arg x) = x.re / ‖x‖ := Complex.cos_arg hx0
    have he : Real.exp (0.0371 * (x.re / ‖x‖) / ‖n74_d_t x‖) * ‖n74_d_eC x‖ =
        Real.exp ((-Cl2 (π / 3) + 0.0371) * Real.cos (arg x) / ‖n74_d_t x‖) := by
      rw [n74_d_eC_norm hx0, ← n74_d_t_norm, ← Real.exp_add, hcos]; congr 1; ring
    rw [mul_assoc, he]
    have : 0 ≤ Real.exp ((-Cl2 (π / 3) + 0.0371) * Real.cos (arg x) / ‖n74_d_t x‖) :=
      (Real.exp_pos _).le
    gcongr
    exact le_max_left _ _

end MockTheta.N77
