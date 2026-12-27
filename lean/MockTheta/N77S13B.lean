module

public import MockTheta.N77S13A
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3): the six pieces of `M_c` and `N_c` for `c ≤ 0`

Notation of `MockTheta.N77S13A`; `ρ = |t| = 2π|x|`, `ε = arg x`,
`E_v = E_ε(V(v₋)) = (π²/12)sin ε + Cl₂(π/3)cos ε`. For `c ≤ 0` the integrands of
`n77_s12_M_rep` (`M_c` on `Γ = Γ₋ ∪ Γ₊`) and of `n77_s12_deform` (`N_c` on `L″ ∪ Λ_L ∪ Λ_R`)
are bounded piece by piece:

* `n77_s13_J1`: `Γ₋` (and the horizontal part of `L″`), given an exponent bound
  `E_ε(V(w₊ − y)) + c(−y)ρ ≤ H − κ max(0, y − L)`;
* `n77_s13_J2`: `Γ₊` (Lemma P389 (1a), (1b));
* `n77_s13_J3`: the imaginary axis `[−iπ, 2πi/3]` of `L″`, Gaussian at `v₋` (Lemma P389 (2a));
* `n77_s13_J4`, `n77_s13_J5`: the two pieces of `Λ_L` (Lemma P389 (2b));
* `n77_s13_J6`: `Λ_R` (Lemma P389 (2c)).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

lemma n77_s13_div_aux {E d H ρ : ℝ} (hρ : 0 < ρ) (h : E + d * ρ ≤ H) : E / ρ + d ≤ H / ρ := by
  rw [div_add' _ _ _ hρ.ne', div_le_div_iff_of_pos_right hρ]; exact h

lemma n77_s13_rho_pos (hx0 : x ≠ 0) : 0 < 2 * π * ‖x‖ := by
  have := norm_pos_iff.2 hx0; positivity

/-- **`Γ₋`**: `‖∫₀^∞ E₀(w₊ − y) dy‖ ≤ K e^{H/ρ}(L + ρ/κ)`, `K = e^{(10κ₀+1)π}`. -/
lemma n77_s13_J1 {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ εm)
    (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) {H κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hexp : ∀ y : ℝ, 0 < y → n77_s11_E (arg x) (n74_f_V (-(y : ℂ) + n74_f_ws)) +
      c * (-y) * (2 * π * ‖x‖) ≤ H - κ * max 0 (y - L)) :
    ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ ≤
      Real.exp ((10 * n77_p9_kap εm + 1) * π) * Real.exp (H / (2 * π * ‖x‖)) *
        (L + 2 * π * ‖x‖ / κ) := by
  have hρ := n77_s13_rho_pos hx0
  refine n77_s13_int_Ioi hρ hκ hL fun y hy ↦ ?_
  have hv : n74_f_ws - (y : ℂ) = -(y : ℂ) + n74_f_ws := by ring
  rw [hv]
  have hre : (-(y : ℂ) + n74_f_ws).re = -y := by simp [n74_f_ws]
  have him : (-(y : ℂ) + n74_f_ws).im = 2 * π / 3 := by simp [n74_f_ws]
  have hP := n77_s13_P_strip hεm hx0 h0 h1 hx (v := -(y : ℂ) + n74_f_ws)
    (by rw [hre]; linarith)
    (by rw [him, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
    (n77_s13_ne_one (Or.inl (by rw [hre]; linarith)))
  refine (n77_s13_E0_le hx0 c _ hP).trans ?_
  gcongr
  rw [hre]
  exact n77_s13_div_aux hρ (hexp y hy)

/-- **`Γ₊`**: with `|Φ_b(w₊ + se₄)| ≤ Ce^{Cs}|exp(V₊-type/t)|` and `Cρ ≤ 1/100`,
`‖∫₀^∞ E₀(w₊ + se₄) ds‖ ≤ Ce^C e^{E_ε(V(w₊))/ρ}(1 + 100ρ)`. -/
lemma n77_s13_J2 (hx0 : x ≠ 0) (h20 : π / 9 ≤ arg x) (h90 : arg x ≤ π / 2) {c : ℝ}
    (hc : c ≤ 0) {C : ℝ} (hC : 0 ≤ C) (hρC : C * (2 * π * ‖x‖) ≤ 1 / 100)
    (hP : ∀ s : ℝ, 0 ≤ s → ‖n74_f_P x (n74_f_ws + s * n77_s12_e4)‖ ≤ C * Real.exp (C * s) *
      ‖cexp (((n74_f_ws + s * n77_s12_e4) ^ 2 / 2 + (π : ℂ) ^ 2 / 6 +
        Li2c (-cexp (-(n74_f_ws + s * n77_s12_e4)))) / (-2 * π * I * x))‖) :
    ‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ ≤
      C * Real.exp C * Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / (2 * π * ‖x‖)) *
        (1 + 2 * π * ‖x‖ / (1 / 100)) := by
  have hρ := n77_s13_rho_pos hx0
  refine n77_s13_int_Ioi hρ (by norm_num) zero_le_one fun s hs ↦ ?_
  set w := n74_f_ws + s * n77_s12_e4
  have hre : w.re = s * (√2 / 2) := by
    simp only [w, n77_s12_e4_eq]; simp [n74_f_ws]
  have hreN : 0 ≤ w.re := by rw [hre]; positivity
  refine (n77_s13_E0_le_p hx0 c w (hP s hs.le)).trans ?_
  have h1a := n77_s11_P389_1a.1 (arg x) h20 h90 s hs.le w rfl
  set H := n77_s11_E (arg x) (n74_f_V n74_f_ws)
  have hcw : c * w.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hreN
  rw [mul_assoc C, ← Real.exp_add, mul_assoc C, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  -- exponent arithmetic
  set ρ := 2 * π * ‖x‖
  have key : C * s * ρ + n77_s11_E (arg x) (n74_f_Vp w) ≤
      C * ρ + (H - 1 / 100 * max 0 (s - 1)) := by
    rcases le_total s 1 with h | h
    · rw [max_eq_left (by linarith)]
      have : 0 ≤ min (s ^ 2) s := le_min (by positivity) hs.le
      have h2 : C * s * ρ ≤ C * ρ := by
        have := mul_le_mul_of_nonneg_left h (mul_nonneg hC hρ.le); nlinarith
      linarith
    · rw [max_eq_right (by linarith)]
      have hm : min (s ^ 2) s = s := min_eq_right (by nlinarith)
      rw [hm] at h1a
      have := mul_le_mul_of_nonneg_right hρC (show 0 ≤ s - 1 by linarith)
      nlinarith
  have e1 : C * s + (n77_s11_E (arg x) (n74_f_Vp w) / ρ + c * w.re) ≤
      C + (H - 1 / 100 * max 0 (s - 1)) / ρ := by
    have : n77_s11_E (arg x) (n74_f_Vp w) / ρ ≤
        (H - 1 / 100 * max 0 (s - 1)) / ρ - C * s + C := by
      rw [div_le_iff₀ hρ]
      have e : ((H - 1 / 100 * max 0 (s - 1)) / ρ - C * s + C) * ρ =
          H - 1 / 100 * max 0 (s - 1) - C * s * ρ + C * ρ := by field_simp
      rw [e]; linarith
    linarith
  linarith

/-- **The imaginary axis** of `L″`: `‖∫_{−π}^{2π/3} E₀(iy) dy‖ ≤ K e^{E_v/ρ}√(πρ/(cos ε/150))`. -/
lemma n77_s13_J3 {εm : ℝ} (hεm : εm < π / 2) (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ εm)
    (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) (c : ℝ) (hcos : 0 < Real.cos (arg x)) :
    ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ ≤
      Real.exp ((10 * n77_p9_kap εm + 1) * π) *
        Real.exp (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) / (2 * π * ‖x‖)) *
          √(π * (2 * π * ‖x‖) / (Real.cos (arg x) / 150)) := by
  have hρ := n77_s13_rho_pos hx0
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_d2
  refine n77_s13_int_gauss (f := fun y : ℝ ↦ n77_s12_E0 x c ((0 : ℝ) + y * I))
    (m := -(2 * π / 3)) (by linarith) hρ (by positivity)
    (by positivity) (Eventually.of_forall fun y hy ↦ ?_)
  have hv : ((0 : ℝ) : ℂ) + y * I = (y : ℂ) * I := by simp
  rw [hv]
  have hre : ((y : ℂ) * I).re = 0 := by simp
  have him : ((y : ℂ) * I).im = y := by simp
  have hy1 : |y| < π := abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩
  have hP := n77_s13_P_strip hεm hx0 h0 h1 hx (v := (y : ℂ) * I) hre.le
    (by rw [him]; exact hy1.le) (n77_s13_ne_one (Or.inr (by rw [him]; exact hy1)))
  refine (n77_s13_E0_le hx0 c _ hP).trans ?_
  gcongr
  rw [hre, mul_zero, add_zero]
  apply div_le_div_of_nonneg_right _ hρ.le
  have h2a := (n77_s11_P389_2a (arg x) h0.le (by linarith)).1 y hy.1.le hy.2
  set u := y + 2 * π / 3
  have hu : |u| ≤ 6 :=
    abs_le.2 ⟨by simp only [u]; linarith [hy.1], by simp only [u]; linarith [hy.2]⟩
  have hmin : u ^ 2 / 6 ≤ min (|u| ^ 2) |u| := by
    rw [sq_abs]
    refine le_min (by nlinarith [sq_nonneg u]) ?_
    have : u ^ 2 = |u| * |u| := by rw [← sq_abs]; ring
    rw [this]; nlinarith [abs_nonneg u]
  have e : (y - -(2 * π / 3)) ^ 2 = u ^ 2 := by simp only [u]; ring
  rw [e]
  have : 0.04 * Real.cos (arg x) * (u ^ 2 / 6) ≤ 0.04 * Real.cos (arg x) * min (|u| ^ 2) |u| :=
    mul_le_mul_of_nonneg_left hmin (by positivity)
  nlinarith

/-- **Piece 1 of `Λ_L`**: `‖∫_{−2π}^{−π} E₀ξ²/(1 + ξ²)(iy) dy‖ ≤ 2Cπ e^{(E_v − Cl₂cos ε)/ρ}`. -/
lemma n77_s13_J4 (hx0 : x ≠ 0) (h25 : 5 * π / 36 ≤ arg x) (h90 : arg x ≤ π / 2) (c : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
      ‖n74_f_P x v‖ ≤ C * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖)
    (hE : ∀ s : ℝ, 0 ≤ s → s ≤ π → ∀ v : ℂ, v = -(((π + s : ℝ) : ℂ) * I) →
      n77_s11_E (arg x) (n74_f_V v) +
          ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ =
        π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) -
          Cl2 s * Real.cos (arg x) ∧
      π ^ 2 / 12 * Real.sin (arg x) - π * s * Real.sin (arg x) - Cl2 s * Real.cos (arg x) ≤
        n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - Cl2 (π / 3) * Real.cos (arg x) -
          π * s * Real.sin (arg x)) :
    ‖∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
      (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I)))‖ ≤
      2 * C * Real.exp ((n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
        Cl2 (π / 3) * Real.cos (arg x)) / (2 * π * ‖x‖)) * π := by
  have hρ := n77_s13_rho_pos hx0
  have hpi := Real.pi_pos
  have hsin : 0 ≤ Real.sin (arg x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hlen : |-π - -(2 * π)| = π := by rw [abs_of_pos (by linarith)]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (C := 2 * C * Real.exp ((n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
      Cl2 (π / 3) * Real.cos (arg x)) / (2 * π * ‖x‖))) ?_).trans (le_of_eq (by rw [hlen]))
  filter_upwards [Measure.ae_ne volume (-π)] with y hyne hy
  rw [uIoc_of_le (by linarith)] at hy
  have hy2 : y < -π := lt_of_le_of_ne hy.2 hyne
  set v : ℂ := ((0 : ℝ) : ℂ) + y * I with hv
  have hre : v.re = 0 := by simp [v]
  have him : v.im = y := by simp [v]
  have hne : -cexp v ≠ 1 := by
    have h := n77_s13_ne_one (v := v + 2 * π * I) (Or.inr (by
      simp only [add_im, him, mul_im, ofReal_re, ofReal_im, I_re, I_im]
      rw [abs_lt]; constructor <;> norm_num <;> linarith [hy.1]))
    rwa [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at h
  have hz : ‖-cexp v‖ ≤ 1 := by rw [norm_neg, Complex.norm_exp, hre, Real.exp_zero]
  have hP1 := hP v hre.le (by rw [him]; linarith [hy.1]) (by rw [him]; exact hy2.le)
  rw [← Li2c_eq_Li2 hz hne] at hP1
  have hE0 := n77_s13_E0_le hx0 c v hP1
  rw [hre, mul_zero, add_zero] at hE0
  have hξ := n77_s12_xi_ax hx0 h25 h90 (y := y) hy.2
  have hξ0 : 0 < ‖n77_s12_xi x v‖ := by
    rw [n77_s12_xi]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  -- the height
  obtain ⟨hid, hle⟩ := hE (-π - y) (by linarith) (by linarith [hy.1]) v (by
    rw [hv]; push_cast; ring)
  rw [n77_s13_norm_t] at hid
  have hξe : ‖n77_s12_xi x v‖ = Real.exp (Real.log ‖n77_s12_xi x v‖) := (Real.exp_log hξ0).symm
  rw [norm_mul, norm_div]
  calc ‖n77_s12_E0 x c v‖ * (‖n77_s12_xi x v‖ / ‖1 + n77_s12_xi x v‖)
      ≤ (C * Real.exp (n77_s11_E (arg x) (n74_f_V v) / (2 * π * ‖x‖))) *
          (2 * ‖n77_s12_xi x v‖) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = 2 * C * Real.exp ((n77_s11_E (arg x) (n74_f_V v) +
          2 * π * ‖x‖ * Real.log ‖n77_s12_xi x v‖) / (2 * π * ‖x‖)) := by
        rw [hξe, Real.exp_log hξ0, add_div, Real.exp_add, mul_div_cancel_left₀ _ hρ.ne',
          Real.exp_log hξ0]; ring
    _ ≤ _ := by
        gcongr
        rw [n77_s12_xi] at *
        have : 0 ≤ π * (-π - y) * Real.sin (arg x) := by
          have : 0 ≤ -π - y := by linarith
          positivity
        linarith

/-- **Piece 2 of `Λ_L`**: `‖∫_{−∞}^0 E₀ξ²/(1 + ξ²)(s − 2πi) ds‖ ≤ 2C e^{H/ρ}(L + ρ/κ)`, given
`(−πy cos ε − (11π²/12)sin ε − (y²/4)sin ε) + c(−y)ρ ≤ H − κ max(0, y − L)`. -/
lemma n77_s13_J5 (hx0 : x ≠ 0) (h25 : 5 * π / 36 ≤ arg x) (h90 : arg x ≤ π / 2)
    (hx4 : ‖x‖ ≤ 1 / 4) (c : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
      ‖n74_f_P x v‖ ≤ C * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖)
    (hE : ∀ r : ℝ, 0 ≤ r → ∀ v : ℂ, v = -(r : ℂ) - 2 * π * I →
      n77_s11_E (arg x) (n74_f_V v) +
          ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
        -(π * r * Real.cos (arg x)) - 11 * π ^ 2 / 12 * Real.sin (arg x) -
          r ^ 2 / 4 * Real.sin (arg x))
    {H κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    (hexp : ∀ y : ℝ, 0 < y → (-(π * y * Real.cos (arg x)) - 11 * π ^ 2 / 12 * Real.sin (arg x) -
      y ^ 2 / 4 * Real.sin (arg x)) + c * (-y) * (2 * π * ‖x‖) ≤ H - κ * max 0 (y - L)) :
    ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
      (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
        (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ ≤
      2 * C * Real.exp (H / (2 * π * ‖x‖)) * (L + 2 * π * ‖x‖ / κ) := by
  have hρ := n77_s13_rho_pos hx0
  have hpi := Real.pi_pos
  refine n77_s13_int_Iic hρ hκ hL fun y hy ↦ ?_
  set v : ℂ := ((-y : ℝ) : ℂ) + ((-(2 * π) : ℝ) : ℂ) * I with hv
  have hre : v.re = -y := by simp [v]
  have him : v.im = -(2 * π) := by simp [v]
  have hne : -cexp v ≠ 1 := n77_s13_ne_one (Or.inl (by rw [hre]; linarith))
  have hz : ‖-cexp v‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp, hre]; exact Real.exp_le_one_iff.2 (by linarith)
  have hP1 := hP v (by rw [hre]; linarith) (by rw [him]) (by rw [him]; linarith)
  rw [← Li2c_eq_Li2 hz hne] at hP1
  have hE0 := n77_s13_E0_le hx0 c v hP1
  rw [hre] at hE0
  have hξ := n77_s12_xi_bot hx0 h25 h90 hx4 (s := -y) (by linarith)
  have hξ0 : 0 < ‖n77_s12_xi x v‖ := by
    rw [n77_s12_xi]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  have hEv := hE y hy.le v (by rw [hv]; push_cast; ring)
  rw [n77_s13_norm_t] at hEv
  have hξe : ‖n77_s12_xi x v‖ = Real.exp (Real.log ‖n77_s12_xi x v‖) := (Real.exp_log hξ0).symm
  rw [norm_mul, norm_div]
  calc ‖n77_s12_E0 x c v‖ * (‖n77_s12_xi x v‖ / ‖1 + n77_s12_xi x v‖)
      ≤ (C * Real.exp (n77_s11_E (arg x) (n74_f_V v) / (2 * π * ‖x‖) + c * -y)) *
          (2 * ‖n77_s12_xi x v‖) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]; nlinarith
    _ = 2 * C * Real.exp ((n77_s11_E (arg x) (n74_f_V v) +
          2 * π * ‖x‖ * Real.log ‖n77_s12_xi x v‖) / (2 * π * ‖x‖) + c * -y) := by
        rw [hξe, Real.exp_log hξ0, add_div, Real.exp_add, Real.exp_add, Real.exp_add,
          mul_div_cancel_left₀ _ hρ.ne', Real.exp_log hξ0]; ring
    _ ≤ _ := by
        gcongr
        apply n77_s13_div_aux hρ
        rw [n77_s12_xi] at *
        have := hexp y hy
        linarith

/-- **`Λ_R`**: `‖T₃‖ ≤ (C/0.79)e^{H/ρ}·ρ/(c₁/2)` with `H = E_v − 0.13Cl₂cos ε`, for `c ≤ 0`
and `Cρ ≤ c₁/2`. -/
lemma n77_s13_J6 (hx0 : x ≠ 0) {c : ℝ} (hc : c ≤ 0) {C c₁ : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hρC : C * (2 * π * ‖x‖) ≤ c₁ / 2)
    (h : ∀ s : ℝ, 0 ≤ s → ∀ v : ℂ, v = -(π * I) + s * cexp ((π / 4 : ℝ) * I) →
      0.79 * ‖cexp ((v + π * I) / x)‖ ≤ ‖1 + cexp ((v + π * I) / x)‖ ∧
      ‖n74_f_P x v‖ ≤ C * Real.exp (C * s) *
        ‖cexp ((v ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-v))) / (-2 * π * I * x))‖ ∧
      n77_s11_E (arg x) (n74_f_Vp v) -
          ‖-2 * π * I * x‖ * Real.log ‖cexp ((v + π * I) / x)‖ ≤
        n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Cl2 (π / 3) * Real.cos (arg x) -
          c₁ * s) :
    ‖n77_s12_T3 x c‖ ≤ C / 0.79 * Real.exp ((n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
      0.13 * Cl2 (π / 3) * Real.cos (arg x)) / (2 * π * ‖x‖)) *
        (0 + 2 * π * ‖x‖ / (c₁ / 2)) := by
  have hρ := n77_s13_rho_pos hx0
  rw [n77_s12_T3, norm_mul, n77_s12_norm_e4, one_mul]
  refine n77_s13_int_Ioi hρ (by positivity) le_rfl fun s hs ↦ ?_
  set v := -(π * I) + s * n77_s12_e4 with hv
  obtain ⟨hξ, hP, hE⟩ := h s hs.le v rfl
  rw [n77_s13_norm_t] at hE
  have hre : v.re = s * (√2 / 2) := by simp [v, n77_s12_e4_eq]
  have hcw : c * v.re ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by rw [hre]; positivity)
  have hE0 := n77_s13_E0_le_p hx0 c v hP
  have hξ0 : 0 < ‖n77_s12_xi x v‖ := by
    rw [n77_s12_xi]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  rw [← n77_s12_xi] at hξ hE
  have hξe : ‖n77_s12_xi x v‖ = Real.exp (Real.log ‖n77_s12_xi x v‖) := (Real.exp_log hξ0).symm
  rw [norm_div]
  calc ‖n77_s12_E0 x c v‖ / ‖1 + n77_s12_xi x v‖
      ≤ (C * Real.exp (C * s) * Real.exp (n77_s11_E (arg x) (n74_f_Vp v) / (2 * π * ‖x‖) +
          c * v.re)) / (0.79 * ‖n77_s12_xi x v‖) := by
        gcongr
    _ = C / 0.79 * Real.exp (C * s + (n77_s11_E (arg x) (n74_f_Vp v) / (2 * π * ‖x‖) +
          c * v.re) - Real.log ‖n77_s12_xi x v‖) := by
        simp only [Real.exp_sub, Real.exp_add, Real.exp_log hξ0]; ring
    _ ≤ _ := by
        gcongr
        set ρ := 2 * π * ‖x‖
        have hm : max 0 (s - 0) = s := by rw [sub_zero, max_eq_right hs.le]
        rw [hm]
        have : n77_s11_E (arg x) (n74_f_Vp v) / ρ - Real.log ‖n77_s12_xi x v‖ ≤
            (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Cl2 (π / 3) * Real.cos (arg x) -
              c₁ * s) / ρ := by
          rw [le_div_iff₀ hρ, sub_mul, div_mul_cancel₀ _ hρ.ne']; linarith
        have h2 : C * s ≤ c₁ / 2 * s / ρ := by
          rw [le_div_iff₀ hρ]; nlinarith
        have e : (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
            0.13 * Cl2 (π / 3) * Real.cos (arg x) - c₁ / 2 * s) / ρ =
            (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
              0.13 * Cl2 (π / 3) * Real.cos (arg x) - c₁ * s) / ρ + c₁ / 2 * s / ρ := by
          field_simp; ring
        rw [e]; linarith

end MockTheta.N77
