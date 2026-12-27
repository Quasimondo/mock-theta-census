module

public import MockTheta.N77S14A
public import MockTheta.N77S10P389
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3a) on `0 < ε ≤ 45°` and the whole of Lemma P389

Notation of `MockTheta.N77S14A`.

* `n77_s14_master`: for `0 < ε = arg x ≤ 45°`, `0 < |x| ≤ r₀`, `c ≤ 0` and exponent bounds
  `E_ε(V(w₊ − y)) + c(−y)ρ ≤ H₁ − κ₁ max(0, y − L₁)` (on `Γ₋` and the horizontal part of `L″`) and
  `sin ε(π² − y²)/4 − (3π/2)y cos ε + c(−y)ρ ≤ H₂ − κ₂ max(0, y − L₂)` (on `Im v = −π`):
  `|M_c| + |N_c| ≤ Bρ^{−1/2}e^{−(π²/12)sin ε/ρ}(e^{H₁/ρ}(L₁ + ρ/κ₁) + e^{H₂/ρ}(L₂ + ρ/κ₂)
  + e^{(E_v − 0.13 cos ε)/ρ} + ρ^{1/2}e^{E_v/ρ})`, from `n77_s12_M_rep`, `n77_s14_deform` and the
  pieces `n77_s13_J1`, `n77_s14_J2`, `n77_s13_J3`, `n77_s14_J4`, `n77_s13_J6`;
* `n77_s14_P389_3a_small`: (3a) on `0 < ε ≤ 25°`: on `Γ₋`, `a/2 ≤ (π/3)cos ε − 0.05` (as
  `ε ≤ 25° < 30°`), on `Im v = −π`, `(π²/6)sin ε + 0.15 ≤ Cl₂(π/3)cos ε` and
  `(3π/2)cos ε − a/2 ≥ 1`;
* `n77_s14_P389_3a` (tagged): (3a) whole, with `n77_s13_P389_3a` on `[25°, 45°]`;
* `n77_s14_P389` (tagged): Lemma P389 whole.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

set_option maxHeartbeats 1000000 in
-- one long proof assembling five pieces
/-- **The master bound for `0 < ε ≤ 45°`** (see the module docstring). -/
theorem n77_s14_master :
    ∃ B r₀ : ℝ, 0 < B ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ π / 4 →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, c ≤ 0 → ∀ H₁ κ₁ L₁ H₂ κ₂ L₂ : ℝ, 0 < κ₁ → 0 ≤ L₁ → 0 < κ₂ →
      0 ≤ L₂ →
      (∀ y : ℝ, 0 < y → n77_s11_E (arg x) (n74_f_V (-(y : ℂ) + n74_f_ws)) +
        c * (-y) * (2 * π * ‖x‖) ≤ H₁ - κ₁ * max 0 (y - L₁)) →
      (∀ y : ℝ, 0 < y → (Real.sin (arg x) * ((π ^ 2 - y ^ 2) / 4) -
        3 * π / 2 * y * Real.cos (arg x)) + c * (-y) * (2 * π * ‖x‖) ≤
          H₂ - κ₂ * max 0 (y - L₂)) →
      ‖cM x c‖ + ‖n74_d_N x c‖ ≤ B / √(2 * π * ‖x‖) *
        Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / (2 * π * ‖x‖)) *
        (Real.exp (H₁ / (2 * π * ‖x‖)) * (L₁ + 2 * π * ‖x‖ / κ₁) +
          Real.exp (H₂ / (2 * π * ‖x‖)) * (L₂ + 2 * π * ‖x‖ / κ₂) +
          Real.exp ((n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos (arg x)) /
            (2 * π * ‖x‖)) +
          √(2 * π * ‖x‖) * Real.exp (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) /
            (2 * π * ‖x‖))) := by
  have hpi := Real.pi_pos
  set εm := π / 4 with hεmdef
  have hεm0 : 0 < εm := by positivity
  have hεm : εm < π / 2 := by linarith
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  obtain ⟨C1, r1, hr1, h1b⟩ := n77_s11_P389_1b hεm0 hεm
  obtain ⟨C6, r6, c₁, hr6, hc₁, h2c⟩ := n77_s11_P389_2c hεm0 hεm
  set K := Real.exp ((10 * n77_p9_kap εm + 1) * π) with hK
  set A1 := |C1|
  set A6 := |C6|
  set B₀ := 2 * K + 62 * (A1 * Real.exp (2 * A1)) + A6 / 0.79 * (2 / c₁) +
    K * √(150 * π / Real.cos εm) with hB₀
  set r₀ := min (min (min (1 / 4) (Real.cos εm / 2)) r1)
    (min r6 (min (1 / (2 * π)) (min (1 / (60 * (2 * π) * (A1 + 1)))
      (c₁ / (2 * (2 * π) * (A6 + 1)))))) with hr₀
  have hK0 : 0 < K := Real.exp_pos _
  have hB₀pos : 0 < B₀ := by positivity
  refine ⟨Real.exp (1 / 48) * B₀, r₀, by positivity, by positivity, ?_⟩
  intro x hx0 h0 h45 hxr₀ c hc H₁ κ₁ L₁ H₂ κ₂ L₂ hκ₁ hL₁ hκ₂ hL₂ hexp1 hexp2
  have h1 : arg x ≤ εm := h45
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) :=
    hxr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx1 : ‖x‖ ≤ r1 := hxr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx6 : ‖x‖ ≤ r6 := hxr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxa : ‖x‖ ≤ 1 / (2 * π) := hxr₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hxb : ‖x‖ ≤ 1 / (60 * (2 * π) * (A1 + 1)) := hxr₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hxc : ‖x‖ ≤ c₁ / (2 * (2 * π) * (A6 + 1)) := hxr₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hxi, hxre, -, -⟩ := n77_s11_sec hεm hx0 h0 h1 hxs
  set ρ := 2 * π * ‖x‖ with hρdef
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]; rw [le_div_iff₀ (by positivity)] at hxa; linarith
  have hA1ρ : A1 * ρ ≤ 1 / 60 := by
    rw [le_div_iff₀ (by positivity)] at hxb
    have : A1 * ρ ≤ (A1 + 1) * ρ := by nlinarith
    nlinarith
  have hA6ρ : A6 * ρ ≤ c₁ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hxc
    have : A6 * ρ ≤ (A6 + 1) * ρ := by nlinarith
    nlinarith
  have hcos : 0 < Real.cos (arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosm : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  set Ev := n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) with hEv
  set X₁ := Real.exp (H₁ / ρ) * (L₁ + ρ / κ₁)
  set X₂ := Real.exp (H₂ / ρ) * (L₂ + ρ / κ₂)
  set X₃ := Real.exp ((Ev - 0.13 * Real.cos (arg x)) / ρ)
  set X₄ := √ρ * Real.exp (Ev / ρ)
  have hX₁ : 0 ≤ X₁ := by positivity
  have hX₂ : 0 ≤ X₂ := by positivity
  have hX₃ : 0 ≤ X₃ := by positivity
  have hX₄ : 0 ≤ X₄ := by positivity
  -- the pieces
  obtain ⟨-, h1b2⟩ := h1b x hx0 h0 h1 hx1
  have hJ1 := n77_s13_J1 hεm hx0 h0 h1 hxs c hκ₁ hL₁ hexp1
  have hJ2 := n77_s14_J2 hx0 h0.le h45 hc (abs_nonneg C1) hA1ρ (fun s hs ↦
    (h1b2 s hs _ rfl).trans (mul_le_mul_of_nonneg_right (n77_s13_abs_aux C1 s hs)
      (norm_nonneg _)))
  have hJ3 := n77_s13_J3 hεm hx0 h0 h1 hxs c hcos
  have hJ4 := n77_s14_J4 hεm hx0 h0 h1 h45 hxs c hκ₂ hL₂ hexp2
  have hJ6 := n77_s13_J6 hx0 hc (abs_nonneg C6) hc₁ hA6ρ (fun s hs v hv ↦ by
    obtain ⟨a, b, d⟩ := h2c x hx0 h0 h1 hx6 s hs v hv
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (n77_s13_abs_aux C6 s hs) (norm_nonneg _)), d⟩)
  -- the pieces in terms of `X`
  have hEws : n77_s11_E (arg x) (n74_f_V n74_f_ws) ≤ Ev - 0.13 * Real.cos (arg x) :=
    n77_s13_Ews_le hcos.le
  have hJ2' : ‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ ≤
      62 * (A1 * Real.exp (2 * A1)) * X₃ := by
    refine hJ2.trans ?_
    have e1 : Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / ρ) ≤ X₃ :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hEws hρ.le)
    have e2 : 2 + ρ / (1 / 60) ≤ 62 := by rw [div_div_eq_mul_div, div_one]; linarith
    calc A1 * Real.exp (2 * A1) * Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / ρ) *
          (2 + ρ / (1 / 60)) ≤ A1 * Real.exp (2 * A1) * X₃ * 62 := by gcongr
      _ = _ := by ring
  have hJ3' : ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ ≤
      K * √(150 * π / Real.cos εm) * X₄ := by
    refine hJ3.trans ?_
    have : √(π * ρ / (Real.cos (arg x) / 150)) ≤ √(150 * π / Real.cos εm) * √ρ := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [div_div_eq_mul_div]
      calc π * ρ * 150 / Real.cos (arg x) ≤ π * ρ * 150 / Real.cos εm := by gcongr
        _ = _ := by ring
    calc K * Real.exp (Ev / ρ) * √(π * ρ / (Real.cos (arg x) / 150)) ≤
        K * Real.exp (Ev / ρ) * (√(150 * π / Real.cos εm) * √ρ) := by gcongr
      _ = _ := by ring
  have hJ6' := hJ6.trans (show A6 / 0.79 * Real.exp ((Ev - 0.13 * Cl2 (π / 3) * Real.cos (arg x)) /
      ρ) * (0 + ρ / (c₁ / 2)) ≤ A6 / 0.79 * (2 / c₁) * X₃ by
    have h1' : Real.exp ((Ev - 0.13 * Cl2 (π / 3) * Real.cos (arg x)) / ρ) ≤ X₃ :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hρ.le)
    have h2' : 0 + ρ / (c₁ / 2) ≤ 2 / c₁ := by
      rw [zero_add, div_div_eq_mul_div]; gcongr; linarith
    calc A6 / 0.79 * Real.exp ((Ev - 0.13 * Cl2 (π / 3) * Real.cos (arg x)) / ρ) *
          (0 + ρ / (c₁ / 2)) ≤ A6 / 0.79 * X₃ * (2 / c₁) := by gcongr
      _ = _ := by ring)
  -- `M`
  set P := ‖cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)))‖ *
    ‖(2 * π * z9_b x)⁻¹‖ with hP
  have hP0 : 0 ≤ P := by positivity
  have hPle : P ≤ Real.exp (1 / 48) * Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / ρ) /
      √ρ := by
    have := n77_s13_norm_expA hx0 hxi.le hc hρ1
    have h2 := n77_s13_inv_two_pi_b hxi
    calc P ≤ (Real.exp (1 / 48) * Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / ρ)) *
          (1 / √ρ) := by rw [hP]; exact mul_le_mul this h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hM := n77_s12_M_rep hxi hxre c
  set A := π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2)
  have hMb : ‖cM x c‖ ≤ P * (‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ +
      ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖) := by
    have e : cM x c = cexp (-A) * (cexp A * cM x c) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [e, hM, norm_mul, norm_mul, ← mul_assoc]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, n77_s12_norm_e4, one_mul]
    rfl
  -- `N`
  have hN := (n77_s14_deform hεm hx0 h0 h1 h45 hxs c).2
  have hT1 : ∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I) =
      ∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y) := by
    have e := integral_comp_neg_Ioi (0 : ℝ)
      (fun s : ℝ ↦ n77_s12_E0 x c (s + ((2 * π / 3 : ℝ) : ℂ) * I))
    rw [neg_zero] at e
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [n74_f_ws]; push_cast; ring_nf
  have hNb : ‖n74_d_N x c‖ ≤ P * (‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ +
      ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ +
      ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))‖ +
      ‖n77_s12_T3 x c‖) := by
    set A' := A - π * I / 2 - π ^ 2 / z7_t x
    have e : n74_d_N x c = cexp (-A') * (cexp A' * n74_d_N x c) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    have eK : cexp (-A') * n77_s12_K x c =
        cexp (-A) * cexp (((π / 2 + 2 * π * c : ℝ) : ℂ) * I) := by
      rw [n77_s12_K, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [A', A, z7_t]; push_cast; ring
    rw [e, hN, show cexp (-A') * ((2 * π * z9_b x)⁻¹ * n77_s12_K x c *
        (n77_s12_T1 x c + n77_s14_T2h x c + n77_s12_T3 x c)) =
        (cexp (-A') * n77_s12_K x c) * (2 * π * z9_b x)⁻¹ *
          (n77_s12_T1 x c + n77_s14_T2h x c + n77_s12_T3 x c) by ring, eK, norm_mul, norm_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    gcongr
    have hT1n : ‖n77_s12_T1 x c‖ ≤ ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ +
        ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ := by
      rw [n77_s12_T1, hT1]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have hT2n : ‖n77_s14_T2h x c‖ =
        ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
          (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) /
            (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))‖ := by
      rw [n77_s14_T2h, norm_neg]
    have := norm_add₃_le (a := n77_s12_T1 x c) (b := n77_s14_T2h x c) (c := n77_s12_T3 x c)
    linarith
  -- assembly
  have hS : (‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ +
      ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖) +
      (‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ +
      ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ +
      ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))‖ +
      ‖n77_s12_T3 x c‖) ≤ B₀ * (X₁ + X₂ + X₃ + X₄) := by
    have p1 : 0 ≤ K * √(150 * π / Real.cos εm) := by positivity
    have p2 : 0 ≤ A6 / 0.79 * (2 / c₁) := by positivity
    have p3 : 0 ≤ A1 * Real.exp (2 * A1) := by positivity
    have c1 : 2 * K ≤ B₀ := by rw [hB₀]; linarith
    have c3 : 62 * (A1 * Real.exp (2 * A1)) + A6 / 0.79 * (2 / c₁) ≤ B₀ := by
      rw [hB₀]; linarith
    have c4 : K * √(150 * π / Real.cos εm) ≤ B₀ := by rw [hB₀]; linarith
    have hJ1' : ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ ≤ K * X₁ := by
      refine hJ1.trans (le_of_eq ?_); simp only [X₁]; ring
    have hJ4' : ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-π : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-π : ℝ) : ℂ) * I)))‖ ≤ 2 * K * X₂ := by
      refine hJ4.trans (le_of_eq ?_); simp only [X₂]; ring
    have m1 := mul_le_mul_of_nonneg_right c1 hX₁
    have m2 := mul_le_mul_of_nonneg_right c1 hX₂
    have m3 := mul_le_mul_of_nonneg_right c3 hX₃
    have m4 := mul_le_mul_of_nonneg_right c4 hX₄
    nlinarith
  calc ‖cM x c‖ + ‖n74_d_N x c‖ ≤ P * (B₀ * (X₁ + X₂ + X₃ + X₄)) := by
        have := add_le_add hMb hNb
        rw [← mul_add] at this
        exact this.trans (mul_le_mul_of_nonneg_left hS hP0)
    _ ≤ Real.exp (1 / 48) * Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / ρ) / √ρ *
          (B₀ * (X₁ + X₂ + X₃ + X₄)) := by gcongr
    _ = _ := by ring

/-! ### (3a) on `0 < ε ≤ 25°` -/

/-- `cos(5π/36) ≥ 0.9028` and `5π/36 ≤ 0.43634`. -/
lemma n77_s14_cos25 : 0.9028 ≤ Real.cos (5 * π / 36) ∧ 5 * π / 36 ≤ 0.43634 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hx : |5 * π / 36| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hc := Real.cos_bound hx
  rw [abs_le] at hc
  rw [abs_of_nonneg (by positivity)] at hc
  have h2 : (5 * π / 36) ^ 2 ≤ 0.43634 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : (5 * π / 36) ^ 4 ≤ 0.43634 ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  norm_num at h2 h4
  constructor <;> nlinarith

/-- Trigonometry on `0 ≤ ε ≤ 25°`. -/
lemma n77_s14_trig25 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 5 * π / 36) :
    0 ≤ Real.sin ε ∧ Real.sin ε ≤ 0.43634 ∧ 0.9028 ≤ Real.cos ε ∧ Real.cos ε ≤ 1 := by
  have hpi := Real.pi_pos
  obtain ⟨hc, hx⟩ := n77_s14_cos25
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith),
    (Real.sin_le h0).trans (h1.trans hx), ?_, Real.cos_le_one _⟩
  exact hc.trans (Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1)

/-- `a ≤ π/(2cos ε)` on `0 ≤ ε ≤ 25°`: `a cos ε ≤ π/2`, `a ≤ 1.7401`. -/
lemma n77_s14_a_le {ε a : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 5 * π / 36) (ha : 0 ≤ a)
    (ha1 : a ≤ π / (2 * Real.cos ε)) : a * Real.cos ε ≤ π / 2 ∧ a ≤ 1.7401 := by
  have hp2 := Real.pi_lt_d6
  obtain ⟨-, -, hc, -⟩ := n77_s14_trig25 h0 h1
  have hac : a * Real.cos ε ≤ π / 2 := by
    rw [le_div_iff₀ (by linarith)] at ha1; linarith
  refine ⟨hac, ?_⟩
  have : a * 0.9028 ≤ a * Real.cos ε := mul_le_mul_of_nonneg_left hc ha
  nlinarith

/-- The `Γ₋` exponent for (3a) on `0 ≤ ε ≤ 25°`. -/
lemma n77_s14_exp1 {ε a y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 5 * π / 36) (ha : 0 ≤ a)
    (ha1 : a ≤ π / (2 * Real.cos ε)) (hy : 0 < y) :
    n77_s11_E ε (n74_f_V (-(y : ℂ) + n74_f_ws)) + a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.9) - 0.05 * max 0 (y - 0) := by
  have hpi := Real.pi_gt_d6
  obtain ⟨hs0, -, hc, hc1⟩ := n77_s14_trig25 h0 h1
  obtain ⟨hac, -⟩ := n77_s14_a_le h0 h1 ha ha1
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  have hIm := n77_s13_ImV_ge hy.le
  have hRe := n77_s13_ReV y
  have hI2 : 0 ≤ n77_s10_I2 y := by
    have h := n77_s13_env (u := 0) le_rfl hy.le
    have hg := n77_s13_g_le (u := 0) le_rfl
    have : 0 ≤ max 0 (y - (0 + 2)) / 2 := by positivity
    norm_num at hg; linarith
  have hE : n77_s11_E ε (n74_f_V (-(y : ℂ) + n74_f_ws)) ≤
      Real.sin ε * (π ^ 2 / 12) - Real.cos ε * (π * y / 3) := by
    rw [n77_s11_E, hRe]
    have := mul_le_mul_of_nonneg_left hIm (by linarith : 0 ≤ Real.cos ε)
    have := mul_nonneg hs0 hI2
    nlinarith
  have hvm := n77_s11_E_vm ε
  rw [sub_zero, max_eq_right hy.le]
  -- `a/2 ≤ (π/3)cos ε − 0.05`
  have hkey : a / 2 ≤ π / 3 * Real.cos ε - 0.05 := by
    have hc2 : 0.81504 ≤ Real.cos ε ^ 2 := by nlinarith
    have : a / 2 * Real.cos ε ≤ (π / 3 * Real.cos ε - 0.05) * Real.cos ε := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  have := mul_le_mul_of_nonneg_right hkey hy.le
  have : 0.9 ≤ Real.cos ε * Cl2 (π / 3) := by nlinarith
  nlinarith

/-- The `Im v = −π` exponent for (3a) on `0 ≤ ε ≤ 25°`. -/
lemma n77_s14_exp2 {ε a y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 5 * π / 36) (ha : 0 ≤ a)
    (ha1 : a ≤ π / (2 * Real.cos ε)) (hy : 0 < y) :
    (Real.sin ε * ((π ^ 2 - y ^ 2) / 4) - 3 * π / 2 * y * Real.cos ε) + a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.15) - 1 * max 0 (y - 0) := by
  have hpi := Real.pi_gt_d6
  obtain ⟨hs0, hs1, hc, hc1⟩ := n77_s14_trig25 h0 h1
  obtain ⟨-, ha2⟩ := n77_s14_a_le h0 h1 ha ha1
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  have hvm := n77_s11_E_vm ε
  rw [sub_zero, max_eq_right hy.le]
  have hp2 := Real.pi_lt_d6
  have hpi2 : π ^ 2 ≤ 9.8697 := by nlinarith
  have h1' : Real.sin ε * ((π ^ 2 - y ^ 2) / 4) ≤ Real.sin ε * (π ^ 2 / 4) := by
    have := mul_nonneg hs0 (sq_nonneg y); nlinarith
  have h2' : Real.sin ε * (π ^ 2 / 6) + 0.15 ≤ Real.cos ε * Cl2 (π / 3) := by
    have : Real.sin ε * π ^ 2 ≤ 0.43634 * 9.8697 :=
      mul_le_mul hs1 hpi2 (by positivity) (by norm_num)
    nlinarith
  have h3' : a * y / 2 + 1 * y ≤ 3 * π / 2 * y * Real.cos ε := by
    have : 3 * π / 2 * Real.cos ε ≥ 4.25 := by nlinarith
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
-- the final arithmetic has many `nlinarith` calls
/-- **v281 Lemma P389 (3a)** on `0 < ε ≤ 25°`: there are `C, r₀ > 0` such that for
`0 < arg x ≤ 5π/36`, `0 < |x| ≤ r₀` and all real `0 ≤ r ≤ a₁(ε)/ρ` (`ρ = 2π|x|`,
`a₁(ε) = π/(2cos ε)`): `|M_{−r/2}| + |N_{−r/2}| ≤ C·exp(Cl₂(π/3)cos ε/ρ)`. -/
theorem n77_s14_P389_3a_small :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ 5 * π / 36 → ‖x‖ ≤ r₀ →
      ∀ r : ℝ, 0 ≤ r → r * (2 * π * ‖x‖) ≤ π / (2 * Real.cos (arg x)) →
        ‖cM x (-(r / 2))‖ + ‖n74_d_N x (-(r / 2))‖ ≤
          C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  obtain ⟨B, r₀, hB, hr₀, hM⟩ := n77_s14_master
  refine ⟨300 * B, min r₀ (1 / (2 * π)), lt_min hr₀ (by positivity), fun x hx0 h0 h1 hx r hr
    hra ↦ ?_⟩
  have hxr : ‖x‖ ≤ r₀ := hx.trans (min_le_left _ _)
  have hρdef : 2 * π * ‖x‖ ≤ 1 := by
    have := hx.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  set ρ := 2 * π * ‖x‖
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  set ε := arg x
  set a := r * ρ
  have ha : 0 ≤ a := by positivity
  obtain ⟨hs0, -, hc, hc1⟩ := n77_s14_trig25 h0.le h1
  have hcr : -(r / 2) ≤ 0 := by linarith
  have hcy : ∀ y : ℝ, -(r / 2) * (-y) * ρ = a * y / 2 := fun y ↦ by simp only [a]; ring
  have h := hM x hx0 h0 (by linarith) hxr (-(r / 2)) hcr
    (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.9) 0.05 0
    (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.15) 1 0
    (by norm_num) le_rfl one_pos le_rfl
    (fun y hy ↦ by rw [hcy]; exact n77_s14_exp1 h0.le h1 ha hra hy)
    (fun y hy ↦ by rw [hcy]; exact n77_s14_exp2 h0.le h1 ha hra hy)
  refine h.trans ?_
  set Z := Real.exp (Cl2 (π / 3) * Real.cos ε / ρ)
  set W := Real.exp (-(π ^ 2 / 12) * Real.sin ε / ρ)
  have hZ : 0 < Z := Real.exp_pos _
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hsρ1 : √ρ ≤ 1 := Real.sqrt_le_one.2 hρdef
  have e1 := n77_s13_Wexp ε ρ 0.9 hρ
  have e2 := n77_s13_Wexp ε ρ 0.15 hρ
  have e3 := n77_s13_Wexp ε ρ (0.13 * Real.cos ε) hρ
  have e4 := n77_s13_Wexp ε ρ 0 hρ
  rw [sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at e4
  set D := Real.exp (-0.11 / ρ)
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have d1 := n77_s13_exp_neg_le (δ := 0.11) (by norm_num) hρ
  have d2 : Real.exp (-0.9 / ρ) ≤ D :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hρ.le)
  have d3 : Real.exp (-0.15 / ρ) ≤ D :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hρ.le)
  have d4 : Real.exp (-(0.13 * Real.cos ε) / ρ) ≤ D :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hρ.le)
  have hL1 : 0 + ρ / 0.05 ≤ 20 := by rw [zero_add, div_le_iff₀ (by norm_num)]; linarith
  have hL2 : 0 + ρ / 1 ≤ 1 := by rw [zero_add, div_one]; exact hρdef
  have hDρ : D / √ρ ≤ 1 / 0.11 := by
    rw [div_le_iff₀ hsρ]
    calc D ≤ ρ / 0.11 := d1
      _ = √ρ * √ρ / 0.11 := by rw [Real.mul_self_sqrt hρ.le]
      _ ≤ 1 / 0.11 * √ρ := by rw [div_mul_eq_mul_div, one_mul]; gcongr; nlinarith
  calc B / √ρ * W * (Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.9) / ρ) *
        (0 + ρ / 0.05) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.15) / ρ) * (0 + ρ / 1) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))
      = B / √ρ * ((W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.9) / ρ)) *
        (0 + ρ / 0.05) +
        (W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.15) / ρ)) * (0 + ρ / 1) +
        W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * (W * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))) := by ring
    _ = B / √ρ * ((Z * Real.exp (-0.9 / ρ)) * (0 + ρ / 0.05) +
        (Z * Real.exp (-0.15 / ρ)) * (0 + ρ / 1) +
        Z * Real.exp (-(0.13 * Real.cos ε) / ρ) + √ρ * Z) := by
        rw [e1, e2, e3, e4]
    _ ≤ B / √ρ * ((Z * D) * 20 + (Z * D) * 1 + Z * D + √ρ * Z) := by
        gcongr
    _ = B * Z * (22 * (D / √ρ) + √ρ / √ρ) := by ring
    _ = B * Z * (22 * (D / √ρ) + 1) := by rw [div_self hsρ.ne']
    _ ≤ B * Z * (22 * (1 / 0.11) + 1) := by gcongr
    _ ≤ 300 * B * Z := by
        have : 0 ≤ B * Z := by positivity
        nlinarith

/-- **v281 Lemma P389 (3a)**: there are `C, r₀ > 0` such that for `0 < arg x ≤ π/4`,
`0 < |x| ≤ r₀` and all real `0 ≤ r ≤ a₁(ε)/ρ` (`ρ = 2π|x|`, `ε = arg x`,
`a₁(ε) = π/(2cos ε)`): `|M_{−r/2}| + |N_{−r/2}| ≤ C·exp(Cl₂(π/3)cos ε/ρ)`.

Scope: `M_c`, `N_c` as in v118/v120 (`cM`, `n74_d_N`); `r` real. On `25° ≤ ε ≤ 45°` as in
`n77_s13_P389_3a`; on `0 < ε ≤ 25°` (where the text points to v120's contours without
bounds uniform in `c`) the contours are `Γ` for `M_c` (with the linear growth of `Im V₊` on
`Γ₊`, `n77_s14_ImF_ge`, in place of (1a)'s `ε ≥ 20°` descent) and `L″`, the line `Im v = −π`,
`Λ_R` for `N_c` (`n77_s14_deform`; `Λ_L` of (2) would meet `1 + ξ² ≈ 0` as `ε → 0`).
[formalises: v281 Lemma P389 (3a)] -/
theorem n77_s14_P389_3a :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ π / 4 → ‖x‖ ≤ r₀ →
      ∀ r : ℝ, 0 ≤ r → r * (2 * π * ‖x‖) ≤ π / (2 * Real.cos (arg x)) →
        ‖cM x (-(r / 2))‖ + ‖n74_d_N x (-(r / 2))‖ ≤
          C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)) := by
  obtain ⟨C₁, r₁, hr₁, h₁⟩ := n77_s14_P389_3a_small
  obtain ⟨C₂, r₂, hr₂, h₂⟩ := n77_s13_P389_3a
  refine ⟨|C₁| + |C₂|, min r₁ r₂, lt_min hr₁ hr₂, fun x hx0 h0 h1 hx r hr hra ↦ ?_⟩
  have hZ := (Real.exp_pos (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖))).le
  have hC₁ : C₁ ≤ |C₁| + |C₂| := (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hC₂ : C₂ ≤ |C₁| + |C₂| := (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  rcases le_total (arg x) (5 * π / 36) with h | h
  · exact (h₁ x hx0 h0 h (hx.trans (min_le_left _ _)) r hr hra).trans
      (mul_le_mul_of_nonneg_right hC₁ hZ)
  · exact (h₂ x hx0 h h1 (hx.trans (min_le_right _ _)) r hr hra).trans
      (mul_le_mul_of_nonneg_right hC₂ hZ)

/-- **v281 Lemma P389** (whole): for `0 < ε_max < 90°`, parts (1), (2), (3a), (3b), (3c) as in
`n77_s11_P389_1`, `n77_s12_P389_2`, `n77_s14_P389_3a`, `n77_s13_P389_3b`, `n77_s10_P389_3c`.

Scope: as in those theorems; (2) is the text's statement on `[25°, ε_max]`, and (3a) on
`0 < ε ≤ 25°` uses the contours of `n77_s14_deform` (see `n77_s14_P389_3a`).
[formalises: v281 Lemma P389] -/
theorem n77_s14_P389 {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    type_of% (n77_s11_P389_1 hεm0 hεm) ∧ type_of% (n77_s12_P389_2 hεm0 hεm) ∧
      type_of% n77_s14_P389_3a ∧ type_of% (n77_s13_P389_3b hεm0 hεm) ∧
      type_of% n77_s10_P389_3c :=
  ⟨n77_s11_P389_1 hεm0 hεm, n77_s12_P389_2 hεm0 hεm, n77_s14_P389_3a,
    n77_s13_P389_3b hεm0 hεm, n77_s10_P389_3c⟩

end MockTheta.N77
