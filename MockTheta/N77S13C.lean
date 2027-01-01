module

public import MockTheta.N77S13B
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3): the master bound for `M_c`, `N_c` with `c ≤ 0`

Notation of `MockTheta.N77S13B`. `n77_s13_master`: for `0 < ε_max < 90°` there are `B, r₀ > 0`
such that for `25° ≤ ε = arg x ≤ ε_max`, `0 < |x| ≤ r₀`, `c ≤ 0` and any exponent bounds
`E_ε(V(w₊ − y)) + c(−y)ρ ≤ H₁ − κ₁ max(0, y − L₁)` (on `Γ₋`, the horizontal part of `L″`) and
`−πy cos ε − (11π²/12)sin ε − (y²/4)sin ε + c(−y)ρ ≤ H₅ − κ₅ max(0, y − L₅)` (piece 2 of `Λ_L`):

`|M_c| + |N_c| ≤ Bρ^{−1/2}e^{−(π²/12)sin ε/ρ}(e^{H₁/ρ}(L₁ + ρ/κ₁) + e^{H₅/ρ}(L₅ + ρ/κ₅)
  + e^{(E_v − 0.13 cos ε)/ρ} + ρ^{1/2}e^{E_v/ρ})`,

from `n77_s12_M_rep`, `n77_s12_deform` and the pieces `n77_s13_J1`–`n77_s13_J6`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

lemma n77_s13_abs_aux (C s : ℝ) (hs : 0 ≤ s) :
    C * Real.exp (C * s) ≤ |C| * Real.exp (|C| * s) := by
  rcases le_total 0 C with h | h
  · rw [abs_of_nonneg h]
  · have : C * Real.exp (C * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
    have : 0 ≤ |C| * Real.exp (|C| * s) := by positivity
    linarith

lemma n77_s13_inv_two_pi_b (hxi : 0 < x.im) :
    ‖(2 * π * z9_b x)⁻¹‖ ≤ 1 / √(2 * π * ‖x‖) := by
  have hpi := Real.pi_pos
  have hb : ‖z9_b x‖ = √‖x‖ := by
    rw [← n74_f_norm_b_sq hxi, Real.sqrt_sq (norm_nonneg _)]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (z9_ne_zero hxi)
  rw [norm_inv, norm_mul, norm_mul, hb, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
    abs_of_pos hpi, Real.sqrt_mul (by positivity), one_div]
  apply inv_anti₀ (by positivity)
  have h1 : √(2 * π) ≤ 2 * π := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [Real.pi_gt_three]
  have := Real.sqrt_pos.2 hx0
  nlinarith

lemma n77_s13_Ews_le {ε : ℝ} (hcos : 0 ≤ Real.cos ε) :
    n77_s11_E ε (n74_f_V n74_f_ws) ≤ n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε := by
  rw [n77_s11_E_ws, n77_s11_E_vm]
  have := MockTheta.N53.n53_vv_Cl2_pos
  nlinarith

set_option maxHeartbeats 1000000 in
-- one long proof assembling six pieces
/-- **The master bound** (see the module docstring). -/
theorem n77_s13_master {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ B r₀ : ℝ, 0 < B ∧ 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 5 * π / 36 ≤ arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, c ≤ 0 → ∀ H₁ κ₁ L₁ H₅ κ₅ L₅ : ℝ, 0 < κ₁ → 0 ≤ L₁ → 0 < κ₅ →
      0 ≤ L₅ →
      (∀ y : ℝ, 0 < y → n77_s11_E (arg x) (n74_f_V (-(y : ℂ) + n74_f_ws)) +
        c * (-y) * (2 * π * ‖x‖) ≤ H₁ - κ₁ * max 0 (y - L₁)) →
      (∀ y : ℝ, 0 < y → (-(π * y * Real.cos (arg x)) - 11 * π ^ 2 / 12 * Real.sin (arg x) -
        y ^ 2 / 4 * Real.sin (arg x)) + c * (-y) * (2 * π * ‖x‖) ≤
          H₅ - κ₅ * max 0 (y - L₅)) →
      ‖cM x c‖ + ‖n74_d_N x c‖ ≤ B / √(2 * π * ‖x‖) *
        Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / (2 * π * ‖x‖)) *
        (Real.exp (H₁ / (2 * π * ‖x‖)) * (L₁ + 2 * π * ‖x‖ / κ₁) +
          Real.exp (H₅ / (2 * π * ‖x‖)) * (L₅ + 2 * π * ‖x‖ / κ₅) +
          Real.exp ((n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos (arg x)) /
            (2 * π * ‖x‖)) +
          √(2 * π * ‖x‖) * Real.exp (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) /
            (2 * π * ‖x‖))) := by
  have hpi := Real.pi_pos
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  obtain ⟨C1, r1, hr1, h1b⟩ := n77_s11_P389_1b hεm0 hεm
  obtain ⟨C2, r2, hr2, h2b⟩ := n77_s11_P389_2b hεm0 hεm
  obtain ⟨C6, r6, c₁, hr6, hc₁, h2c⟩ := n77_s11_P389_2c hεm0 hεm
  set K := Real.exp ((10 * n77_p9_kap εm + 1) * π) with hK
  set A1 := |C1|
  set A2 := |C2|
  set A6 := |C6|
  set B₀ := 2 * K + 2 * A2 + 101 * (A1 * Real.exp A1) + 2 * π * A2 + A6 / 0.79 * (2 / c₁) +
    K * √(150 * π / Real.cos εm) with hB₀
  set r₀ := min (min (min (1 / 4) (Real.cos εm / 2)) (min r1 r2))
    (min r6 (min (1 / (2 * π)) (min (1 / (100 * (2 * π) * (A1 + 1)))
      (c₁ / (2 * (2 * π) * (A6 + 1)))))) with hr₀
  have hK0 : 0 < K := Real.exp_pos _
  have hB₀pos : 0 < B₀ := by positivity
  refine ⟨Real.exp (1 / 48) * B₀, r₀, by positivity, by positivity, ?_⟩
  intro x hx0 h25 h1 hxr₀ c hc H₁ κ₁ L₁ H₅ κ₅ L₅ hκ₁ hL₁ hκ₅ hL₅ hexp1 hexp5
  -- the sector
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) :=
    hxr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx1 : ‖x‖ ≤ r1 := hxr₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hx2 : ‖x‖ ≤ r2 := hxr₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hx6 : ‖x‖ ≤ r6 := hxr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxa : ‖x‖ ≤ 1 / (2 * π) := hxr₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hxb : ‖x‖ ≤ 1 / (100 * (2 * π) * (A1 + 1)) := hxr₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hxc : ‖x‖ ≤ c₁ / (2 * (2 * π) * (A6 + 1)) := hxr₀.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h0 : 0 < arg x := by linarith
  have h90 : arg x ≤ π / 2 := by linarith
  obtain ⟨hxi, hxre, -, -⟩ := n77_s11_sec hεm hx0 h0 h1 hxs
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_left _ _)
  set ρ := 2 * π * ‖x‖ with hρdef
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]; rw [le_div_iff₀ (by positivity)] at hxa; linarith
  have hA1ρ : A1 * ρ ≤ 1 / 100 := by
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
  set X₅ := Real.exp (H₅ / ρ) * (L₅ + ρ / κ₅)
  set X₃ := Real.exp ((Ev - 0.13 * Real.cos (arg x)) / ρ)
  set X₄ := √ρ * Real.exp (Ev / ρ)
  have hX₁ : 0 ≤ X₁ := by positivity
  have hX₅ : 0 ≤ X₅ := by positivity
  have hX₃ : 0 ≤ X₃ := by positivity
  have hX₄ : 0 ≤ X₄ := by positivity
  -- the pieces
  obtain ⟨-, h1b2⟩ := h1b x hx0 h0 h1 hx1
  obtain ⟨-, -, h2P, h2E1, h2E2⟩ := h2b x hx0 h25 h1 hx2
  have h2P' : ∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
      ‖n74_f_P x v‖ ≤ A2 * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖ :=
    fun v a b d ↦ (h2P v a b d).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  have hJ1 := n77_s13_J1 hεm hx0 h0 h1 hxs c hκ₁ hL₁ hexp1
  have hJ2 := n77_s13_J2 hx0 (by linarith) h90 hc (abs_nonneg C1) hA1ρ (fun s hs ↦
    (h1b2 s hs _ rfl).trans (mul_le_mul_of_nonneg_right (n77_s13_abs_aux C1 s hs)
      (norm_nonneg _)))
  have hJ3 := n77_s13_J3 hεm hx0 h0 h1 hxs c hcos
  have hJ4 := n77_s13_J4 hx0 h25 h90 c (abs_nonneg C2) h2P' h2E1
  have hJ5 := n77_s13_J5 hx0 h25 h90 hx4 c (abs_nonneg C2) h2P' h2E2 hκ₅ hL₅ hexp5
  have hJ6 := n77_s13_J6 hx0 hc (abs_nonneg C6) hc₁ hA6ρ (fun s hs v hv ↦ by
    obtain ⟨a, b, d⟩ := h2c x hx0 h0 h1 hx6 s hs v hv
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (n77_s13_abs_aux C6 s hs) (norm_nonneg _)), d⟩)
  -- the pieces in terms of `X`
  have hEws : n77_s11_E (arg x) (n74_f_V n74_f_ws) ≤ Ev - 0.13 * Real.cos (arg x) :=
    n77_s13_Ews_le hcos.le
  have hJ2' : ‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ ≤
      101 * (A1 * Real.exp A1) * X₃ := by
    refine hJ2.trans ?_
    have e1 : Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / ρ) ≤ X₃ :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hEws hρ.le)
    have e2 : 1 + ρ / (1 / 100) ≤ 101 := by rw [div_div_eq_mul_div, div_one]; linarith
    calc A1 * Real.exp A1 * Real.exp (n77_s11_E (arg x) (n74_f_V n74_f_ws) / ρ) *
          (1 + ρ / (1 / 100)) ≤ A1 * Real.exp A1 * X₃ * 101 := by gcongr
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
  have hJ4' := hJ4.trans (show 2 * A2 * Real.exp ((Ev - Cl2 (π / 3) * Real.cos (arg x)) / ρ) * π
      ≤ 2 * π * A2 * X₃ by
    have : Real.exp ((Ev - Cl2 (π / 3) * Real.cos (arg x)) / ρ) ≤ X₃ :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hρ.le)
    calc 2 * A2 * Real.exp ((Ev - Cl2 (π / 3) * Real.cos (arg x)) / ρ) * π ≤ 2 * A2 * X₃ * π := by
          gcongr
      _ = _ := by ring)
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
  have hN := (n77_s12_deform hεm hx0 h25 h1 hxs c).2.2.2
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
      ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ +
      ‖∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
        (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I)))‖ +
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
        (n77_s12_T1 x c + n77_s12_T2 x c + n77_s12_T3 x c)) =
        (cexp (-A') * n77_s12_K x c) * (2 * π * z9_b x)⁻¹ *
          (n77_s12_T1 x c + n77_s12_T2 x c + n77_s12_T3 x c) by ring, eK, norm_mul, norm_mul,
      norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    gcongr
    have hT1n : ‖n77_s12_T1 x c‖ ≤ ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ +
        ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ := by
      rw [n77_s12_T1, hT1]
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have hT2n : ‖n77_s12_T2 x c‖ ≤
        ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
          (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
            (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ +
        ‖∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
          (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I)))‖ := by
      rw [n77_s12_T2, norm_neg]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have := norm_add₃_le (a := n77_s12_T1 x c) (b := n77_s12_T2 x c) (c := n77_s12_T3 x c)
    linarith
  -- assembly
  have hS : (‖∫ s in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws + s * n77_s12_e4)‖ +
      ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖) +
      (‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ +
      ‖∫ y in (-π)..(2 * π / 3), n77_s12_E0 x c ((0 : ℝ) + y * I)‖ +
      ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ +
      ‖∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
        (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I)))‖ +
      ‖n77_s12_T3 x c‖) ≤ B₀ * (X₁ + X₅ + X₃ + X₄) := by
    have c1 : 2 * K ≤ B₀ := by
      rw [hB₀]
      have : 0 ≤ K * √(150 * π / Real.cos εm) := by positivity
      have : 0 ≤ A6 / 0.79 * (2 / c₁) := by positivity
      have : 0 ≤ A1 * Real.exp A1 := by positivity
      have : 0 ≤ A2 := abs_nonneg _
      have : 0 ≤ 2 * π * A2 := by positivity
      linarith
    have c5 : 2 * A2 ≤ B₀ := by
      rw [hB₀]
      have : 0 ≤ K * √(150 * π / Real.cos εm) := by positivity
      have : 0 ≤ A6 / 0.79 * (2 / c₁) := by positivity
      have : 0 ≤ A1 * Real.exp A1 := by positivity
      have : 0 ≤ A2 := abs_nonneg _
      have : 0 ≤ 2 * π * A2 := by positivity
      linarith
    have c3 : 101 * (A1 * Real.exp A1) + 2 * π * A2 + A6 / 0.79 * (2 / c₁) ≤ B₀ := by
      rw [hB₀]
      have : 0 ≤ K * √(150 * π / Real.cos εm) := by positivity
      have : 0 ≤ A2 := abs_nonneg _
      have : 0 ≤ 2 * π * A2 := by positivity
      linarith
    have c4 : K * √(150 * π / Real.cos εm) ≤ B₀ := by
      rw [hB₀]
      have : 0 ≤ A6 / 0.79 * (2 / c₁) := by positivity
      have : 0 ≤ A1 * Real.exp A1 := by positivity
      have : 0 ≤ A2 := abs_nonneg _
      have : 0 ≤ 2 * π * A2 := by positivity
      linarith
    have hJ1' : ‖∫ y in Ioi (0 : ℝ), n77_s12_E0 x c (n74_f_ws - y)‖ ≤ K * X₁ := by
      refine hJ1.trans (le_of_eq ?_); simp only [X₁]; ring
    have hJ5' : ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ ≤ 2 * A2 * X₅ := by
      refine hJ5.trans (le_of_eq ?_); simp only [X₅]; ring
    have m1 := mul_le_mul_of_nonneg_right c1 hX₁
    have m5 := mul_le_mul_of_nonneg_right c5 hX₅
    have m3 := mul_le_mul_of_nonneg_right c3 hX₃
    have m4 := mul_le_mul_of_nonneg_right c4 hX₄
    linarith
  calc ‖cM x c‖ + ‖n74_d_N x c‖ ≤ P * (B₀ * (X₁ + X₅ + X₃ + X₄)) := by
        have := add_le_add hMb hNb
        rw [← mul_add] at this
        exact this.trans (mul_le_mul_of_nonneg_left hS hP0)
    _ ≤ Real.exp (1 / 48) * Real.exp (-(π ^ 2 / 12) * Real.sin (arg x) / ρ) / √ρ *
          (B₀ * (X₁ + X₅ + X₃ + X₄)) := by gcongr
    _ = _ := by ring

end MockTheta.N77
