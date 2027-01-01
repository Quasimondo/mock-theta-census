module

public import MockTheta.N77S16A
public import MockTheta.N77S14B
public import MockTheta.N74FC123
import Mathlib.Tactic

/-!
# v281 Theorem 319 (1) for `N_c` and the whole of Theorem 319 (1)

Notation of `MockTheta.N77S16A`: `t = −2πix`, `ρ = |t| = 2π|x|`, `ε = arg x`,
`E_v = E_ε(V(v₋)) = (π²/12)sin ε + Cl₂cos ε`, `K = e^{2πic − π²/t}`.

* `n77_s16_J6`: the bound of `T₃` on `Λ_R` (as `n77_s13_J6`) for every real `c`, the amplitude
  `|e^{cv}| ≤ e^{|c|s}` being absorbed by the descent `c₁s` of Lemma P389 (2c);
* `n77_s16_rest`: for `0 < ε ≤ ε_max` and `|c|ρ ≤ η`: `e^{A − iπ/2 − π²/t}N_c =
  (2πb)⁻¹K(T₁ + R)` with `|R| = O(ρ^{3/2}e^{E_v/ρ})` — for `ε ≤ 25°` from `n77_s14_deform`
  (`T₂ʰ` lies `0.15` below the saddle, `n77_s14_exp2`), for `ε ≥ 25°` from `n77_s12_deform`
  (`Λ_L` lies `Cl₂cos ε` below, Lemma P389 (2b)); `T₃` lies `0.13·Cl₂cos ε` below (2c);
* `n77_s16_T319_N` (tagged): Theorem 319 (1) for `N_c`;
* `n77_s16_T319_1` (tagged): Theorem 319 (1) whole, with `n77_s15_T319_M`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

variable {x : ℂ}

/-- **`Λ_R` for every real `c`**: `‖T₃‖ ≤ (C/0.79)e^{H/ρ}·ρ/(c₁/2)`, `H = E_v − 0.13Cl₂cos ε`,
when `(C + |c|)ρ ≤ c₁/2`. -/
lemma n77_s16_J6 (hx0 : x ≠ 0) (c : ℝ) {C c₁ : ℝ} (hC : 0 ≤ C) (hc₁ : 0 < c₁)
    (hρC : (C + |c|) * (2 * π * ‖x‖) ≤ c₁ / 2)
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
  have hs2 : √2 / 2 ≤ 1 := by
    have : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hcw : c * v.re ≤ |c| * s := by
    rw [hre]
    calc c * (s * (√2 / 2)) ≤ |c| * (s * (√2 / 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ |c| * s := by
          gcongr; calc s * (√2 / 2) ≤ s * 1 := by gcongr
            _ = s := mul_one s
  have hE0 := n77_s13_E0_le_p hx0 c v hP
  have hξ0 : 0 < ‖n77_s12_xi x v‖ := by
    rw [n77_s12_xi]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  rw [← n77_s12_xi] at hξ hE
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
        have h2 : (C + |c|) * s ≤ c₁ / 2 * s / ρ := by
          rw [le_div_iff₀ hρ]; nlinarith
        have e : (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
            0.13 * Cl2 (π / 3) * Real.cos (arg x) - c₁ / 2 * s) / ρ =
            (n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) -
              0.13 * Cl2 (π / 3) * Real.cos (arg x) - c₁ * s) / ρ + c₁ / 2 * s / ρ := by
          field_simp; ring
        rw [e]; nlinarith

/-- `e^{−δ/ρ} ≤ (4/δ²)·ρ^{3/2}` for `0 < ρ ≤ 1`. -/
lemma n77_s16_exp_small {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Real.exp (-δ / ρ) ≤ 4 / δ ^ 2 * (ρ * √ρ) := by
  have h := n77_s16_exp_neg_le (half_pos hδ) hρ
  have e : Real.exp (-δ / ρ) = Real.exp (-(δ / 2) / ρ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hs : ρ ≤ √ρ := by
    calc ρ = √(ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
      _ ≤ √ρ := Real.sqrt_le_sqrt (by nlinarith)
  rw [e]
  calc Real.exp (-(δ / 2) / ρ) ^ 2 ≤ (ρ / (δ / 2)) ^ 2 := by gcongr
    _ = 4 / δ ^ 2 * (ρ * ρ) := by field_simp; ring
    _ ≤ 4 / δ ^ 2 * (ρ * √ρ) := by gcongr

set_option maxHeartbeats 2000000 in
-- two deformations and five pieces
/-- **The remainder `T₂ + T₃`**: for `0 < ε_max < 90°` there are `K, r₀, η > 0` such that for
`0 < arg x ≤ ε_max`, `0 < |x| ≤ r₀` and `|c|ρ ≤ η`:
`e^{A − iπ/2 − π²/t}N_c = (2πb)⁻¹K(T₁ + R)` with `|R| ≤ Kρ^{3/2}|e^{V(v₋)/t}|`. -/
theorem n77_s16_rest {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ K r₀ η : ℝ, 0 < r₀ ∧ 0 < η ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ c : ℝ, |c| * (2 * π * ‖x‖) ≤ η → ∃ R : ℂ,
        cexp (π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
          π ^ 2 / z7_t x) * n74_d_N x c =
          (2 * π * z9_b x)⁻¹ * n77_s12_K x c * (n77_s12_T1 x c + R) ∧
        ‖R‖ ≤ K * ((2 * π * ‖x‖) * √(2 * π * ‖x‖)) *
          ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hcm : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  have hcm1 : Real.cos εm ≤ 1 := Real.cos_le_one _
  obtain ⟨C2, r2, hr2, h2b⟩ := n77_s11_P389_2b hεm0 hεm
  obtain ⟨C6, r6, c₁, hr6, hc₁, h2c⟩ := n77_s11_P389_2c hεm0 hεm
  set KP := Real.exp ((10 * n77_p9_kap εm + 1) * π) with hKP
  have hKP0 : 0 < KP := Real.exp_pos _
  set A2 := |C2|
  set A6 := |C6|
  set δ := 0.13 * Real.cos εm with hδ
  have hδ0 : 0 < δ := by positivity
  set B₀ := 2 * KP + A6 / 0.79 * (2 / c₁) + 2 * π * A2 + 2 * A2 / Real.cos εm with hB₀
  set η := min (0.02 * Real.cos εm) (c₁ / 4) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  set r₀ := min (min (min (1 / 4) (Real.cos εm / 2)) (min r2 r6))
    (min (1 / (2 * π)) (c₁ / (4 * (2 * π) * (A6 + 1)))) with hr₀
  refine ⟨B₀ * (4 / δ ^ 2), r₀, η, by positivity, hη0, ?_⟩
  intro x hx0 h0 h1 hxr₀ c hcη
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) :=
    hxr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx2 : ‖x‖ ≤ r2 := hxr₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hx6 : ‖x‖ ≤ r6 := hxr₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  have hxa : ‖x‖ ≤ 1 / (2 * π) := hxr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxc : ‖x‖ ≤ c₁ / (4 * (2 * π) * (A6 + 1)) :=
    hxr₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_left _ _)
  obtain ⟨hxi, hxre, -, -⟩ := n77_s11_sec hεm hx0 h0 h1 hxs
  set ρ := 2 * π * ‖x‖ with hρdef
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef]; rw [le_div_iff₀ (by positivity)] at hxa; linarith
  have hA6ρ : (A6 + |c|) * ρ ≤ c₁ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hxc
    have h1' : A6 * ρ ≤ c₁ / 4 := by
      have : A6 * ρ ≤ (A6 + 1) * ρ := by nlinarith
      nlinarith
    have h2' : |c| * ρ ≤ c₁ / 4 := hcη.trans (min_le_right _ _)
    nlinarith
  have hcρ : |c| * ρ ≤ 0.02 * Real.cos εm := hcη.trans (min_le_left _ _)
  have hcos : 0 < Real.cos (arg x) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcosm : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have hsin0 : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith)
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  have hCl2 := MockTheta.N53.n53_vv_Cl2_le
  set Ev := n77_s11_E (arg x) (n74_f_V (-n74_f_ws)) with hEv
  have hvm := n77_s11_E_vm (arg x)
  set X := Real.exp ((Ev - δ) / ρ) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hexpX : ∀ d : ℝ, δ ≤ d → Real.exp ((Ev - d) / ρ) ≤ X := fun d hd ↦
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hρ.le)
  -- `Λ_R`
  have hJ6 := n77_s16_J6 hx0 c (abs_nonneg C6) hc₁ hA6ρ (fun s hs v hv ↦ by
    obtain ⟨a, b, d⟩ := h2c x hx0 h0 h1 hx6 s hs v hv
    exact ⟨a, b.trans (mul_le_mul_of_nonneg_right (n77_s13_abs_aux C6 s hs) (norm_nonneg _)), d⟩)
  have hJ6' : ‖n77_s12_T3 x c‖ ≤ A6 / 0.79 * (2 / c₁) * X := by
    refine hJ6.trans ?_
    have h1' : Real.exp ((Ev - 0.13 * Cl2 (π / 3) * Real.cos (arg x)) / ρ) ≤ X :=
      hexpX _ (by rw [hδ]; nlinarith)
    have h2' : 0 + ρ / (c₁ / 2) ≤ 2 / c₁ := by
      rw [zero_add, div_div_eq_mul_div]; gcongr; linarith
    calc A6 / 0.79 * Real.exp ((Ev - 0.13 * Cl2 (π / 3) * Real.cos (arg x)) / ρ) *
          (0 + ρ / (c₁ / 2)) ≤ A6 / 0.79 * X * (2 / c₁) := by gcongr
      _ = _ := by ring
  -- the two ranges
  have hfin : ∀ R : ℂ, ‖R‖ ≤ B₀ * X → ‖R‖ ≤ B₀ * (4 / δ ^ 2) * (ρ * √ρ) *
      ‖cexp (n74_f_V (-n74_f_ws) / (-2 * π * I * x))‖ := fun R hR ↦ by
    rw [n77_s13_norm_exp hx0]
    refine hR.trans ?_
    have e : X = Real.exp (Ev / ρ) * Real.exp (-δ / ρ) := by
      rw [hX, ← Real.exp_add]; congr 1; ring
    rw [e]
    have := n77_s16_exp_small hδ0 hρ hρ1
    have hB : 0 ≤ B₀ := by positivity
    calc B₀ * (Real.exp (Ev / ρ) * Real.exp (-δ / ρ)) ≤
        B₀ * (Real.exp (Ev / ρ) * (4 / δ ^ 2 * (ρ * √ρ))) := by gcongr
      _ = _ := by ring
  rcases le_or_gt (arg x) (5 * π / 36) with h25 | h25
  · -- `0 < ε ≤ 25°`: `T₂ʰ` on `Im v = −π`
    have h45 : arg x ≤ π / 4 := by linarith
    have hN := (n77_s14_deform hεm hx0 h0 h1 h45 hxs c).2
    refine ⟨n77_s14_T2h x c + n77_s12_T3 x c, by rw [hN, add_assoc], hfin _ ?_⟩
    have hJ4 := n77_s14_J4 hεm hx0 h0 h1 h45 hxs c (H := Ev - 0.15) (κ := 1) (L := 0) one_pos
      le_rfl (fun y hy ↦ by
        have ha1 : 2 * |c| * ρ ≤ π / (2 * Real.cos (arg x)) := by
          rw [le_div_iff₀ (by positivity)]
          have : Real.cos (arg x) ≤ 1 := Real.cos_le_one _
          nlinarith [abs_nonneg c]
        have h := n77_s14_exp2 h0.le h25 (a := 2 * |c| * ρ) (by positivity) ha1 hy
        have : c * (-y) * ρ ≤ 2 * |c| * ρ * y / 2 := by
          have := neg_abs_le c
          nlinarith [mul_pos hy hρ]
        linarith)
    have hT2 : ‖n77_s14_T2h x c‖ ≤ 2 * KP * X := by
      rw [n77_s14_T2h, norm_neg]
      refine hJ4.trans ?_
      have h1' : Real.exp ((Ev - 0.15) / ρ) ≤ X := hexpX _ (by rw [hδ]; nlinarith)
      calc 2 * KP * Real.exp ((Ev - 0.15) / ρ) * (0 + ρ / 1) ≤ 2 * KP * X * 1 := by
            gcongr; rw [zero_add, div_one]; exact hρ1
        _ = _ := by ring
    refine (norm_add_le _ _).trans ?_
    rw [hB₀]
    have : 0 ≤ (2 * π * A2 + 2 * A2 / Real.cos εm) * X := by positivity
    nlinarith
  · -- `25° ≤ ε ≤ ε_max`: `Λ_L`
    have h25' : 5 * π / 36 ≤ arg x := h25.le
    have h90 : arg x ≤ π / 2 := by linarith
    have hN := (n77_s12_deform hεm hx0 h25' h1 hxs c).2.2.2
    refine ⟨n77_s12_T2 x c + n77_s12_T3 x c, by rw [hN, add_assoc], hfin _ ?_⟩
    obtain ⟨-, -, h2P, h2E1, h2E2⟩ := h2b x hx0 h25' h1 hx2
    have h2P' : ∀ v : ℂ, v.re ≤ 0 → -(2 * π) ≤ v.im → v.im ≤ -π →
        ‖n74_f_P x v‖ ≤ A2 * ‖cexp (-V210.Li2 (-cexp v) / (-2 * π * I * x))‖ :=
      fun v a b d ↦ (h2P v a b d).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    have hJ4 := n77_s13_J4 hx0 h25' h90 c (abs_nonneg C2) h2P' h2E1
    have hJ5 := n77_s13_J5 hx0 h25' h90 hx4 c (abs_nonneg C2) h2P' h2E2
      (H := -(11 * π ^ 2 / 12 * Real.sin (arg x))) (κ := Real.cos εm) (L := 0) hcm le_rfl
      (fun y hy ↦ by
        rw [sub_zero, max_eq_right hy.le]
        have : c * (-y) * ρ ≤ 0.02 * Real.cos εm * y := by
          have := neg_abs_le c
          nlinarith [mul_pos hy hρ]
        have : Real.cos εm * y ≤ π * y * Real.cos (arg x) - 0.02 * Real.cos εm * y := by
          have h := mul_le_mul_of_nonneg_left hcosm hy.le
          nlinarith [mul_pos hy hcos]
        nlinarith [mul_nonneg (sq_nonneg y) hsin0])
    have hJ4' : ‖∫ y in (-(2 * π))..(-π), n77_s12_E0 x c ((0 : ℝ) + y * I) *
        (n77_s12_xi x ((0 : ℝ) + y * I) / (1 + n77_s12_xi x ((0 : ℝ) + y * I)))‖ ≤
        2 * π * A2 * X := by
      refine hJ4.trans ?_
      have : Real.exp ((Ev - Cl2 (π / 3) * Real.cos (arg x)) / ρ) ≤ X :=
        hexpX _ (by rw [hδ]; nlinarith)
      calc 2 * A2 * Real.exp ((Ev - Cl2 (π / 3) * Real.cos (arg x)) / ρ) * π ≤
          2 * A2 * X * π := by gcongr
        _ = _ := by ring
    have hJ5' : ‖∫ s in Iic (0 : ℝ), n77_s12_E0 x c (s + ((-(2 * π) : ℝ) : ℂ) * I) *
        (n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I) /
          (1 + n77_s12_xi x (s + ((-(2 * π) : ℝ) : ℂ) * I)))‖ ≤
        2 * A2 / Real.cos εm * X := by
      refine hJ5.trans ?_
      have : Real.exp (-(11 * π ^ 2 / 12 * Real.sin (arg x)) / ρ) ≤ X :=
        Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by
          rw [hδ]; nlinarith [mul_nonneg hsin0 (sq_nonneg π)]) hρ.le)
      calc 2 * A2 * Real.exp (-(11 * π ^ 2 / 12 * Real.sin (arg x)) / ρ) *
            (0 + ρ / Real.cos εm) ≤ 2 * A2 * X * (1 / Real.cos εm) := by
            gcongr; rw [zero_add]; gcongr
        _ = _ := by ring
    have hT2 : ‖n77_s12_T2 x c‖ ≤ 2 * A2 / Real.cos εm * X + 2 * π * A2 * X := by
      rw [n77_s12_T2, norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [hB₀]
    have : 0 ≤ 2 * KP * X := by positivity
    nlinarith

set_option maxHeartbeats 2000000 in
-- the assembly with the exact main term
/-- **v281 Theorem 319 (1) for `N_c`**: for `0 < ε_max < 90°` and `C₀ ≥ 0`, uniformly for
`0 < arg x ≤ ε_max` and real `c` with `|c| ≤ C₀ log(1/|t|)`, as `|t| → 0`:
`N_c = κe^{iπc/3}exp(−i·Cl₂/t)(1 + O((1 + c²)|t|))`.

Scope: `t = −2πix`, `N_c = n74_d_N x c` (v120), `κ = 2^{1/2}3^{−1/4}`, `Cl₂ = Cl₂(π/3)`; the error
is stated as `‖N_c − main‖ ≤ K(1 + c²)|t|·|exp(−i·Cl₂/t)|` for `0 < |x| ≤ r₀`; one Laplace
integral along the straight axis piece of `L″` through `v₋` (the text's two half-integrals);
the contours of Lemma P389 are used for all `ε`, those of v120 Theorem 123 are not needed.
[formalises: v281 Theorem 319 (1 for N_c)] -/
theorem n77_s16_T319_N {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨K₁, r₁, hr₁, hT1⟩ := n77_s16_T1 hεm0 hεm hC₀
  obtain ⟨K₂, r₂, η, hr₂, hη, hR⟩ := n77_s16_rest hεm0 hεm
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  obtain ⟨T₁, hT₁, hlog⟩ := lhu_log_cube (C₀ := C₀ / η') (by positivity)
  set s₀ : ℝ := √(2 * π) / (2 * π * n74_d_κ) with hs₀
  set Kc : ℝ := 3 * s₀ * n74_d_κ * (|K₁| + |K₂|) + 2 * n74_d_κ with hKc
  refine ⟨Kc, min (min r₁ r₂) (min (T₁ / (2 * π)) (1 / (2 * π))),
    lt_min (lt_min hr₁ hr₂) (lt_min (by positivity) (by positivity)),
    fun x hx0 h0 h1 hxr c hc ↦ ?_⟩
  have hxr₁ : ‖x‖ ≤ r₁ := hxr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxr₂ : ‖x‖ ≤ r₂ := hxr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxT : ‖x‖ ≤ T₁ / (2 * π) := hxr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx1 : ‖x‖ ≤ 1 / (2 * π) := hxr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hxi : 0 < x.im := by
    rw [← Complex.norm_mul_sin_arg]
    exact mul_pos (norm_pos_iff.2 hx0)
      (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_div_two_pos]))
  set t : ℂ := -2 * π * I * x with ht_def
  have htn : ‖t‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖t‖ with hT
  have ht0 : t ≠ 0 := by simp [ht_def, hx0, Real.pi_ne_zero]
  have hT0 : 0 < T := norm_pos_iff.2 ht0
  have hTT : T ≤ T₁ := by rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxT
  have hT1' : T ≤ 1 := by rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hx1
  obtain ⟨-, hcT⟩ := n77_s16_abs_le hη'0 (min_le_right _ _) hT0 hT1' hc (hlog T hT0 hTT)
  have hcη : |c| * (2 * π * ‖x‖) ≤ η := by rw [← htn]; exact hcT.trans (min_le_left _ _)
  have hcT1 : |c| * T ≤ 1 := hcT.trans (min_le_right _ _)
  obtain ⟨R, hrep, hRb⟩ := hR x hx0 h0 h1 hxr₂ c hcη
  have hT1b := hT1 x hx0 h0 h1 hxr₁ c hc
  rw [← htn] at hRb
  change ‖_‖ ≤ Kc * (1 + c ^ 2) * T * ‖n74_d_fC x‖
  change ‖_‖ ≤ K₁ * (1 + c ^ 2) * (T * √T) * _ at hT1b
  -- the exact main term
  set V0 := n74_f_V (-n74_f_ws) with hV0
  set Aexp := π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2) - π * I / 2 -
    π ^ 2 / z7_t x with hAexp
  set Q := cexp (-Aexp) * (2 * π * z9_b x)⁻¹ * n77_s12_K x c with hQ
  set Mm := (-I) * cexp (-(c * n74_f_ws)) * (((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x *
    cexp (V0 / t)) with hMm
  set q : ℂ := 1 / 48 + c / 2 with hq
  set E := n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x with hEdef
  have hQMm : Q * Mm = E * cexp (t * q) := by
    rw [hQ, hMm, hAexp, hEdef, hq, ht_def, n77_s12_K]
    exact n74_f_main_term2 hxi c
  have hN : n74_d_N x c = Q * (n77_s12_T1 x c + R) := by
    calc n74_d_N x c = cexp (-Aexp) * (cexp Aexp * n74_d_N x c) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      _ = Q * (n77_s12_T1 x c + R) := by rw [hrep, hQ]; ring
  have hsplit : n74_d_N x c - E =
      Q * ((n77_s12_T1 x c - Mm) + R) + E * (cexp (t * q) - 1) := by
    rw [hN, mul_sub, ← hQMm]; ring
  -- sizes
  have hMn : ‖Mm‖ = 2 * π * n74_d_κ * √‖x‖ * ‖cexp (V0 / t)‖ := by
    have hb : ‖z9_b x‖ = √‖x‖ := by
      rw [← n74_f_norm_b_sq hxi, Real.sqrt_sq (norm_nonneg _)]
    have h1' : ‖cexp (-(c * n74_f_ws))‖ = 1 := by rw [Complex.norm_exp]; simp [n74_f_ws]
    rw [hMm, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, h1', hb,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  have hsq : √T * ‖cexp (V0 / t)‖ = s₀ * ‖Mm‖ := by
    rw [hMn, hs₀, htn, Real.sqrt_mul (by positivity)]
    field_simp
  have hqn : ‖t * q‖ ≤ (1 / 48 + |c| / 2) * T := by
    rw [norm_mul, mul_comm]
    gcongr
    refine (norm_add_le _ _).trans ?_
    simp
  have htqn : ‖t * q‖ ≤ 1 := hqn.trans (by nlinarith)
  have hE1 : ‖cexp (t * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans Real.exp_one_lt_three.le)
  have hE2 : ‖cexp (t * q) - 1‖ ≤ 2 * ((1 / 48 + |c| / 2) * T) :=
    (Complex.norm_exp_sub_one_le htqn).trans (by linarith)
  have hEn : ‖E‖ = n74_d_κ * ‖n74_d_fC x‖ := by
    have : ‖cexp (π * I * c / 3)‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hEdef, norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_fC x‖) := by
    rw [← norm_mul, hQMm, norm_mul, hEn]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le (norm_nonneg (n74_d_fC x)))
    linarith
  have hfC := norm_nonneg (n74_d_fC x)
  have hin : ‖(n77_s12_T1 x c - Mm) + R‖ ≤
      (|K₁| + |K₂|) * (1 + c ^ 2) * T * (s₀ * ‖Mm‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [← hsq]
    have h1c : (1 : ℝ) ≤ 1 + c ^ 2 := by nlinarith [sq_nonneg c]
    have hEn0 := norm_nonneg (cexp (V0 / t))
    have hTs := Real.sqrt_nonneg T
    have a1 : K₁ * (1 + c ^ 2) * (T * √T) * ‖cexp (V0 / t)‖ ≤
        |K₁| * (1 + c ^ 2) * T * (√T * ‖cexp (V0 / t)‖) := by
      have : K₁ ≤ |K₁| := le_abs_self _
      have h0' : 0 ≤ (1 + c ^ 2) * T * (√T * ‖cexp (V0 / t)‖) := by positivity
      nlinarith
    have a2 : K₂ * (T * √T) * ‖cexp (V0 / t)‖ ≤
        |K₂| * (1 + c ^ 2) * T * (√T * ‖cexp (V0 / t)‖) := by
      have : K₂ ≤ |K₂| := le_abs_self _
      have h0' : 0 ≤ T * (√T * ‖cexp (V0 / t)‖) := by positivity
      have h0'' : 0 ≤ |K₂| * T * (√T * ‖cexp (V0 / t)‖) := by positivity
      nlinarith
    nlinarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul Q, norm_mul E, hEn]
  have hcq : 2 * ((1 / 48 + |c| / 2) * T) ≤ 2 * (1 + c ^ 2) * T := by
    have := n77_s15_abs_le_sq (c := c)
    nlinarith
  have hA0 : 0 ≤ (|K₁| + |K₂|) * (1 + c ^ 2) * T * s₀ := by positivity
  calc ‖Q‖ * ‖(n77_s12_T1 x c - Mm) + R‖ + n74_d_κ * ‖n74_d_fC x‖ * ‖cexp (t * q) - 1‖
      ≤ ‖Q‖ * ((|K₁| + |K₂|) * (1 + c ^ 2) * T * (s₀ * ‖Mm‖)) +
          n74_d_κ * ‖n74_d_fC x‖ * (2 * (1 + c ^ 2) * T) := by
        gcongr
        exact hE2.trans hcq
    _ = (|K₁| + |K₂|) * (1 + c ^ 2) * T * s₀ * (‖Q‖ * ‖Mm‖) +
          n74_d_κ * ‖n74_d_fC x‖ * (2 * (1 + c ^ 2) * T) := by ring
    _ ≤ (|K₁| + |K₂|) * (1 + c ^ 2) * T * s₀ * (3 * (n74_d_κ * ‖n74_d_fC x‖)) +
          n74_d_κ * ‖n74_d_fC x‖ * (2 * (1 + c ^ 2) * T) := by gcongr
    _ = Kc * (1 + c ^ 2) * T * ‖n74_d_fC x‖ := by rw [hKc]; ring

/-- **v281 Theorem 319 (1)**: for `0 < ε_max < 90°` and `C₀ > 0`, uniformly for
`0 < arg x ≤ ε_max` and real `c` with `|c| ≤ C₀ log(1/|t|)`, as `|t| → 0`:
`M_c = κe^{−iπc/3}exp(i·Cl₂/t)(1 + O((1 + c²)|t|))` and
`N_c = κe^{iπc/3}exp(−i·Cl₂/t)(1 + O((1 + c²)|t|))`.

Scope: notation of `n77_s15_T319_M` and `n77_s16_T319_N`; the errors are stated as
`‖M_c − main‖ ≤ K(1 + c²)|t|·|exp(i·Cl₂/t)|`, `‖N_c − main‖ ≤ K(1 + c²)|t|·|exp(−i·Cl₂/t)|`
for `0 < |x| ≤ r₀` (any `C₀ ≥ 0`).
[formalises: v281 Theorem 319 (1)] -/
theorem n77_s16_T319_1 {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ K r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ εm →
      ‖x‖ ≤ r₀ → ∀ c : ℝ, |c| ≤ C₀ * Real.log (1 / ‖n74_d_t x‖) →
        ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ ∧
        ‖n74_d_N x c - n74_d_κ * cexp (π * I * c / 3) * n74_d_fC x‖ ≤
          K * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by
  obtain ⟨K₁, r₁, hr₁, h₁⟩ := n77_s15_T319_M hεm0 hεm hC₀
  obtain ⟨K₂, r₂, hr₂, h₂⟩ := n77_s16_T319_N hεm0 hεm hC₀
  refine ⟨max K₁ K₂, min r₁ r₂, lt_min hr₁ hr₂, fun x hx0 h0 h1 hxr c hc ↦ ⟨?_, ?_⟩⟩
  · refine (h₁ x hx0 h0 h1 (hxr.trans (min_le_left _ _)) c hc).trans ?_
    have hN : 0 ≤ (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by positivity
    have := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hN
    linarith [show K₁ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      K₁ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring,
      show max K₁ K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ =
      max K₁ K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_eC x‖) by ring]
  · refine (h₂ x hx0 h0 h1 (hxr.trans (min_le_right _ _)) c hc).trans ?_
    have hN : 0 ≤ (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ := by positivity
    have := mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hN
    linarith [show K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ =
      K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖) by ring,
      show max K₁ K₂ * (1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖ =
      max K₁ K₂ * ((1 + c ^ 2) * ‖n74_d_t x‖ * ‖n74_d_fC x‖) by ring]

end MockTheta.N77
