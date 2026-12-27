module

public import MockTheta.N77S13C
import Mathlib.Tactic

/-!
# v281 Lemma P389 (3a), (3b): uniform bounds for `c = −r/2 ≤ 0`

Notation of `MockTheta.N77S13C`: `ρ = |t| = 2π|x|`, `ε = arg x`, `a = rρ`,
`Z = exp(Cl₂(π/3)cos ε/ρ)`, `g(u) = sup_{y ≥ 0}(uy/2 − I₂(y))` (`n77_s10_g`).

* `n77_s13_P389_3a` (tagged, `25° ≤ ε ≤ 45°`): `|M_{−r/2}| + |N_{−r/2}| ≤ CZ` for
  `0 ≤ r ≤ a₁(ε)/ρ`, `a₁(ε) = π/(2cos ε)`. On `Γ₋` (and the horizontal part of `L″`) the
  exponent is `≤ E_v − Cl₂cos ε + Ay − sin ε·I₂(y)`, `A = a/2 − (π/3)cos ε`, by
  `Im V(w₊ − y) ≥ πy/3` (`n77_s13_ImV_ge`), and `sin ε·g(2A₊/sin ε) ≤ (3/2)A₊²/sin ε + A₊ln 2
  ≤ 0.668 < Cl₂cos ε − 0.03`;
* `n77_s13_P389_3b` (tagged, `45° < ε ≤ ε_max`): `|M_{−r/2}| + |N_{−r/2}| ≤
  Cρ^{−1/2}(1 + a)Z·exp(max(0, −2Cl₂cos ε + sin ε·g(a/sin ε))/ρ)` for all `r ≥ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N74 MockTheta.N46

lemma n77_s13_exp_neg_le {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) : Real.exp (-δ / ρ) ≤ ρ / δ := by
  rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (div_pos hρ hδ), inv_div]
  linarith [Real.add_one_le_exp (δ / ρ)]

lemma n77_s13_Wexp (ε ρ δ : ℝ) (hρ : 0 < ρ) :
    Real.exp (-(π ^ 2 / 12) * Real.sin ε / ρ) *
      Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - δ) / ρ) =
      Real.exp (Cl2 (π / 3) * Real.cos ε / ρ) * Real.exp (-δ / ρ) := by
  rw [← Real.exp_add, ← Real.exp_add, n77_s11_E_vm]
  congr 1; field_simp; ring

lemma n77_s13_ReV (y : ℝ) :
    (n74_f_V (-(y : ℂ) + n74_f_ws)).re = π ^ 2 / 12 - n77_s10_I2 y := by
  have e : n77_s10_V (-(y : ℂ) + n77_s10_wp) = n74_f_V (-(y : ℂ) + n74_f_ws) := rfl
  rw [n77_s10_I2, e]; ring

/-- The `Γ₋` exponent for (3b). -/
lemma n77_s13_exp1_b {ε a y : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 2) (hs : 0 < Real.sin ε)
    (ha : 0 ≤ a) (hy : 0 < y) :
    n77_s11_E ε (n74_f_V (-(y : ℂ) + n74_f_ws)) + a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) +
        (-(2 * Cl2 (π / 3) * Real.cos ε) + Real.sin ε * n77_s10_g (a / Real.sin ε))) -
        Real.sin ε / 2 * max 0 (y - (a / Real.sin ε + 2)) := by
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have h1a := n77_s11_P389_1a.2 ε h0 h1 (-y) (by linarith)
  rw [show (((-y : ℝ)) : ℂ) + n74_f_ws = -(y : ℂ) + n74_f_ws by push_cast; ring,
    abs_of_neg (by linarith), neg_neg] at h1a
  have hmin : 0 ≤ 0.3374 * Real.cos ε * min ((-y) ^ 2) y := by
    have : 0 ≤ min ((-y) ^ 2) y := le_min (by positivity) hy.le
    positivity
  have henv := n77_s13_env (u := a / Real.sin ε) (div_nonneg ha hs.le) hy.le
  have hws := n77_s11_E_ws ε
  have hvm := n77_s11_E_vm ε
  have key : a * y / 2 = Real.sin ε * (a / Real.sin ε * y / 2) := by field_simp
  have := mul_le_mul_of_nonneg_left henv hs.le
  nlinarith

/-- The piece-2 exponent for (3b) (`π² sin ε ≥ Cl₂ cos ε`). -/
lemma n77_s13_exp5_b {ε a y : ℝ} (hs : 0 < Real.sin ε) (hc : 0 ≤ Real.cos ε)
    (hcs : Cl2 (π / 3) * Real.cos ε ≤ π ^ 2 * Real.sin ε) (ha : 0 ≤ a) (hy : 0 < y) :
    (-(π * y * Real.cos ε) - 11 * π ^ 2 / 12 * Real.sin ε - y ^ 2 / 4 * Real.sin ε) +
        a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) +
        (-(2 * Cl2 (π / 3) * Real.cos ε) + Real.sin ε * n77_s10_g (a / Real.sin ε))) -
        Real.sin ε / 2 * max 0 (y - (a / Real.sin ε + 2)) := by
  have henv := n77_s13_env (u := a / Real.sin ε) (div_nonneg ha hs.le) hy.le
  have hI := n77_s13_I2_le hy.le
  have hvm := n77_s11_E_vm ε
  have key : a * y / 2 = Real.sin ε * (a / Real.sin ε * y / 2) := by field_simp
  have := mul_le_mul_of_nonneg_left henv hs.le
  have := mul_le_mul_of_nonneg_left hI hs.le
  have : 0 ≤ π * y * Real.cos ε := by have := Real.pi_pos; positivity
  nlinarith

/-- `cos(π/4) = sin(π/4) = √2/2 ≥ 0.7071`. -/
lemma n77_s13_sqrt2 : 0.7071 ≤ √2 / 2 ∧ √2 / 2 ≤ 0.7072 := by
  have h2a : 1.4142 ≤ √2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2b : √2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor <;> linarith

/-- On `0 ≤ ε ≤ 45°`: `sin²ε ≤ ½ ≤ cos²ε`, `cos ε ≥ 0.7071`. -/
lemma n77_s13_trig45 {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 4) :
    0 ≤ Real.sin ε ∧ Real.sin ε ^ 2 ≤ 1 / 2 ∧ 1 / 2 ≤ Real.cos ε ^ 2 ∧ 0.7071 ≤ Real.cos ε := by
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hsin45 : Real.sin ε ≤ √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  have hcos45 : √2 / 2 ≤ Real.cos ε := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hsq : Real.sin ε ^ 2 ≤ 1 / 2 := by
    have := mul_le_mul hsin45 hsin45 hs0 (by positivity); nlinarith
  have hsc := Real.sin_sq_add_cos_sq ε
  obtain ⟨hq1, -⟩ := n77_s13_sqrt2
  exact ⟨hs0, hsq, by linarith, by linarith⟩

/-- If `A = a/2 − (π/3)cos ε > 0`, `a ≤ π/(2cos ε)`, `0 ≤ ε ≤ 45°`: `A ≤ 0.37025`, `sin ε ≥ ½`. -/
lemma n77_s13_A_facts {ε a : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ π / 4)
    (ha1 : a ≤ π / (2 * Real.cos ε)) (hA : 0 < a / 2 - π / 3 * Real.cos ε) :
    a / 2 - π / 3 * Real.cos ε ≤ 0.37025 ∧ 1 / 2 ≤ Real.sin ε := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d4
  obtain ⟨hs0, hsq, hcq, hc⟩ := n77_s13_trig45 h0 h1
  have hcpos : 0 < Real.cos ε := by linarith
  have hac : a * Real.cos ε ≤ π / 2 := by
    rw [le_div_iff₀ (by linarith)] at ha1; linarith
  set A := a / 2 - π / 3 * Real.cos ε
  have eA : A * Real.cos ε = a * Real.cos ε / 2 - π / 3 * Real.cos ε ^ 2 := by
    simp only [A]; ring
  have hpc := mul_le_mul_of_nonneg_left hcq hpi.le
  have hAc : A * Real.cos ε ≤ π / 12 := by rw [eA]; linarith
  have hA1 : A ≤ π / 12 / Real.cos ε := by rw [le_div_iff₀ hcpos]; exact hAc
  have hA2 : π / 12 / Real.cos ε ≤ π / 12 / 0.7071 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hc
  have hA3 : π / 12 / 0.7071 ≤ 0.37025 := by rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨by linarith, ?_⟩
  have h3 : π * Real.cos ε ^ 2 ≤ π * (3 / 4) := by
    have : 0 < A * Real.cos ε := mul_pos hA hcpos
    rw [eA] at this; linarith
  have hc34 : Real.cos ε ^ 2 ≤ 3 / 4 := le_of_mul_le_mul_left h3 hpi
  have hsc := Real.sin_sq_add_cos_sq ε
  have : (1 / 2 : ℝ) ^ 2 ≤ Real.sin ε ^ 2 := by linarith
  exact (sq_le_sq₀ (by norm_num) hs0).1 this

/-- The margin of (3a): `(3/2)A₊²/sin ε + A₊ ln 2 ≤ Cl₂ cos ε − 0.03`. -/
lemma n77_s13_margin_a {ε a : ℝ} (h0 : 5 * π / 36 ≤ ε) (h1 : ε ≤ π / 4)
    (ha1 : a ≤ π / (2 * Real.cos ε)) :
    3 / 2 * max (a / 2 - π / 3 * Real.cos ε) 0 ^ 2 / Real.sin ε +
        Real.log 2 * max (a / 2 - π / 3 * Real.cos ε) 0 ≤
      Real.cos ε * Cl2 (π / 3) - 0.03 := by
  have hpi := Real.pi_pos
  obtain ⟨hs0, hsq, hcq, hc⟩ := n77_s13_trig45 (by linarith) h1
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  have hcCl : 0.7071 ≤ Real.cos ε * Cl2 (π / 3) := by nlinarith
  rcases le_total (a / 2 - π / 3 * Real.cos ε) 0 with hA | hA
  · rw [max_eq_right hA]; norm_num; linarith
  · rw [max_eq_left hA]
    rcases hA.eq_or_lt with hA0 | hA0
    · rw [← hA0]; norm_num; linarith
    obtain ⟨hA1, hs2⟩ := n77_s13_A_facts (by linarith) h1 ha1 hA0
    set A := a / 2 - π / 3 * Real.cos ε
    have hl2 := Real.log_two_lt_d9
    have hA2 : A ^ 2 ≤ 0.37025 ^ 2 := pow_le_pow_left₀ hA hA1 2
    have h3 : 3 / 2 * A ^ 2 / Real.sin ε ≤ 3 * A ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 3 * A ^ 2)
      linarith
    have h4 : Real.log 2 * A ≤ 0.6931471808 * 0.37025 :=
      mul_le_mul hl2.le hA1 hA (by norm_num)
    norm_num at hA2 h4 ⊢
    linarith

/-- The `Γ₋` exponent for (3a): with `A = a/2 − (π/3)cos ε`, `u = 2max(A, 0)/sin ε`. -/
lemma n77_s13_exp1_a {ε a y : ℝ} (h0 : 5 * π / 36 ≤ ε) (h1 : ε ≤ π / 4) (ha : 0 ≤ a)
    (ha1 : a ≤ π / (2 * Real.cos ε)) (hy : 0 < y) :
    n77_s11_E ε (n74_f_V (-(y : ℂ) + n74_f_ws)) + a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.03) - Real.sin ε / 2 *
        max 0 (y - (2 * max (a / 2 - π / 3 * Real.cos ε) 0 / Real.sin ε + 2)) := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d4
  have hs25 := n77_s11_sin_cos_25.1
  have hs : 0.42 ≤ Real.sin ε := hs25.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0)
  have hcos45 : √2 / 2 ≤ Real.cos ε := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  have hsin45 : Real.sin ε ≤ √2 / 2 := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h1
  obtain ⟨hq1, hq2⟩ := n77_s13_sqrt2
  have hc : 0.7071 ≤ Real.cos ε := by linarith
  have hsc := Real.sin_sq_add_cos_sq ε
  set A := a / 2 - π / 3 * Real.cos ε
  set Ap := max A 0
  have hAp0 : 0 ≤ Ap := le_max_right _ _
  set u := 2 * Ap / Real.sin ε
  have hu0 : 0 ≤ u := by positivity
  -- the height on `Γ₋`
  have hIm := n77_s13_ImV_ge hy.le
  have hRe := n77_s13_ReV y
  have hE : n77_s11_E ε (n74_f_V (-(y : ℂ) + n74_f_ws)) ≤
      Real.sin ε * (π ^ 2 / 12 - n77_s10_I2 y) - Real.cos ε * (π * y / 3) := by
    rw [n77_s11_E, hRe]
    have := mul_le_mul_of_nonneg_left hIm (by linarith : 0 ≤ Real.cos ε)
    linarith
  have hvm := n77_s11_E_vm ε
  have henv := n77_s13_env hu0 hy.le
  have hsu : Real.sin ε * (u * y / 2) = Ap * y := by simp only [u]; field_simp
  have hAy : A * y ≤ Ap * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le
  have hg := n77_s13_g_le hu0
  have hgs : Real.sin ε * n77_s10_g u ≤ 3 / 2 * Ap ^ 2 / Real.sin ε + Real.log 2 * Ap := by
    have := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ Real.sin ε)
    have e : Real.sin ε * (3 / 8 * u ^ 2 + Real.log 2 / 2 * u) =
        3 / 2 * Ap ^ 2 / Real.sin ε + Real.log 2 * Ap := by simp only [u]; field_simp; ring
    linarith
  have hmargin : 3 / 2 * Ap ^ 2 / Real.sin ε + Real.log 2 * Ap ≤
      Real.cos ε * Cl2 (π / 3) - 0.03 := n77_s13_margin_a h0 h1 ha1
  have hmax := mul_le_mul_of_nonneg_left henv (by linarith : 0 ≤ Real.sin ε)
  have hAy' : a * y / 2 = A * y + π / 3 * Real.cos ε * y := by simp only [A]; ring
  rw [mul_sub, mul_sub] at hmax
  linarith

/-- The piece-2 exponent for (3a). -/
lemma n77_s13_exp5_a {ε a y : ℝ} (h0 : 5 * π / 36 ≤ ε) (h1 : ε ≤ π / 4) (ha : 0 ≤ a)
    (ha1 : a ≤ π / (2 * Real.cos ε)) (hy : 0 < y) :
    (-(π * y * Real.cos ε) - 11 * π ^ 2 / 12 * Real.sin ε - y ^ 2 / 4 * Real.sin ε) +
        a * y / 2 ≤
      (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.7) - π / 2 * Real.cos ε * max 0 (y - 0) := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos45 : √2 / 2 ≤ Real.cos ε := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  obtain ⟨hq1, hq2⟩ := n77_s13_sqrt2
  have hc : 0.7071 ≤ Real.cos ε := by linarith
  have hCl := MockTheta.N53.n53_vv_Cl2_pos
  have hvm := n77_s11_E_vm ε
  rw [sub_zero, max_eq_right hy.le]
  have hac : a * Real.cos ε ≤ π / 2 := by
    rw [le_div_iff₀ (by linarith)] at ha1; linarith
  -- `a/2 ≤ (π/2)cos ε` from `2cos²ε ≥ 1`
  have ha2 : a / 2 ≤ π / 2 * Real.cos ε := by
    obtain ⟨-, -, hcq, -⟩ := n77_s13_trig45 (by linarith) h1
    have : a * Real.cos ε ≤ π * Real.cos ε ^ 2 := by nlinarith
    have hcpos : 0 < Real.cos ε := by linarith
    have : a ≤ π * Real.cos ε := by nlinarith
    linarith
  have := mul_le_mul_of_nonneg_right ha2 hy.le
  have : 0 ≤ y ^ 2 / 4 * Real.sin ε := by positivity
  have : 0 ≤ Real.sin ε * (π ^ 2 / 12) := by positivity
  have : 0 ≤ 11 * π ^ 2 / 12 * Real.sin ε := by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
-- the final arithmetic has many `nlinarith` calls
/-- **v281 Lemma P389 (3a)** on `25° ≤ ε ≤ 45°`: there are `C, r₀ > 0` such that for
`5π/36 ≤ arg x ≤ π/4`, `0 < |x| ≤ r₀` and all real `0 ≤ r ≤ a₁(ε)/ρ` (`ρ = 2π|x|`,
`a₁(ε) = π/(2cos ε)`): `|M_{−r/2}| + |N_{−r/2}| ≤ C·exp(Cl₂(π/3)cos ε/ρ)`.

Scope: `M_c`, `N_c` as in v118/v120 (`cM`, `n74_d_N`), on the contours `Γ` and
`L″ ∪ Λ_L ∪ Λ_R` of Lemma P389 (1), (2), so only `ε ≥ 25°` (the text's range `0 < ε ≤ 45°` also
uses the v118/v120 contours below `25°`, not formalised); `r` real; the text's constant
`C_g = 0.635` is replaced by `C_g = Cl₂(π/3)` (`n77_s13_ImV_ge`), with margin `0.03` in place of
the text's `0.42`.
[formalises: v281 Lemma P389 (3a on 25° ≤ ε ≤ 45°)] -/
theorem n77_s13_P389_3a :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 5 * π / 36 ≤ arg x → arg x ≤ π / 4 → ‖x‖ ≤ r₀ →
      ∀ r : ℝ, 0 ≤ r → r * (2 * π * ‖x‖) ≤ π / (2 * Real.cos (arg x)) →
        ‖cM x (-(r / 2))‖ + ‖n74_d_N x (-(r / 2))‖ ≤
          C * Real.exp (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  obtain ⟨B, r₀, hB, hr₀, hM⟩ := n77_s13_master (εm := π / 4) (by positivity) (by linarith)
  refine ⟨400 * B, min r₀ (1 / (2 * π)), lt_min hr₀ (by positivity), fun x hx0 h0 h1 hx r hr
    hra ↦ ?_⟩
  have hxr : ‖x‖ ≤ r₀ := hx.trans (min_le_left _ _)
  have hρdef : 2 * π * ‖x‖ ≤ 1 := by
    have := hx.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  set ρ := 2 * π * ‖x‖
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  set ε := arg x
  set a := r * ρ
  have ha : 0 ≤ a := by positivity
  have hs25 := n77_s11_sin_cos_25.1
  have hs : 0.42 ≤ Real.sin ε := hs25.trans
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0)
  have hcos45 : √2 / 2 ≤ Real.cos ε := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
  obtain ⟨hq1, hq2⟩ := n77_s13_sqrt2
  have hc : 0.7071 ≤ Real.cos ε := by linarith
  set A := a / 2 - π / 3 * Real.cos ε
  set u := 2 * max A 0 / Real.sin ε
  have hcr : -(r / 2) ≤ 0 := by linarith
  have hcy : ∀ y : ℝ, -(r / 2) * (-y) * ρ = a * y / 2 := fun y ↦ by simp only [a]; ring
  have hκ₁ : 0 < Real.sin ε / 2 := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hκ₅ : 0 < π / 2 * Real.cos ε := by positivity
  have h := hM x hx0 h0 h1 hxr (-(r / 2)) hcr (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.03)
    (Real.sin ε / 2) (u + 2) (n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.7) (π / 2 * Real.cos ε) 0
    hκ₁ (by linarith) hκ₅ le_rfl
    (fun y hy ↦ by rw [hcy]; exact n77_s13_exp1_a h0 h1 ha hra hy)
    (fun y hy ↦ by rw [hcy]; exact n77_s13_exp5_a h0 h1 ha hra hy)
  refine h.trans ?_
  -- arithmetic
  set Z := Real.exp (Cl2 (π / 3) * Real.cos ε / ρ)
  set W := Real.exp (-(π ^ 2 / 12) * Real.sin ε / ρ)
  have hZ : 0 < Z := Real.exp_pos _
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hsρ1 : √ρ ≤ 1 := Real.sqrt_le_one.2 hρdef
  have e1 := n77_s13_Wexp ε ρ 0.03 hρ
  have e2 := n77_s13_Wexp ε ρ 0.7 hρ
  have e3 := n77_s13_Wexp ε ρ (0.13 * Real.cos ε) hρ
  have e4 := n77_s13_Wexp ε ρ 0 hρ
  rw [sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at e4
  have d1 := n77_s13_exp_neg_le (δ := 0.03) (by norm_num) hρ
  have d2 : Real.exp (-0.7 / ρ) ≤ Real.exp (-0.03 / ρ) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) hρ.le)
  have d3 : Real.exp (-(0.13 * Real.cos ε) / ρ) ≤ Real.exp (-0.03 / ρ) :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by nlinarith) hρ.le)
  -- the length factors
  have hAp : max A 0 ≤ 0.371 := by
    rcases le_total A 0 with hA | hA
    · rw [max_eq_right hA]; norm_num
    · rw [max_eq_left hA]
      rcases hA.eq_or_lt with hA0 | hA0
      · rw [← hA0]; norm_num
      have := (n77_s13_A_facts (by linarith) h1 hra hA0).1
      simp only [A]; linarith
  have hL1 : u + 2 + ρ / (Real.sin ε / 2) ≤ 9 := by
    have : u ≤ 2 * 0.371 / 0.42 := by
      simp only [u]; gcongr
    have : ρ / (Real.sin ε / 2) ≤ 1 / (0.42 / 2) := by gcongr
    norm_num at *; linarith
  have hL5 : 0 + ρ / (π / 2 * Real.cos ε) ≤ 1 := by
    rw [zero_add, div_le_one hκ₅]
    have := Real.pi_gt_three; nlinarith
  have hW : 0 ≤ W := (Real.exp_pos _).le
  set D := Real.exp (-0.03 / ρ)
  have hD0 : 0 ≤ D := (Real.exp_pos _).le
  have hDρ : D / √ρ ≤ 1 / 0.03 := by
    rw [div_le_iff₀ hsρ]
    calc D ≤ ρ / 0.03 := d1
      _ = √ρ * √ρ / 0.03 := by rw [Real.mul_self_sqrt hρ.le]
      _ ≤ 1 / 0.03 * √ρ := by rw [div_mul_eq_mul_div, one_mul]; gcongr; nlinarith
  calc B / √ρ * W * (Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.03) / ρ) *
        (u + 2 + ρ / (Real.sin ε / 2)) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.7) / ρ) *
          (0 + ρ / (π / 2 * Real.cos ε)) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))
      = B / √ρ * ((W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.03) / ρ)) *
        (u + 2 + ρ / (Real.sin ε / 2)) +
        (W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.7) / ρ)) *
          (0 + ρ / (π / 2 * Real.cos ε)) +
        W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * (W * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))) := by ring
    _ = B / √ρ * ((Z * D) * (u + 2 + ρ / (Real.sin ε / 2)) +
        (Z * Real.exp (-0.7 / ρ)) * (0 + ρ / (π / 2 * Real.cos ε)) +
        Z * Real.exp (-(0.13 * Real.cos ε) / ρ) + √ρ * Z) := by
        rw [e1, e2, e3, e4]
    _ ≤ B / √ρ * ((Z * D) * 9 + (Z * D) * 1 + Z * D + √ρ * Z) := by
        gcongr
    _ = B * Z * (11 * (D / √ρ) + √ρ / √ρ) := by ring
    _ = B * Z * (11 * (D / √ρ) + 1) := by rw [div_self hsρ.ne']
    _ ≤ B * Z * (11 * (1 / 0.03) + 1) := by gcongr
    _ ≤ 400 * B * Z := by
        have : 0 ≤ B * Z := by positivity
        nlinarith

-- the final arithmetic has many `nlinarith` calls
set_option maxHeartbeats 1000000 in
-- the final arithmetic has many `nlinarith` calls
/-- **v281 Lemma P389 (3b)**: for `0 < ε_max < 90°` there are `C, r₀ > 0` such that for
`45° < arg x ≤ ε_max`, `0 < |x| ≤ r₀` and all real `r ≥ 0` (`ρ = 2π|x|`, `a = rρ`):
`|M_{−r/2}| + |N_{−r/2}| ≤ Cρ^{−1/2}(1 + a)·exp(Cl₂(π/3)cos ε/ρ)·
exp(max(0, −2Cl₂(π/3)cos ε + sin ε·g(a/sin ε))/ρ)`, `g(u) = sup_{y ≥ 0}(uy/2 − I₂(y))`.

Scope: `M_c`, `N_c` as in v118/v120 (`cM`, `n74_d_N`), on the contours of Lemma P389 (1), (2)
(`n77_s12_M_rep`, `n77_s12_deform`); `r` real.
[formalises: v281 Lemma P389 (3b)] -/
theorem n77_s13_P389_3b {εm : ℝ} (hεm0 : 0 < εm) (hεm : εm < π / 2) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → π / 4 < arg x → arg x ≤ εm → ‖x‖ ≤ r₀ →
      ∀ r : ℝ, 0 ≤ r →
        ‖cM x (-(r / 2))‖ + ‖n74_d_N x (-(r / 2))‖ ≤
          C / √(2 * π * ‖x‖) * (1 + r * (2 * π * ‖x‖)) *
            Real.exp (Cl2 (π / 3) * Real.cos (arg x) / (2 * π * ‖x‖)) *
            Real.exp (max 0 (-(2 * Cl2 (π / 3) * Real.cos (arg x)) + Real.sin (arg x) *
              n77_s10_g (r * (2 * π * ‖x‖) / Real.sin (arg x))) / (2 * π * ‖x‖)) := by
  have hpi := Real.pi_pos
  obtain ⟨B, r₀, hB, hr₀, hM⟩ := n77_s13_master hεm0 hεm
  refine ⟨12 * B, min r₀ (1 / (2 * π)), lt_min hr₀ (by positivity), fun x hx0 h0 h1 hx r hr ↦ ?_⟩
  have hxr : ‖x‖ ≤ r₀ := hx.trans (min_le_left _ _)
  have hρdef : 2 * π * ‖x‖ ≤ 1 := by
    have := hx.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  set ρ := 2 * π * ‖x‖
  have hρ : 0 < ρ := n77_s13_rho_pos hx0
  set ε := arg x
  set a := r * ρ
  have ha : 0 ≤ a := by positivity
  have h90 : ε ≤ π / 2 := by linarith
  have hsin45 : √2 / 2 ≤ Real.sin ε := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) h0.le
  obtain ⟨hq1, hq2⟩ := n77_s13_sqrt2
  have hs : 0.7071 ≤ Real.sin ε := by linarith
  have hc : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h90⟩
  have hc1 : Real.cos ε ≤ 1 := Real.cos_le_one _
  have hCl := MockTheta.N53.n53_vv_Cl2_le
  have hcs : Cl2 (π / 3) * Real.cos ε ≤ π ^ 2 * Real.sin ε := by
    have := Real.pi_gt_three
    have : Cl2 (π / 3) * Real.cos ε ≤ 1.01496 := by
      have := MockTheta.N53.n53_vv_Cl2_pos; nlinarith
    nlinarith
  set G := -(2 * Cl2 (π / 3) * Real.cos ε) + Real.sin ε * n77_s10_g (a / Real.sin ε)
  set L := a / Real.sin ε + 2
  have hcr : -(r / 2) ≤ 0 := by linarith
  have hcy : ∀ y : ℝ, -(r / 2) * (-y) * ρ = a * y / 2 := fun y ↦ by simp only [a]; ring
  have hκ : 0 < Real.sin ε / 2 := by linarith
  have hL0 : 0 ≤ L := by positivity
  have h := hM x hx0 (by linarith) h1 hxr (-(r / 2)) hcr
    (n77_s11_E ε (n74_f_V (-n74_f_ws)) + G) (Real.sin ε / 2) L
    (n77_s11_E ε (n74_f_V (-n74_f_ws)) + G) (Real.sin ε / 2) L hκ hL0 hκ hL0
    (fun y hy ↦ by rw [hcy]; exact n77_s13_exp1_b (by linarith) h90 (by linarith) ha hy)
    (fun y hy ↦ by rw [hcy]; exact n77_s13_exp5_b (by linarith) hc hcs ha hy)
  refine h.trans ?_
  set Z := Real.exp (Cl2 (π / 3) * Real.cos ε / ρ)
  set W := Real.exp (-(π ^ 2 / 12) * Real.sin ε / ρ)
  set Mx := Real.exp (max 0 G / ρ)
  have hZ : 0 < Z := Real.exp_pos _
  have hMx : 1 ≤ Mx := Real.one_le_exp (div_nonneg (le_max_left _ _) hρ.le)
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ
  have hsρ1 : √ρ ≤ 1 := Real.sqrt_le_one.2 hρdef
  have e1 := n77_s13_Wexp ε ρ (-G) hρ
  rw [sub_neg_eq_add, neg_neg] at e1
  have e3 := n77_s13_Wexp ε ρ (0.13 * Real.cos ε) hρ
  have e4 := n77_s13_Wexp ε ρ 0 hρ
  rw [sub_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at e4
  have d1 : Real.exp (G / ρ) ≤ Mx :=
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) hρ.le)
  have d3 : Real.exp (-(0.13 * Real.cos ε) / ρ) ≤ Mx := by
    refine le_trans ?_ hMx
    exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hρ.le)
  have hLk : L + ρ / (Real.sin ε / 2) ≤ 5 * (1 + a) := by
    have hinv : 1 / Real.sin ε ≤ 1.5 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have : a / Real.sin ε ≤ 1.5 * a := by
      rw [div_eq_mul_one_div]; nlinarith
    have : ρ / (Real.sin ε / 2) ≤ 3 := by
      rw [div_div_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    simp only [L]; linarith
  calc B / √ρ * W * (Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) + G) / ρ) *
        (L + ρ / (Real.sin ε / 2)) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) + G) / ρ) * (L + ρ / (Real.sin ε / 2)) +
        Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))
      = B / √ρ * (2 * (W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) + G) / ρ)) *
        (L + ρ / (Real.sin ε / 2)) +
        W * Real.exp ((n77_s11_E ε (n74_f_V (-n74_f_ws)) - 0.13 * Real.cos ε) / ρ) +
        √ρ * (W * Real.exp (n77_s11_E ε (n74_f_V (-n74_f_ws)) / ρ))) := by ring
    _ = B / √ρ * (2 * (Z * Real.exp (G / ρ)) * (L + ρ / (Real.sin ε / 2)) +
        Z * Real.exp (-(0.13 * Real.cos ε) / ρ) + √ρ * Z) := by
        rw [e1, e3, e4]
    _ ≤ B / √ρ * (2 * (Z * Mx) * (5 * (1 + a)) + Z * Mx + 1 * (Z * Mx)) := by
        gcongr
        · nlinarith
    _ ≤ B / √ρ * (12 * ((1 + a) * (Z * Mx))) := by
        gcongr
        have : 0 ≤ Z * Mx := by positivity
        nlinarith
    _ = _ := by ring

end MockTheta.N77
