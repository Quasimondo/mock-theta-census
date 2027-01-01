module

public import MockTheta.N77AF2Line
public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# v290 Lemma P412 (3), part 2: the line integrals do not depend on `θ`

Angles: `τ = ρe^{iφ}` and `θ` admissible (`n77_af2_Adm φ θ`: `0 < θ < π`, `|φ − θ| < π/2`,
`|2θ − φ| < π/2`). For admissible `θ₁ < θ₂` every `ϑ ∈ [θ₁, θ₂]` is admissible, and every point
`û = x ± (ae^{iθ₁} + ce^{iθ₂})` (`a, c ≥ 0`) of the closed double sector lies on the line
`x + e^{iϑ}ℝ` for some `ϑ ∈ [θ₁, θ₂]` (intermediate value theorem, `n77_af2_sector_pt`), hence in
`S^ϑ`. The factors `𝔅_ϑ` glue to one function `n77_af2_Bg` on `⋃_ϑ S^ϑ` by Lemma P412 (2)
(`n77_af2_Bg_eq`), holomorphic near every point of the double sector. With
`Re(z²/τ) ≥ κ(a + c)²/ρ`, `z = ae^{iθ₁} + ce^{iθ₂}`, the integrand is `O(e^{−(a+c)})` on the
sector, and `QSeries.Analytic.ray_rotate_of_sector_bound_exp` rotates both half lines
(`n77_af2_LI_rot`).
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189 MockTheta.N76

/-- `θ` is admissible for the direction `φ`. -/
def n77_af2_Adm (φ θ : ℝ) : Prop := 0 < θ ∧ θ < π ∧ |φ - θ| < π / 2 ∧ |2 * θ - φ| < π / 2

lemma n77_af2_Adm_mid {φ θ₁ θ₂ ϑ : ℝ} (h1 : n77_af2_Adm φ θ₁) (h2 : n77_af2_Adm φ θ₂)
    (hl : θ₁ ≤ ϑ) (hr : ϑ ≤ θ₂) : n77_af2_Adm φ ϑ := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  rw [abs_lt] at c1 d1 c2 d2
  refine ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩,
    abs_lt.2 ⟨by linarith, by linarith⟩⟩

lemma n77_af2_cos_pos {x : ℝ} (h : |x| < π / 2) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- Admissible `θ` puts `τ = ρe^{iφ}` into `U_θ`. -/
lemma n77_af2_U_of_Adm {ρ φ θ : ℝ} (hρ : 0 < ρ) (h : n77_af2_Adm φ θ) :
    (ρ * cexp (φ * I) : ℂ) ∈ n77_af2_U θ := by
  refine ⟨?_, ?_⟩
  · show 0 < (cexp (θ * I) / (ρ * cexp (φ * I))).re
    rw [n76_re_exp_div hρ]; exact div_pos (n77_af2_cos_pos h.2.2.1) hρ
  · show 0 < (cexp (((2 * θ : ℝ) : ℂ) * I) / (ρ * cexp (φ * I))).re
    rw [n76_re_exp_div hρ, show φ - 2 * θ = -(2 * θ - φ) by ring, Real.cos_neg]
    exact div_pos (n77_af2_cos_pos h.2.2.2) hρ

/-- `cos(φ − ϑ) ≥ min(cos(φ − θ₁), cos(φ − θ₂))` for `ϑ` between admissible `θ₁ ≤ θ₂`. -/
lemma n77_af2_cos_mid {φ θ₁ θ₂ ϑ : ℝ} (h1 : |φ - θ₁| < π / 2) (h2 : |φ - θ₂| < π / 2)
    (hl : θ₁ ≤ ϑ) (hr : ϑ ≤ θ₂) :
    min (Real.cos (φ - θ₁)) (Real.cos (φ - θ₂)) ≤ Real.cos (φ - ϑ) := by
  have hpi := Real.pi_pos
  rw [← Real.cos_abs (φ - ϑ), ← Real.cos_abs (φ - θ₁), ← Real.cos_abs (φ - θ₂)]
  rcases le_total (φ - ϑ) 0 with h | h
  · have e : |φ - ϑ| ≤ |φ - θ₂| := by
      rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; linarith
    exact (min_le_right _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith) e)
  · have e : |φ - ϑ| ≤ |φ - θ₁| := by
      rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; linarith
    exact (min_le_left _ _).trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith) e)

/-- `sin ϑ ≥ min(sin θ₁, sin θ₂)` for `0 < θ₁ ≤ ϑ ≤ θ₂ < π`. -/
lemma n77_af2_sin_mid {θ₁ θ₂ ϑ : ℝ} (h1 : 0 < θ₁) (h2 : θ₂ < π) (hl : θ₁ ≤ ϑ) (hr : ϑ ≤ θ₂) :
    min (Real.sin θ₁) (Real.sin θ₂) ≤ Real.sin ϑ := by
  have hpi := Real.pi_pos
  rcases le_total ϑ (π / 2) with h | h
  · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hl)
  · refine (min_le_right _ _).trans ?_
    rw [← Real.sin_pi_sub θ₂, ← Real.sin_pi_sub ϑ]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

/-- Every point of the closed double sector lies on a line `x + e^{iϑ}ℝ`, `ϑ ∈ [θ₁, θ₂]`. -/
lemma n77_af2_sector_pt {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ < π) (x : ℝ)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (s : ℝ) :
    ∃ ϑ ∈ Icc θ₁ θ₂,
      n52_rot_A ϑ ((x : ℂ) + s * ((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I))) = x := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun ϑ ↦ a * Real.sin (ϑ - θ₁) + c * Real.sin (ϑ - θ₂)
  have hg : Continuous g := by fun_prop
  have g1 : g θ₁ ≤ 0 := by
    simp only [g, sub_self, Real.sin_zero, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hc
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have g2 : 0 ≤ g θ₂ := by
    simp only [g, sub_self, Real.sin_zero, mul_zero, add_zero]
    exact mul_nonneg ha (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  obtain ⟨ϑ, hϑ, hg0⟩ := intermediate_value_Icc h12 hg.continuousOn ⟨g1, g2⟩
  refine ⟨ϑ, hϑ, ?_⟩
  have hs : 0 < Real.sin ϑ := Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2])
  simp only [g, Real.sin_sub] at hg0
  simp only [n52_rot_A, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, sub_zero, mul_zero, add_zero, zero_add]
  field_simp
  linear_combination s * hg0

/-- The glued factor `𝔅` on `⋃_{ϑ ∈ [θ₁, θ₂]} S^ϑ`. -/
def n77_af2_Bg (τ : ℂ) (θ₁ θ₂ : ℝ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ ϑ ∈ Icc θ₁ θ₂, w ∈ n76_Sphi ϑ then n48_fB τ h.choose w else 0

/-- The glued factor is `𝔅_ϑ` on `S^ϑ` (Lemma P412 (2)). -/
lemma n77_af2_Bg_eq {τ : ℂ} {θ₁ θ₂ : ℝ}
    (hH : ∀ ϑ ∈ Icc θ₁ θ₂, 0 < ϑ ∧ ϑ < π ∧ τ ∈ n77_af1_H ϑ) {ϑ : ℝ} (hϑ : ϑ ∈ Icc θ₁ θ₂)
    {w : ℂ} (hw : w ∈ n76_Sphi ϑ) : n77_af2_Bg τ θ₁ θ₂ w = n48_fB τ ϑ w := by
  have h : ∃ ϑ ∈ Icc θ₁ θ₂, w ∈ n76_Sphi ϑ := ⟨ϑ, hϑ, hw⟩
  rw [n77_af2_Bg, dif_pos h]
  obtain ⟨hm, hw'⟩ := h.choose_spec
  rcases lt_trichotomy h.choose ϑ with hl | he | hg
  · exact n77_af1_P412_two (hH _ hm).1 hl (hH _ hϑ).2.1 (hH _ hm).2.2 (hH _ hϑ).2.2 ⟨hw', hw⟩
  · rw [he]
  · exact (n77_af1_P412_two (hH _ hϑ).1 hg (hH _ hm).2.1 (hH _ hϑ).2.2 (hH _ hm).2.2
      ⟨hw, hw'⟩).symm

/-- The glued integrand. -/
def n77_af2_Fg (E : ℂ → ℂ) (τ : ℂ) (θ₁ θ₂ : ℝ) (w : ℂ) : ℂ :=
  cexp (I * (w - π / 2) / 2) * n76_sq w * n77_af2_Bg τ θ₁ θ₂ w * cexp (E w / τ)

lemma n77_af2_Fg_eq {E : ℂ → ℂ} {τ : ℂ} {θ₁ θ₂ : ℝ}
    (hH : ∀ ϑ ∈ Icc θ₁ θ₂, 0 < ϑ ∧ ϑ < π ∧ τ ∈ n77_af1_H ϑ) {ϑ : ℝ} (hϑ : ϑ ∈ Icc θ₁ θ₂)
    {w : ℂ} (hw : w ∈ n76_Sphi ϑ) : n77_af2_Fg E τ θ₁ θ₂ w = n77_af2_F E ϑ τ w := by
  rw [n77_af2_Fg, n77_af2_F, n77_af2_Bg_eq hH hϑ hw]

/-- Holomorphy of the integrand in `û ∈ S^θ`. -/
lemma n77_af2_F_diffw {E : ℂ → ℂ} (hE : n77_af2_Good E) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < π)
    {τ : ℂ} (hτ : τ ∈ n77_af1_H θ) {w : ℂ} (hw : w ∈ n76_Sphi θ) :
    DifferentiableAt ℂ (n77_af2_F E θ τ) w := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hO := (n76_S_open_convex (φ := θ)).1
  have hsq := (n76_sq_diff (φ := θ)).differentiableAt (hO.mem_nhds hw)
  have hB := (n76_jb_B_diff hτ hs).differentiableAt (hO.mem_nhds hw)
  have hEd := (hE.1 θ).differentiableAt (hO.mem_nhds hw)
  have h1 : DifferentiableAt ℂ (fun w ↦ cexp (I * (w - π / 2) / 2)) w := by fun_prop
  exact ((h1.mul hsq).mul hB).mul (hEd.div_const τ).cexp

/-- `((ae^{iθ₁} + ce^{iθ₂})²/(ρe^{iφ}))` has real part
`(a²cos(2θ₁ − φ) + 2ac·cos(θ₁ + θ₂ − φ) + c²cos(2θ₂ − φ))/ρ`. -/
lemma n77_af2_re_sq {ρ : ℝ} (hρ : 0 < ρ) (φ θ₁ θ₂ a c : ℝ) :
    ((((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)) ^ 2) / (ρ * cexp (φ * I))).re =
      (a ^ 2 * Real.cos (2 * θ₁ - φ) + 2 * a * c * Real.cos (θ₁ + θ₂ - φ) +
        c ^ 2 * Real.cos (2 * θ₂ - φ)) / ρ := by
  have e : (((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)) ^ 2) / (ρ * cexp (φ * I)) =
      ((a ^ 2 / ρ : ℝ) : ℂ) * cexp (((2 * θ₁ - φ : ℝ) : ℂ) * I) +
      ((2 * a * c / ρ : ℝ) : ℂ) * cexp (((θ₁ + θ₂ - φ : ℝ) : ℂ) * I) +
      ((c ^ 2 / ρ : ℝ) : ℂ) * cexp (((2 * θ₂ - φ : ℝ) : ℂ) * I) := by
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    push_cast
    simp only [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, two_mul]
    field_simp
    ring
  rw [e]
  simp only [add_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  field_simp

/-- The sector bound `‖𝔉_g(x ± (ae^{iθ₁} + ce^{iθ₂}))‖ ≤ Ce^{−(a+c)}`. -/
lemma n77_af2_sector_bound {E : ℂ → ℂ} (hE : n77_af2_Good E) {ρ φ θ₁ θ₂ : ℝ} (hρ : 0 < ρ)
    (h12 : θ₁ ≤ θ₂) (hA1 : n77_af2_Adm φ θ₁) (hA2 : n77_af2_Adm φ θ₂) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 2 * π) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ C : ℝ, ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      (∃ ϑ ∈ Icc θ₁ θ₂, (x : ℂ) + s * ((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)) ∈
        n76_Sphi ϑ) ∧
      ‖n77_af2_Fg E (ρ * cexp (φ * I)) θ₁ θ₂
        ((x : ℂ) + s * ((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)))‖ ≤
        C * Real.exp (-(1 * (a + c))) := by
  have hpi := Real.pi_pos
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hτn : ‖τ‖ = ρ := by
    rw [hτ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
  have hτ0 : τ ≠ 0 := by rw [← norm_ne_zero_iff, hτn]; exact hρ.ne'
  have hmid : ∀ ϑ ∈ Icc θ₁ θ₂, n77_af2_Adm φ ϑ := fun ϑ h ↦ n77_af2_Adm_mid hA1 hA2 h.1 h.2
  have hH : ∀ ϑ ∈ Icc θ₁ θ₂, 0 < ϑ ∧ ϑ < π ∧ τ ∈ n77_af1_H ϑ := fun ϑ h ↦
    ⟨(hmid ϑ h).1, (hmid ϑ h).2.1, (n77_af2_U_of_Adm hρ (hmid ϑ h)).1⟩
  set m := min (Real.sin θ₁) (Real.sin θ₂)
  have hm : 0 < m := lt_min (Real.sin_pos_of_pos_of_lt_pi hA1.1 hA1.2.1)
    (Real.sin_pos_of_pos_of_lt_pi hA2.1 hA2.2.1)
  set d := min x (2 * π - x)
  have hd : 0 < d := lt_min hx0 (by linarith)
  set ℓ := m * d
  have hℓ : 0 < ℓ := mul_pos hm hd
  set k₁ := min (Real.cos (φ - θ₁)) (Real.cos (φ - θ₂))
  have hk₁ : 0 < k₁ := lt_min (n77_af2_cos_pos hA1.2.2.1) (n77_af2_cos_pos hA2.2.2.1)
  set k₂ := min (Real.cos (2 * θ₁ - φ)) (min (Real.cos (θ₁ + θ₂ - φ)) (Real.cos (2 * θ₂ - φ)))
  have hk₂ : 0 < k₂ := by
    have c1 := n77_af2_cos_pos hA1.2.2.2
    have c3 := n77_af2_cos_pos hA2.2.2.2
    have c2 : 0 < Real.cos (θ₁ + θ₂ - φ) := by
      have d1 := abs_lt.1 hA1.2.2.2
      have d2 := abs_lt.1 hA2.2.2.2
      exact n77_af2_cos_pos (abs_lt.2 ⟨by linarith, by linarith⟩)
    exact lt_min c1 (lt_min c2 c3)
  set A := n77_af2_A (x : ℂ)
  set B := n77_af2_B (x : ℂ)
  have hA := n77_af2_A_nonneg (x : ℂ)
  have hB := n77_af2_B_nonneg (x : ℂ)
  set a₀ := k₁ / ρ
  have ha₀ : 0 < a₀ := div_pos hk₁ hρ
  set K := n48_fm ℓ ^ (-1 / 2 : ℝ) *
    (1 + 2 * n48_fcl ℓ / a₀ * Real.exp (2 * n48_fcl ℓ / a₀))
  have hK : 0 ≤ K := by
    have hc0 := (n48_fP268_c hℓ).1
    exact mul_nonneg (Real.rpow_nonneg (n48_fm_pos hℓ).le _) (add_nonneg zero_le_one
      (mul_nonneg (div_nonneg (by linarith) ha₀.le) (Real.exp_pos _).le))
  set b := k₂ / (4 * ρ)
  have hb : 0 < b := by positivity
  set L := A / ρ + 1
  refine ⟨K * Real.exp (B / ρ + L ^ 2 / (2 * b)), fun a c ha hc ↦ ?_⟩
  set y : ℂ := (a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)
  set w : ℂ := (x : ℂ) + s * y
  obtain ⟨ϑ, hϑ, hAx⟩ := n77_af2_sector_pt hA1.1 h12 hA2.2.1 x ha hc s
  have hsϑ : 0 < Real.sin ϑ :=
    Real.sin_pos_of_pos_of_lt_pi (hmid ϑ hϑ).1 (hmid ϑ hϑ).2.1
  have hS : w ∈ n76_Sphi ϑ := ⟨by rw [hAx]; exact hx0, by rw [hAx]; exact hx1⟩
  refine ⟨⟨ϑ, hϑ, hS⟩, ?_⟩
  rw [n77_af2_Fg_eq hH hϑ hS]
  obtain ⟨-, hl⟩ := n77_af1_line hsϑ hS
  have hle : ℓ ≤ n77_af1_ell ϑ w := by
    rw [n77_af1_ell, hAx]
    exact mul_le_mul_of_nonneg_right (n77_af2_sin_mid hA1.1 hA2.2.1 hϑ.1 hϑ.2) hd.le
  have hL : n48_fLine ℓ ϑ w := fun y k ↦ hle.trans (hl y k)
  have hw : ∀ k : ℤ, ℓ ≤ ‖w - 2 * π * k‖ := fun k ↦ by simpa using hL 0 k
  have haa : a₀ ≤ (cexp (ϑ * I) / τ).re := by
    rw [hτ, n76_re_exp_div hρ]
    exact div_le_div_of_nonneg_right (n77_af2_cos_mid hA1.2.2.1 hA2.2.2.1 hϑ.1 hϑ.2) hρ.le
  have hF := n77_af2_F_le E hℓ hw hL ha₀ haa
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hz : w - x = s * y := by simp only [w]; ring
  have hX : ((w - x) ^ 2 / τ).re = (a ^ 2 * Real.cos (2 * θ₁ - φ) +
      2 * a * c * Real.cos (θ₁ + θ₂ - φ) + c ^ 2 * Real.cos (2 * θ₂ - φ)) / ρ := by
    rw [hz, mul_pow, show (s : ℂ) ^ 2 = 1 by exact_mod_cast hs2, one_mul, hτ]
    exact n77_af2_re_sq hρ φ θ₁ θ₂ a c
  have hXk : k₂ * (a + c) ^ 2 / ρ ≤ ((w - x) ^ 2 / τ).re := by
    rw [hX]
    refine div_le_div_of_nonneg_right ?_ hρ.le
    have e1 : k₂ ≤ Real.cos (2 * θ₁ - φ) := min_le_left _ _
    have e2 : k₂ ≤ Real.cos (θ₁ + θ₂ - φ) := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : k₂ ≤ Real.cos (2 * θ₂ - φ) := (min_le_right _ _).trans (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left e1 (sq_nonneg a)
    have := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ 2 * a * c)
    have := mul_le_mul_of_nonneg_left e3 (sq_nonneg c)
    nlinarith
  have hX0 : 0 ≤ ((w - x) ^ 2 / τ).re := le_trans (by positivity) hXk
  have hyn : ‖w - x‖ ≤ a + c := by
    rw [hz, norm_mul]
    have : ‖(s : ℂ)‖ = 1 := by rcases hs with h | h <;> rw [h] <;> simp
    rw [this, one_mul]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc]
    ring
  have hph := hE.2 τ w x hτ0 hX0
  rw [hτn] at hph
  have hq := QSeries.Analytic.quad_abs_le (b := b) (L := L) (t := a + c) hb
  rw [abs_of_nonneg (by linarith)] at hq
  have hexp : (E w / τ).re ≤ B / ρ + L ^ 2 / (2 * b) + -(1 * (a + c)) := by
    have h1 : -(((w - x) ^ 2 / τ).re / 4) ≤ -(b * (a + c) ^ 2) := by
      have : b * (a + c) ^ 2 = k₂ * (a + c) ^ 2 / ρ / 4 := by simp only [b]; field_simp
      rw [this]; linarith
    have h2 : (A * ‖w - x‖ + B) / ρ ≤ A / ρ * (a + c) + B / ρ := by
      rw [add_div, mul_div_right_comm]
      gcongr
    have h3 : 0 ≤ b / 2 * (a + c) ^ 2 := by positivity
    simp only [L] at hq
    nlinarith
  calc ‖n77_af2_F E ϑ τ w‖ ≤ K * Real.exp ((E w / τ).re) := hF
    _ ≤ K * Real.exp (B / ρ + L ^ 2 / (2 * b) + -(1 * (a + c))) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- Rotation of one half line `x + sℝ₊e^{iθ}` (`s = ±1`) from `θ₁` to `θ₂`. -/
lemma n77_af2_ray_rot {E : ℂ → ℂ} (hE : n77_af2_Good E) {ρ φ θ₁ θ₂ : ℝ} (hρ : 0 < ρ)
    (h12 : θ₁ ≤ θ₂) (hA1 : n77_af2_Adm φ θ₁) (hA2 : n77_af2_Adm φ θ₂) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 2 * π) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∫ r in Ioi (0 : ℝ), n77_af2_F E θ₁ (ρ * cexp (φ * I))
        ((x : ℂ) + r * (s * cexp (θ₁ * I))) * (s * cexp (θ₁ * I)) =
      ∫ r in Ioi (0 : ℝ), n77_af2_F E θ₂ (ρ * cexp (φ * I))
        ((x : ℂ) + r * (s * cexp (θ₂ * I))) * (s * cexp (θ₂ * I)) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hmid : ∀ ϑ ∈ Icc θ₁ θ₂, n77_af2_Adm φ ϑ := fun ϑ h ↦ n77_af2_Adm_mid hA1 hA2 h.1 h.2
  have hH : ∀ ϑ ∈ Icc θ₁ θ₂, 0 < ϑ ∧ ϑ < π ∧ τ ∈ n77_af1_H ϑ := fun ϑ h ↦
    ⟨(hmid ϑ h).1, (hmid ϑ h).2.1, (n77_af2_U_of_Adm hρ (hmid ϑ h)).1⟩
  obtain ⟨C, hC⟩ := n77_af2_sector_bound hE hρ h12 hA1 hA2 hx0 hx1 hs
  have ept : ∀ a c : ℝ, (x : ℂ) + a * (s * cexp (θ₁ * I)) + c * (s * cexp (θ₂ * I)) =
      (x : ℂ) + s * ((a : ℂ) * cexp (θ₁ * I) + c * cexp (θ₂ * I)) := fun a c ↦ by ring
  have hd : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ (n77_af2_Fg E τ θ₁ θ₂)
      ((x : ℂ) + a * (s * cexp (θ₁ * I)) + c * (s * cexp (θ₂ * I))) := by
    intro a ha c hc
    rw [ept]
    obtain ⟨⟨ϑ, hϑ, hS⟩, -⟩ := hC a c ha hc
    have hO := (n76_S_open_convex (φ := ϑ)).1
    have hev : n77_af2_F E ϑ τ =ᶠ[𝓝 ((x : ℂ) + s * ((a : ℂ) * cexp (θ₁ * I) +
        c * cexp (θ₂ * I)))] n77_af2_Fg E τ θ₁ θ₂ := by
      filter_upwards [hO.mem_nhds hS] with w hw
      exact (n77_af2_Fg_eq hH hϑ hw).symm
    exact (n77_af2_F_diffw hE (hH ϑ hϑ).1 (hH ϑ hϑ).2.1 (hH ϑ hϑ).2.2 hS).congr_of_eventuallyEq
      hev.symm
  have hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → 0 ≤ a + c →
      ‖n77_af2_Fg E τ θ₁ θ₂ ((x : ℂ) + a * (s * cexp (θ₁ * I)) + c * (s * cexp (θ₂ * I)))‖ ≤
        C * Real.exp (-(1 * (a + c))) := fun a c ha hc _ ↦ by
    rw [ept]; exact (hC a c ha hc).2
  obtain ⟨-, -, heq⟩ := QSeries.Analytic.ray_rotate_of_sector_bound_exp hd one_pos hb
  have hray : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, n77_af2_Fg E τ θ₁ θ₂ ((x : ℂ) + r * (s * cexp (θ * I))) =
      n77_af2_F E θ τ ((x : ℂ) + r * (s * cexp (θ * I))) := by
    intro θ hθ r
    have e : (x : ℂ) + r * (s * cexp (θ * I)) = (x : ℂ) + ((r * s : ℝ) : ℂ) * cexp (θ * I) := by
      push_cast; ring
    rw [e]
    exact n77_af2_Fg_eq hH hθ (n77_af2_line_pt (hH θ hθ).1 (hH θ hθ).2.1 hx0 hx1 _).1
  simp only [hray θ₁ ⟨le_rfl, h12⟩, hray θ₂ ⟨h12, le_rfl⟩] at heq
  exact heq

/-- `∫_ℝ G = ∫_{ℝ₊} G(r) dr + ∫_{ℝ₊} G(−r) dr`. -/
lemma n77_af2_split {G : ℝ → ℂ} (hG : Integrable G) :
    ∫ l, G l = (∫ r in Ioi (0 : ℝ), G r) + ∫ r in Ioi (0 : ℝ), G (-r) := by
  have h := integral_comp_neg_Iic (0 : ℝ) (fun r ↦ G (-r))
  simp only [neg_neg, neg_zero] at h
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hG.integrableOn hG.integrableOn, add_comm,
    h]

/-- **θ-independence** of the line integral: for admissible `θ₁ ≤ θ₂` (`τ = ρe^{iφ}`),
`∫_{x+e^{iθ₁}ℝ} = ∫_{x+e^{iθ₂}ℝ}`. -/
theorem n77_af2_LI_rot {E : ℂ → ℂ} (hE : n77_af2_Good E) {ρ φ θ₁ θ₂ : ℝ} (hρ : 0 < ρ)
    (h12 : θ₁ ≤ θ₂) (hA1 : n77_af2_Adm φ θ₁) (hA2 : n77_af2_Adm φ θ₂) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 2 * π) :
    n77_af2_LI E x θ₁ (ρ * cexp (φ * I)) = n77_af2_LI E x θ₂ (ρ * cexp (φ * I)) := by
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have key : ∀ θ, n77_af2_Adm φ θ → n77_af2_LI E x θ τ =
      (∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + r * ((1 : ℝ) * cexp (θ * I))) *
        ((1 : ℝ) * cexp (θ * I))) -
      ∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + r * ((-1 : ℝ) * cexp (θ * I))) *
        ((-1 : ℝ) * cexp (θ * I)) := by
    intro θ hθ
    have hU := n77_af2_U_of_Adm hρ hθ
    have hint := (n77_af2_LI_diff hE hθ.1 hθ.2.1 hx0 hx1).1 τ hU
    rw [n77_af2_LI, n77_af2_split hint]
    have e1 : (∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + r * ((1 : ℝ) * cexp (θ * I))) *
        ((1 : ℝ) * cexp (θ * I))) =
        ∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + r * cexp (θ * I)) * cexp (θ * I) := by
      simp only [ofReal_one, one_mul]
    have e2 : (∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + r * ((-1 : ℝ) * cexp (θ * I))) *
        ((-1 : ℝ) * cexp (θ * I))) =
        -∫ r in Ioi (0 : ℝ), n77_af2_F E θ τ ((x : ℂ) + ((-r : ℝ) : ℂ) * cexp (θ * I)) *
          cexp (θ * I) := by
      rw [← integral_neg]; congr 1; funext r; push_cast; ring_nf
    rw [e1, e2, sub_neg_eq_add]
  rw [key θ₁ hA1, key θ₂ hA2, n77_af2_ray_rot hE hρ h12 hA1 hA2 hx0 hx1 (Or.inl rfl),
    n77_af2_ray_rot hE hρ h12 hA1 hA2 hx0 hx1 (Or.inr rfl)]

end MockTheta.N77
