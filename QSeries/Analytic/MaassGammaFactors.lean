module

public import QSeries.Analytic.MaassLFunction
import Mathlib.Tactic

/-!
# Gamma factors for the period functions of Maass forms

With `ν = s − 1/2`:

* `maassAlpha s ρ = π^{−s} Γ((ρ+1)/2) / Γ(ρ/2 − ν)` and
  `maassBeta s ρ = π^{1−s} Γ(ρ/2) / Γ(ρ/2 + 1/2 − ν)`
  turn the Mellin transform `M_ν` of `K_ν` into `Γ(ρ)` (`maassAlpha_mul_besselKMellin`,
  `maassBeta_mul_besselKMellin`, by the duplication formula);
* `maassC0 s ρ = i sin(πs) π^{−s−1} Γ((ρ+1)/2) Γ((2s−ρ+1)/2)` and
  `maassC1 s ρ = sin(πs) π^{−s} Γ(ρ/2) Γ((2s−ρ)/2)` satisfy, for `0 < Re ρ < 2 Re s`,
  `e^{iπρ/2} α(ρ) − e^{−iπ(2s−ρ)/2} α(2s−ρ) = c₀(ρ)` and three similar identities
  (`maassC0_eq_upper`, `maassC1_eq_upper`, `maassC0_eq_lower`, `maassC1_eq_lower`);
* bounds: `norm_gammaRatio_le` (polynomial growth of `Γ(ρ/2+b)/Γ(ρ/2+c)` in vertical strips of
  `Re ρ > 0`) and `norm_maassC0_le`, `norm_maassC1_le` (decay `e^{−(π/2−1/16)|Im ρ|}` in vertical
  strips of `0 < Re ρ < 2 Re s`).
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open Complex Set Filter Topology
open scoped Real

/-- `α(ρ) = π^{−s} Γ((ρ+1)/2) / Γ(ρ/2 − s + 1/2)`. -/
def maassAlpha (s ρ : ℂ) : ℂ :=
  (π : ℂ) ^ (-s) * Gamma ((ρ + 1) / 2) * (Gamma (ρ / 2 - s + 1 / 2))⁻¹

/-- `β(ρ) = π^{1−s} Γ(ρ/2) / Γ(ρ/2 + 1 − s)`. -/
def maassBeta (s ρ : ℂ) : ℂ :=
  (π : ℂ) ^ (1 - s) * Gamma (ρ / 2) * (Gamma (ρ / 2 + 1 - s))⁻¹

/-- `c₀(ρ) = i sin(πs) π^{−s} π^{−1} Γ((ρ+1)/2) Γ((2s−ρ+1)/2)`. -/
def maassC0 (s ρ : ℂ) : ℂ :=
  I * sin (π * s) * (π : ℂ) ^ (-s) / π * Gamma ((ρ + 1) / 2) * Gamma ((2 * s - ρ + 1) / 2)

/-- `c₁(ρ) = sin(πs) π^{1−s} π^{−1} Γ(ρ/2) Γ((2s−ρ)/2)`. -/
def maassC1 (s ρ : ℂ) : ℂ :=
  sin (π * s) * (π : ℂ) ^ (1 - s) / π * Gamma (ρ / 2) * Gamma ((2 * s - ρ) / 2)

/-! ### Holomorphy -/

lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z fun m h ↦ by
    have : z.re = -(m : ℝ) := by rw [h]; simp
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

theorem differentiableAt_maassAlpha (s : ℂ) {ρ : ℂ} (hρ : 0 < ρ.re) :
    DifferentiableAt ℂ (maassAlpha s) ρ := by
  have h1 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((ρ + 1) / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun ρ : ℂ ↦ (Gamma (ρ / 2 - s + 1 / 2))⁻¹) ρ :=
    (differentiable_one_div_Gamma _).comp ρ (by fun_prop)
  exact ((differentiableAt_const _).mul h1).mul h2

theorem differentiableAt_maassBeta (s : ℂ) {ρ : ℂ} (hρ : 0 < ρ.re) :
    DifferentiableAt ℂ (maassBeta s) ρ := by
  have h1 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma (ρ / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun ρ : ℂ ↦ (Gamma (ρ / 2 + 1 - s))⁻¹) ρ :=
    (differentiable_one_div_Gamma _).comp ρ (by fun_prop)
  exact ((differentiableAt_const _).mul h1).mul h2

theorem differentiableAt_maassC0 (s : ℂ) {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    DifferentiableAt ℂ (maassC0 s) ρ := by
  have g1 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((ρ + 1) / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  have g2 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((2 * s - ρ + 1) / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  exact ((differentiableAt_const _).mul g1).mul g2

theorem differentiableAt_maassC1 (s : ℂ) {ρ : ℂ} (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    DifferentiableAt ℂ (maassC1 s) ρ := by
  have g1 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma (ρ / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  have g2 : DifferentiableAt ℂ (fun ρ : ℂ ↦ Gamma ((2 * s - ρ) / 2)) ρ :=
    (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp ρ (by fun_prop)
  exact ((differentiableAt_const _).mul g1).mul g2

/-! ### Relation with the Mellin transform of `K_ν` -/

lemma two_cpow_mul (a b : ℂ) (h : a + b = -(s - 1 / 2) - 1) :
    (2 : ℂ) ^ a * (2 : ℂ) ^ b = (2 : ℂ) ^ (-(s - 1 / 2)) * (1 / 2) := by
  rw [← cpow_add _ _ two_ne_zero, h, cpow_sub _ _ two_ne_zero, cpow_one]; ring

lemma pi_cpow_mul_sqrt (s : ℂ) : (π : ℂ) ^ (-s) * ((√π : ℝ) : ℂ) = (π : ℂ) ^ (-(s - 1 / 2)) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le, ← cpow_add _ _ (ofReal_ne_zero.2
    Real.pi_ne_zero)]
  congr 1; push_cast; ring

lemma two_pi_cpow (z : ℂ) : ((2 * π : ℝ) : ℂ) ^ z = (2 : ℂ) ^ z * (π : ℂ) ^ z := by
  rw [ofReal_mul, mul_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le]; simp

/-- `α(ρ) M_ν(ρ − ν) = ½ (2π)^{−ν} Γ(ρ)` for `Re ρ > max(0, 2 Re s − 1)`. -/
theorem maassAlpha_mul_besselKMellin (s : ℂ) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : 0 < (ρ / 2 - s + 1 / 2).re) :
    maassAlpha s ρ * besselKMellin (s - 1 / 2) (ρ - (s - 1 / 2)) =
      1 / 2 * ((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ := by
  have hG := Gamma_ne_zero_of_re_pos h2
  have hd := Gamma_mul_Gamma_add_half (ρ / 2)
  rw [show ρ / 2 + 1 / 2 = (ρ + 1) / 2 by ring, show 2 * (ρ / 2) = ρ by ring] at hd
  have e1 : (ρ - (s - 1 / 2) + (s - 1 / 2)) / 2 = ρ / 2 := by ring
  have e2 : (ρ - (s - 1 / 2) - (s - 1 / 2)) / 2 = ρ / 2 - s + 1 / 2 := by ring
  rw [maassAlpha, besselKMellin, e1, e2, two_pi_cpow]
  have h2c := two_cpow_mul (s := s) (ρ - (s - 1 / 2) - 2) (1 - ρ) (by ring)
  have hπ := pi_cpow_mul_sqrt s
  calc (π : ℂ) ^ (-s) * Gamma ((ρ + 1) / 2) * (Gamma (ρ / 2 - s + 1 / 2))⁻¹ *
        (2 ^ (ρ - (s - 1 / 2) - 2) * Gamma (ρ / 2) * Gamma (ρ / 2 - s + 1 / 2))
      = (π : ℂ) ^ (-s) * 2 ^ (ρ - (s - 1 / 2) - 2) * (Gamma (ρ / 2) * Gamma ((ρ + 1) / 2)) *
          ((Gamma (ρ / 2 - s + 1 / 2))⁻¹ * Gamma (ρ / 2 - s + 1 / 2)) := by ring
    _ = (π : ℂ) ^ (-s) * ((√π : ℝ) : ℂ) * (2 ^ (ρ - (s - 1 / 2) - 2) * 2 ^ (1 - ρ)) *
          Gamma ρ := by rw [hd, inv_mul_cancel₀ hG]; ring
    _ = _ := by rw [hπ, h2c]; ring

/-- `β(ρ) M_ν(ρ − ν + 1) = π (2π)^{−ν} Γ(ρ)` for `Re ρ > max(0, 2 Re s − 2)`. -/
theorem maassBeta_mul_besselKMellin (s : ℂ) {ρ : ℂ} (h1 : 0 < ρ.re)
    (h2 : 0 < (ρ / 2 + 1 - s).re) :
    maassBeta s ρ * besselKMellin (s - 1 / 2) (ρ - (s - 1 / 2) + 1) =
      π * ((2 * π : ℝ) : ℂ) ^ (-(s - 1 / 2)) * Gamma ρ := by
  have hG := Gamma_ne_zero_of_re_pos h2
  have hd := Gamma_mul_Gamma_add_half (ρ / 2)
  rw [show ρ / 2 + 1 / 2 = (ρ + 1) / 2 by ring, show 2 * (ρ / 2) = ρ by ring] at hd
  have e1 : (ρ - (s - 1 / 2) + 1 + (s - 1 / 2)) / 2 = (ρ + 1) / 2 := by ring
  have e2 : (ρ - (s - 1 / 2) + 1 - (s - 1 / 2)) / 2 = ρ / 2 + 1 - s := by ring
  rw [maassBeta, besselKMellin, e1, e2, two_pi_cpow]
  have hπ := pi_cpow_mul_sqrt s
  have hπ1 : (π : ℂ) ^ (1 - s) = π * (π : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ (ofReal_ne_zero.2 Real.pi_ne_zero), cpow_one]
  have h22 : (2 : ℂ) ^ (ρ - (s - 1 / 2) + 1 - 2) = 2 * 2 ^ (ρ - (s - 1 / 2) - 2) := by
    rw [show ρ - (s - 1 / 2) + 1 - 2 = (ρ - (s - 1 / 2) - 2) + 1 by ring,
      cpow_add _ _ two_ne_zero, cpow_one]; ring
  have h2c' := two_cpow_mul (s := s) (ρ - (s - 1 / 2) - 2) (1 - ρ) (by ring)
  calc (π : ℂ) ^ (1 - s) * Gamma (ρ / 2) * (Gamma (ρ / 2 + 1 - s))⁻¹ *
        (2 ^ (ρ - (s - 1 / 2) + 1 - 2) * Gamma ((ρ + 1) / 2) * Gamma (ρ / 2 + 1 - s))
      = π * 2 * (π : ℂ) ^ (-s) * 2 ^ (ρ - (s - 1 / 2) - 2) *
          (Gamma (ρ / 2) * Gamma ((ρ + 1) / 2)) *
          ((Gamma (ρ / 2 + 1 - s))⁻¹ * Gamma (ρ / 2 + 1 - s)) := by rw [hπ1, h22]; ring
    _ = π * 2 * ((π : ℂ) ^ (-s) * ((√π : ℝ) : ℂ)) *
          (2 ^ (ρ - (s - 1 / 2) - 2) * 2 ^ (1 - ρ)) * Gamma ρ := by
          rw [hd, inv_mul_cancel₀ hG]; ring
    _ = _ := by rw [hπ, h2c']; ring

/-! ### Product forms and the four identities -/

/-- `1/Γ(z) = Γ(1 − z) sin(πz)/π` for `Re z < 1`. -/
lemma inv_Gamma_eq {z : ℂ} (hz : z.re < 1) :
    (Gamma z)⁻¹ = Gamma (1 - z) * sin (π * z) / π := by
  by_cases hs : sin (π * z) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    have hz' : z = k := by
      have := Real.pi_ne_zero
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 this
      field_simp at hk
      linear_combination hk
    have hk0 : k ≤ 0 := by
      have : z.re = k := by rw [hz']; simp
      have : (k : ℝ) < 1 := by linarith
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hk0
    have : z = -(n : ℂ) := by rw [hz', hn]; push_cast; ring
    have hs' : sin (π * -(n : ℂ)) = 0 := by rw [← this]; exact hs
    rw [this, Gamma_neg_nat_eq_zero, hs']
    simp
  · have h := Gamma_mul_Gamma_one_sub z
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hG : Gamma z ≠ 0 := by
      intro h0; rw [h0, zero_mul] at h
      exact (div_ne_zero hπ hs) h.symm
    field_simp
    rw [h, mul_comm z (π : ℂ)]
    field_simp

lemma trig_upper0 (x y : ℂ) :
    cexp (x * I) * cos (x - y) - cexp ((x - y) * I) * cos x = I * sin y := by
  simp only [Complex.cos, Complex.sin, neg_mul, Complex.exp_neg, sub_mul, Complex.exp_sub]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma trig_upper1 (x y : ℂ) :
    cexp (x * I) * sin (y - x) + cexp ((x - y) * I) * sin x = sin y := by
  simp only [Complex.cos, Complex.sin, neg_mul, Complex.exp_neg, sub_mul, Complex.exp_sub]
  field_simp
  ring

lemma trig_lower0 (x y : ℂ) :
    -(cexp (-(x * I)) * cos (x - y)) + cexp ((y - x) * I) * cos x = I * sin y := by
  simp only [Complex.cos, Complex.sin, neg_mul, Complex.exp_neg, sub_mul, Complex.exp_sub]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma trig_lower1 (x y : ℂ) :
    cexp (-(x * I)) * sin (y - x) + cexp ((y - x) * I) * sin x = sin y := by
  simp only [Complex.cos, Complex.sin, neg_mul, Complex.exp_neg, sub_mul, Complex.exp_sub]
  field_simp
  ring

section strip

variable {s ρ : ℂ}

lemma maassAlpha_prod (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    maassAlpha s ρ = (π : ℂ) ^ (-s) / π * Gamma ((ρ + 1) / 2) * Gamma ((2 * s - ρ + 1) / 2) *
      cos (π * ρ / 2 - π * s) := by
  rw [maassAlpha, inv_Gamma_eq (by simp; linarith),
    show 1 - (ρ / 2 - s + 1 / 2) = (2 * s - ρ + 1) / 2 by ring,
    show (π : ℂ) * (ρ / 2 - s + 1 / 2) = (π * ρ / 2 - π * s) + π / 2 by ring, sin_add_pi_div_two]
  ring

lemma maassAlpha_refl_prod (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    maassAlpha s (2 * s - ρ) = (π : ℂ) ^ (-s) / π * Gamma ((ρ + 1) / 2) *
      Gamma ((2 * s - ρ + 1) / 2) * cos (π * ρ / 2) := by
  rw [maassAlpha, inv_Gamma_eq (by simp; linarith),
    show 1 - ((2 * s - ρ) / 2 - s + 1 / 2) = (ρ + 1) / 2 by ring,
    show (π : ℂ) * ((2 * s - ρ) / 2 - s + 1 / 2) = π / 2 - π * ρ / 2 by ring,
    sin_pi_div_two_sub]
  ring

lemma maassBeta_prod (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    maassBeta s ρ = (π : ℂ) ^ (1 - s) / π * Gamma (ρ / 2) * Gamma ((2 * s - ρ) / 2) *
      sin (π * s - π * ρ / 2) := by
  rw [maassBeta, inv_Gamma_eq (by simp; linarith),
    show 1 - (ρ / 2 + 1 - s) = (2 * s - ρ) / 2 by ring,
    show (π : ℂ) * (ρ / 2 + 1 - s) = π - (π * s - π * ρ / 2) by ring, sin_pi_sub]
  ring

lemma maassBeta_refl_prod (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    maassBeta s (2 * s - ρ) = (π : ℂ) ^ (1 - s) / π * Gamma (ρ / 2) * Gamma ((2 * s - ρ) / 2) *
      sin (π * ρ / 2) := by
  rw [maassBeta, inv_Gamma_eq (by simp; linarith),
    show 1 - ((2 * s - ρ) / 2 + 1 - s) = ρ / 2 by ring,
    show (π : ℂ) * ((2 * s - ρ) / 2 + 1 - s) = π - π * ρ / 2 by ring, sin_pi_sub]
  ring

/-- `e^{iπρ/2} α(ρ) − e^{−iπ(2s−ρ)/2} α(2s−ρ) = c₀(ρ)`. -/
theorem maassC0_eq_upper (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    cexp (π * ρ / 2 * I) * maassAlpha s ρ -
      cexp (-(π * (2 * s - ρ) / 2) * I) * maassAlpha s (2 * s - ρ) = maassC0 s ρ := by
  rw [maassAlpha_prod h1 h2, maassAlpha_refl_prod h1 h2, maassC0]
  have := trig_upper0 (π * ρ / 2) (π * s)
  rw [show -(π * (2 * s - ρ) / 2) * I = (π * ρ / 2 - π * s) * I by ring]
  linear_combination ((π : ℂ) ^ (-s) / π * Gamma ((ρ + 1) / 2) *
    Gamma ((2 * s - ρ + 1) / 2)) * this

/-- `e^{iπρ/2} β(ρ) + e^{−iπ(2s−ρ)/2} β(2s−ρ) = c₁(ρ)`. -/
theorem maassC1_eq_upper (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    cexp (π * ρ / 2 * I) * maassBeta s ρ +
      cexp (-(π * (2 * s - ρ) / 2) * I) * maassBeta s (2 * s - ρ) = maassC1 s ρ := by
  rw [maassBeta_prod h1 h2, maassBeta_refl_prod h1 h2, maassC1]
  have := trig_upper1 (π * ρ / 2) (π * s)
  rw [show -(π * (2 * s - ρ) / 2) * I = (π * ρ / 2 - π * s) * I by ring]
  linear_combination ((π : ℂ) ^ (1 - s) / π * Gamma (ρ / 2) * Gamma ((2 * s - ρ) / 2)) * this

/-- `−e^{−iπρ/2} α(ρ) + e^{iπ(2s−ρ)/2} α(2s−ρ) = c₀(ρ)`. -/
theorem maassC0_eq_lower (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    -(cexp (-(π * ρ / 2 * I)) * maassAlpha s ρ) +
      cexp (π * (2 * s - ρ) / 2 * I) * maassAlpha s (2 * s - ρ) = maassC0 s ρ := by
  rw [maassAlpha_prod h1 h2, maassAlpha_refl_prod h1 h2, maassC0]
  have := trig_lower0 (π * ρ / 2) (π * s)
  rw [show π * (2 * s - ρ) / 2 * I = (π * s - π * ρ / 2) * I by ring]
  linear_combination ((π : ℂ) ^ (-s) / π * Gamma ((ρ + 1) / 2) *
    Gamma ((2 * s - ρ + 1) / 2)) * this

/-- `e^{−iπρ/2} β(ρ) + e^{iπ(2s−ρ)/2} β(2s−ρ) = c₁(ρ)`. -/
theorem maassC1_eq_lower (h1 : 0 < ρ.re) (h2 : ρ.re < 2 * s.re) :
    cexp (-(π * ρ / 2 * I)) * maassBeta s ρ +
      cexp (π * (2 * s - ρ) / 2 * I) * maassBeta s (2 * s - ρ) = maassC1 s ρ := by
  rw [maassBeta_prod h1 h2, maassBeta_refl_prod h1 h2, maassC1]
  have := trig_lower1 (π * ρ / 2) (π * s)
  rw [show π * (2 * s - ρ) / 2 * I = (π * s - π * ρ / 2) * I by ring]
  linear_combination ((π : ℂ) ^ (1 - s) / π * Gamma (ρ / 2) * Gamma ((2 * s - ρ) / 2)) * this

end strip

/-! ### Bounds -/

/-- `1/Γ(a) = (a)_n / Γ(a + n)` whenever `Re(a + n) > 0`. -/
lemma inv_Gamma_eq_prod (a : ℂ) (n : ℕ) (h : 0 < (a + n).re) :
    (Gamma a)⁻¹ = (∏ k ∈ Finset.range n, (a + k)) * (Gamma (a + n))⁻¹ := by
  by_cases hz : ∀ k ∈ Finset.range n, a + k ≠ 0
  · have hrec : ∀ m ≤ n, Gamma (a + m) = (∏ k ∈ Finset.range m, (a + k)) * Gamma a := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, show a + ((m + 1 : ℕ) : ℂ) = (a + m) + 1 by push_cast; ring,
          Gamma_add_one _ (hz m (Finset.mem_range.2 (by omega))), ih (by omega)]
        ring
    have hn := hrec n le_rfl
    have hG : Gamma (a + n) ≠ 0 := Gamma_ne_zero_of_re_pos h
    have hP : (∏ k ∈ Finset.range n, (a + k)) ≠ 0 := Finset.prod_ne_zero_iff.2 hz
    rw [hn] at hG ⊢
    have hGa : Gamma a ≠ 0 := right_ne_zero_of_mul hG
    field_simp
  · push_neg at hz
    obtain ⟨k, hk, hk0⟩ := hz
    have ha : a = -(k : ℂ) := by linear_combination hk0
    rw [ha, Gamma_neg_nat_eq_zero, inv_zero, Finset.prod_eq_zero hk (by rw [← ha]; exact hk0),
      zero_mul]

/-- `Γ(ρ/2 + b)/Γ(ρ/2 + c)` grows at most polynomially in vertical strips of `Re ρ > 0`. -/
theorem norm_gammaRatio_le (b c : ℂ) (hb : 0 ≤ b.re) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) :
    ∃ K : ℝ, ∃ m : ℕ, ∀ ρ : ℂ, x₁ ≤ ρ.re → ρ.re ≤ x₂ →
      ‖Gamma (ρ / 2 + b) * (Gamma (ρ / 2 + c))⁻¹‖ ≤ K * (1 + |ρ.im|) ^ m := by
  set n : ℕ := ⌈|c.re|⌉₊ + 1
  have hn : |c.re| < n := by
    have := Nat.le_ceil |c.re|; simp only [n]; push_cast; linarith
  obtain ⟨K, m, hK⟩ := norm_Gamma_add_div_le (b - c - n) (x₁ := x₁ / 2 + c.re + n)
    (x₂ := x₂ / 2 + c.re + n) (y₁ := x₁ / 2 + b.re)
    (by linarith [neg_abs_le c.re]) (by linarith)
  set L : ℝ := x₂ / 2 + |c.re| + n + |c.im| + 1
  refine ⟨L ^ n * (K * (1 + |c.im|) ^ m), n + m, fun ρ h1 h2 ↦ ?_⟩
  have hx₂ : 0 < x₂ := by linarith
  set a := ρ / 2 + c
  have ha : 0 < (a + n).re := by
    simp only [a, add_re, div_re, natCast_re]; norm_num; linarith [neg_abs_le c.re]
  rw [inv_Gamma_eq_prod a n ha]
  have hrat := hK (a + n) (by simp [a]; linarith) (by simp [a]; linarith)
    (by simp [a]; linarith)
  rw [show a + n + (b - c - n) = ρ / 2 + b by simp only [a]; ring] at hrat
  have him : |(a + n).im| = |ρ.im / 2 + c.im| := by simp [a]
  have h1im : 1 + |(a + n).im| ≤ (1 + |c.im|) * (1 + |ρ.im|) := by
    rw [him]
    have := abs_add_le (ρ.im / 2) c.im
    rw [abs_div, abs_two] at this
    nlinarith [abs_nonneg ρ.im, abs_nonneg c.im]
  have hprod : ‖∏ k ∈ Finset.range n, (a + k)‖ ≤ (L * (1 + |ρ.im|)) ^ n := by
    rw [norm_prod]
    calc ∏ k ∈ Finset.range n, ‖a + k‖ ≤ ∏ _k ∈ Finset.range n, L * (1 + |ρ.im|) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
          have hk' : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.1 hk).le
          calc ‖a + k‖ ≤ |(a + k).re| + |(a + k).im| := norm_le_abs_re_add_abs_im _
            _ ≤ (x₂ / 2 + |c.re| + n) + (|ρ.im| + |c.im|) := by
                gcongr
                · rw [show (a + k).re = ρ.re / 2 + c.re + k by simp [a]]
                  rw [abs_le]; constructor <;> linarith [neg_abs_le c.re, le_abs_self c.re]
                · rw [show (a + k).im = ρ.im / 2 + c.im by simp [a]]
                  calc |ρ.im / 2 + c.im| ≤ |ρ.im / 2| + |c.im| := abs_add_le _ _
                    _ ≤ |ρ.im| + |c.im| := by
                        rw [abs_div, abs_two]; linarith [abs_nonneg ρ.im]
            _ ≤ L * (1 + |ρ.im|) := by
                simp only [L]
                nlinarith [abs_nonneg ρ.im, abs_nonneg c.im, abs_nonneg c.re]
      _ = (L * (1 + |ρ.im|)) ^ n := by rw [Finset.prod_const, Finset.card_range]
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_left (hrat.trans' (norm_nonneg _)) (by positivity)
  calc ‖Gamma (ρ / 2 + b) * ((∏ k ∈ Finset.range n, (a + k)) * (Gamma (a + n))⁻¹)‖
      = ‖∏ k ∈ Finset.range n, (a + k)‖ * ‖Gamma (ρ / 2 + b) / Gamma (a + n)‖ := by
        simp only [div_eq_mul_inv, norm_mul, norm_inv]; ring
    _ ≤ (L * (1 + |ρ.im|)) ^ n * (K * ((1 + |c.im|) * (1 + |ρ.im|)) ^ m) := by
        gcongr
        exact hrat.trans (by gcongr)
    _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-- `‖c₀(ρ)‖ ≤ K e^{−(π/2 − 1/16)|Im ρ|}` in vertical strips of `0 < Re ρ < 2 Re s`. -/
theorem norm_maassC0_le (s : ℂ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 2 * s.re) :
    ∃ K : ℝ, ∀ ρ : ℂ, x₁ ≤ ρ.re → ρ.re ≤ x₂ →
      ‖maassC0 s ρ‖ ≤ K * Real.exp (-((π / 2 - 1 / 16) * |ρ.im|)) := by
  have hθ0 : (0 : ℝ) ≤ π / 2 - 1 / 16 := by linarith [Real.pi_gt_three]
  have hθ : π / 2 - 1 / 16 < π / 2 := by linarith
  obtain ⟨K₁, hK₁⟩ := norm_Gamma_le_exp (x₁ := 1 / 2) (x₂ := x₂ / 2 + 1 / 2) (by norm_num) hθ0 hθ
  obtain ⟨K₂, hK₂⟩ := norm_Gamma_le_exp (x₁ := 1 / 2) (x₂ := s.re - x₁ / 2 + 1 / 2)
    (by norm_num) hθ0 hθ
  set θ := π / 2 - 1 / 16
  set A := ‖I * sin (π * s) * (π : ℂ) ^ (-s) / π‖
  refine ⟨A * K₁ * K₂ * Real.exp (θ * |s.im|), fun ρ h1 h2 ↦ ?_⟩
  have g1 := hK₁ ((ρ + 1) / 2) (by simp; linarith) (by simp; linarith)
  have g2 := hK₂ ((2 * s - ρ + 1) / 2) (by simp; linarith) (by simp; linarith)
  have i1 : |((ρ + 1) / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have i2 : |ρ.im| / 2 - |s.im| ≤ |((2 * s - ρ + 1) / 2).im| := by
    have e : ((2 * s - ρ + 1) / 2).im = s.im - ρ.im / 2 := by simp; ring
    have := abs_sub_abs_le_abs_sub (ρ.im / 2) s.im
    rw [abs_div, abs_two, abs_sub_comm] at this
    rw [e]; exact this
  rw [i1] at g1
  have hK₁0 : 0 ≤ K₁ := nonneg_of_mul_nonneg_left (g1.trans' (norm_nonneg _)) (Real.exp_pos _)
  have hK₂0 : 0 ≤ K₂ := nonneg_of_mul_nonneg_left (g2.trans' (norm_nonneg _)) (Real.exp_pos _)
  have g2' : ‖Gamma ((2 * s - ρ + 1) / 2)‖ ≤ K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|))) :=
    g2.trans (by gcongr)
  rw [maassC0, norm_mul, norm_mul]
  calc A * ‖Gamma ((ρ + 1) / 2)‖ * ‖Gamma ((2 * s - ρ + 1) / 2)‖
      ≤ A * (K₁ * Real.exp (-(θ * (|ρ.im| / 2)))) *
          (K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) := by gcongr
    _ = A * K₁ * K₂ * Real.exp (θ * |s.im|) * Real.exp (-(θ * |ρ.im|)) := by
        rw [mul_assoc (A * K₁ * K₂), ← Real.exp_add]
        rw [show A * (K₁ * Real.exp (-(θ * (|ρ.im| / 2)))) *
          (K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) = A * K₁ * K₂ *
          (Real.exp (-(θ * (|ρ.im| / 2))) * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) by ring,
          ← Real.exp_add]
        congr 2; ring

/-- `‖c₁(ρ)‖ ≤ K e^{−(π/2 − 1/16)|Im ρ|}` in vertical strips of `0 < Re ρ < 2 Re s`. -/
theorem norm_maassC1_le (s : ℂ) {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : x₂ < 2 * s.re) :
    ∃ K : ℝ, ∀ ρ : ℂ, x₁ ≤ ρ.re → ρ.re ≤ x₂ →
      ‖maassC1 s ρ‖ ≤ K * Real.exp (-((π / 2 - 1 / 16) * |ρ.im|)) := by
  have hθ0 : (0 : ℝ) ≤ π / 2 - 1 / 16 := by linarith [Real.pi_gt_three]
  have hθ : π / 2 - 1 / 16 < π / 2 := by linarith
  obtain ⟨K₁, hK₁⟩ := norm_Gamma_le_exp (x₁ := x₁ / 2) (x₂ := x₂ / 2) (by linarith) hθ0 hθ
  obtain ⟨K₂, hK₂⟩ := norm_Gamma_le_exp (x₁ := s.re - x₂ / 2) (x₂ := s.re - x₁ / 2)
    (by linarith) hθ0 hθ
  set θ := π / 2 - 1 / 16
  set A := ‖sin (π * s) * (π : ℂ) ^ (1 - s) / π‖
  refine ⟨A * K₁ * K₂ * Real.exp (θ * |s.im|), fun ρ h1 h2 ↦ ?_⟩
  have g1 := hK₁ (ρ / 2) (by simp; linarith) (by simp; linarith)
  have g2 := hK₂ ((2 * s - ρ) / 2) (by simp; linarith) (by simp; linarith)
  have i1 : |(ρ / 2).im| = |ρ.im| / 2 := by simp [abs_div]
  have i2 : |ρ.im| / 2 - |s.im| ≤ |((2 * s - ρ) / 2).im| := by
    have e : ((2 * s - ρ) / 2).im = s.im - ρ.im / 2 := by simp; ring
    have := abs_sub_abs_le_abs_sub (ρ.im / 2) s.im
    rw [abs_div, abs_two, abs_sub_comm] at this
    rw [e]; exact this
  rw [i1] at g1
  have hK₁0 : 0 ≤ K₁ := nonneg_of_mul_nonneg_left (g1.trans' (norm_nonneg _)) (Real.exp_pos _)
  have hK₂0 : 0 ≤ K₂ := nonneg_of_mul_nonneg_left (g2.trans' (norm_nonneg _)) (Real.exp_pos _)
  have g2' : ‖Gamma ((2 * s - ρ) / 2)‖ ≤ K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|))) :=
    g2.trans (by gcongr)
  rw [maassC1, norm_mul, norm_mul]
  calc A * ‖Gamma (ρ / 2)‖ * ‖Gamma ((2 * s - ρ) / 2)‖
      ≤ A * (K₁ * Real.exp (-(θ * (|ρ.im| / 2)))) *
          (K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) := by gcongr
    _ = A * K₁ * K₂ * Real.exp (θ * |s.im|) * Real.exp (-(θ * |ρ.im|)) := by
        rw [show A * (K₁ * Real.exp (-(θ * (|ρ.im| / 2)))) *
          (K₂ * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) = A * K₁ * K₂ *
          (Real.exp (-(θ * (|ρ.im| / 2))) * Real.exp (-(θ * (|ρ.im| / 2 - |s.im|)))) by ring,
          ← Real.exp_add, mul_assoc (A * K₁ * K₂), ← Real.exp_add]
        congr 2; ring

end QSeries.Analytic
