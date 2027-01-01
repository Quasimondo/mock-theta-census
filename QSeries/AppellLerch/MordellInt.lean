module

public import QSeries.AppellLerch.Mordell
import Mathlib.Tactic

/-!
# The Mordell integrals `L_a(α)` in terms of `h(z; τ)`

`mordellInt_eq_mordellH`: for `Re α > 0` and `|a| ≤ 1`,

  `∫₀^∞ e^{−3αu²/2}·2cosh(aαu)/(2cosh(αu) − 1) du
     = (π/(3α))·[h((2a + 1)/6; τ) + h((2a − 1)/6; τ)]`, `τ = 2πi/(3α)`,

with the Mordell integral `h = mordellH` of `QSeries.AppellLerch.Mordell`. The ray of integration
is turned to the direction `1/α`, on which `αu` is real (`mordellInt_eq_inv_ray`), and
`2cosh(aZ)/(2cosh Z − 1) = [cosh((a + ½)Z) + cosh((a − ½)Z)]/cosh(3Z/2)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.AppellLerch

open QSeries.Analytic

lemma mordellKer_cross (a : ℝ) (Z : ℂ) :
    (cosh ((a + 1 / 2) * Z) + cosh ((a - 1 / 2) * Z)) * (2 * cosh Z - 1) =
      2 * cosh (a * Z) * cosh (3 * (Z / 2)) := by
  have e1 : (a + 1 / 2 : ℂ) * Z = a * Z + Z / 2 := by ring
  have e2 : (a - 1 / 2 : ℂ) * Z = a * Z - Z / 2 := by ring
  have e3 : cosh Z = cosh (Z / 2) ^ 2 + sinh (Z / 2) ^ 2 := by
    rw [← Complex.cosh_two_mul]; congr 1; ring
  have e4 := Complex.cosh_sq (Z / 2)
  rw [e1, e2, Complex.cosh_add, Complex.cosh_sub, Complex.cosh_three_mul, e3]
  linear_combination (-(4 * cosh (↑a * Z) * cosh (Z / 2))) * e4

/-- The ray turned to the direction `1/α`:
`L_a(α) = α⁻¹∫₀^∞ e^{−3r²/(2α)}·2cosh(ar)/(2cosh r − 1) dr`. -/
theorem mordellInt_eq_inv_ray {a : ℝ} (ha : |a| ≤ 1) {α : ℂ} (hα : 0 < α.re) :
    mordellInt a α =
      α⁻¹ * ∫ r in Ioi (0 : ℝ), cexp (-(3 * α⁻¹ * (r : ℂ) ^ 2 / 2)) * mordellKer a r := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  set β : ℂ := α⁻¹ with hβ
  have hαβ : α * β = 1 := mul_inv_cancel₀ hα0
  have hβre : 0 < β.re := by
    rw [hβ, Complex.inv_re]; exact div_pos hα (normSq_pos.2 hα0)
  have hval : ∀ r : ℝ, mordellIntegrand a α (0 + r * β) =
      cexp (-(3 * β * (r : ℂ) ^ 2 / 2)) * mordellKer a r := by
    intro r
    have e1 : α * (0 + r * β) = r := by linear_combination (r : ℂ) * hαβ
    have e2 : 3 * α * (0 + r * β) ^ 2 / 2 = 3 * β * (r : ℂ) ^ 2 / 2 := by
      linear_combination (3 * β * (r : ℂ) ^ 2 / 2) * hαβ
    rw [mordellIntegrand, e1, e2]
  have h := integral_ray_rotate (f := mordellIntegrand a α) (g := 0) (v := 1) (w := β)
    ?_ ?_ ?_ ?_
  · have e : mordellInt a α = ∫ r in Ioi (0 : ℝ), mordellIntegrand a α (0 + r * 1) * 1 := by
      simp [mordellInt]
    rw [e, h, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    simp only [hval]; ring
  · intro p hp c hc
    refine differentiableAt_mordellIntegrand a ?_
    have e1 : α * (0 + p * 1 + c * β) = ((p : ℝ) : ℂ) * α + ((c : ℝ) : ℂ) := by
      linear_combination (c : ℂ) * hαβ
    by_cases h0 : p = 0 ∧ c = 0
    · right; simp [h0.1, h0.2]
    · left
      rw [e1, add_re, re_ofReal_mul, ofReal_re]
      have : 0 < p * α.re + c := by
        rcases hp.lt_or_eq with h1 | h1
        · have := mul_pos h1 hα; linarith
        · rcases hc.lt_or_eq with h2 | h2
          · rw [← h1]; linarith
          · exact absurd ⟨h1.symm, h2.symm⟩ h0
      exact this.ne'
  · set m : ℝ := min (min α.re 1) β.re with hm
    have hm0 : 0 < m := lt_min (lt_min hα one_pos) hβre
    have m1 : m ≤ α.re := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : m ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : m ≤ β.re := min_le_right _ _
    refine tendsto_segInt_zero (a := fun R : ℝ ↦ (0 : ℂ) + R * 1)
      (c := fun R : ℝ ↦ (0 : ℂ) + R * β) (C := 6) (κ := 3 / 2 * m) (L := 0) (K := ‖β - 1‖)
      (by positivity) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      have e : (0 : ℂ) + R * β - (0 + R * 1) = R * (β - 1) := by ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    · filter_upwards [eventually_ge_atTop (9 / 10 / m)] with R hR t ht
      have hR0 : 0 ≤ R := le_trans (by positivity) hR
      have hRm : 9 / 10 ≤ R * m := by rwa [div_le_iff₀ hm0] at hR
      have ht0 := ht.1
      have ht1 := ht.2
      set u : ℂ := 0 + R * 1 + t * (0 + R * β - (0 + R * 1)) with hu
      have e1 : α * u = ((R * (1 - t) : ℝ) : ℂ) * α + ((R * t : ℝ) : ℂ) := by
        rw [hu]; push_cast; linear_combination (R * t : ℂ) * hαβ
      have e2 : α * u ^ 2 = ((R ^ 2 * (1 - t) ^ 2 : ℝ) : ℂ) * α +
          ((R ^ 2 * (2 * t * (1 - t)) : ℝ) : ℂ) + ((R ^ 2 * t ^ 2 : ℝ) : ℂ) * β := by
        rw [hu]; push_cast
        linear_combination (2 * R ^ 2 * t * (1 - t) + R ^ 2 * t ^ 2 * β : ℂ) * hαβ
      have r1 : (α * u).re = R * (1 - t) * α.re + R * t := by
        rw [e1, add_re, re_ofReal_mul, ofReal_re]
      have r2 : (α * u ^ 2).re =
          R ^ 2 * (1 - t) ^ 2 * α.re + R ^ 2 * (2 * t * (1 - t)) + R ^ 2 * t ^ 2 * β.re := by
        rw [e2, add_re, add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re]
      have k1 : 9 / 10 ≤ (α * u).re := by
        rw [r1]
        nlinarith [mul_nonneg (mul_nonneg hR0 (sub_nonneg.2 ht1)) (sub_nonneg.2 m1),
          mul_nonneg (mul_nonneg hR0 ht0) (sub_nonneg.2 m2)]
      have k2 : m * R ^ 2 ≤ (α * u ^ 2).re := by
        rw [r2]
        nlinarith [mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg (1 - t))) (sub_nonneg.2 m1),
          mul_nonneg (mul_nonneg (sq_nonneg R) (mul_nonneg (mul_nonneg zero_le_two ht0)
            (sub_nonneg.2 ht1))) (sub_nonneg.2 m2),
          mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg t)) (sub_nonneg.2 m3)]
      rw [norm_mordellIntegrand]
      calc Real.exp (-(3 / 2 * (α * u ^ 2).re)) * ‖mordellKer a (α * u)‖
          ≤ Real.exp (-(3 / 2 * m * R ^ 2)) * 6 :=
            mul_le_mul (Real.exp_le_exp.2 (by linarith)) (norm_mordellKer_le_far ha k1)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = 6 * Real.exp (-(3 / 2 * m * R ^ 2) + 0 * R) := by rw [zero_mul, add_zero]; ring
  · have := integrableOn_mordell_ray ha hα (p := 1) (c := 0) zero_le_one le_rfl (by norm_num)
    simpa using this
  · refine integrableOn_ray_of_bound (f := mordellIntegrand a α) (y₀ := 0) (v := β) (C := 6)
      (κ := 3 / 2 * β.re) (L := 0) (r₀ := 9 / 10) (fun r hr ↦ ?_) (by positivity)
      (fun r hr ↦ ?_)
    · refine (differentiableAt_mordellIntegrand a ?_).continuousAt
      have e1 : α * (0 + r * β) = r := by linear_combination (r : ℂ) * hαβ
      rcases hr.lt_or_eq with h1 | h1
      · left; rw [e1, ofReal_re]; exact h1.ne'
      · right; simp [← h1]
    · rw [hval, norm_mul, Complex.norm_exp]
      have e : (-(3 * β * (r : ℂ) ^ 2 / 2)).re = -(3 / 2 * β.re * r ^ 2) := by
        have : -(3 * β * (r : ℂ) ^ 2 / 2) = ((-(3 / 2 * r ^ 2) : ℝ) : ℂ) * β := by
          push_cast; ring
        rw [this, re_ofReal_mul]; ring
      rw [e, zero_mul, add_zero, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_mordellKer_le_far ha (Z := (r : ℂ)) (by simpa using hr)) (Real.exp_pos _).le

/-- **The Mordell integrals `L_a(α)` in terms of `h`**:
`L_a(α) = (π/(3α))·[h((2a + 1)/6; τ) + h((2a − 1)/6; τ)]` with `τ = 2πi/(3α)`. -/
theorem mordellInt_eq_mordellH {a : ℝ} (ha : |a| ≤ 1) {α : ℂ} (hα : 0 < α.re) :
    mordellInt a α = π / (3 * α) * (mordellH ((2 * a + 1) / 6) (2 * π * I / (3 * α)) +
      mordellH ((2 * a - 1) / 6) (2 * π * I / (3 * α))) := by
  have hα0 : α ≠ 0 := fun h ↦ by simp [h] at hα
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpos := Real.pi_pos
  set β : ℂ := α⁻¹ with hβ
  have hβre : 0 < β.re := by
    rw [hβ, Complex.inv_re]; exact div_pos hα (normSq_pos.2 hα0)
  set τ : ℂ := 2 * π * I / (3 * α) with hτd
  have hτβ : τ = ((2 * π / 3 : ℝ) : ℂ) * (I * β) := by
    rw [hτd, hβ]; push_cast; field_simp
  have hτ : 0 < τ.im := by
    rw [hτβ, im_ofReal_mul]
    have : (I * β).im = β.re := by simp
    rw [this]; positivity
  set c₁ : ℂ := (2 * a + 1) / 6 with hc₁
  set c₂ : ℂ := (2 * a - 1) / 6 with hc₂
  set g : ℝ → ℂ := fun r ↦ cexp (-(3 * β * (r : ℂ) ^ 2 / 2)) * mordellKer a r with hg
  have hK : ∀ x : ℝ, mordellHKer c₁ τ x + mordellHKer c₂ τ x +
      (mordellHKer c₁ τ ((-x : ℝ) : ℂ) + mordellHKer c₂ τ ((-x : ℝ) : ℂ)) =
      2 * g (2 * π / 3 * x) := by
    intro x
    set Z : ℂ := ((2 * π / 3 * x : ℝ) : ℂ) with hZ
    have hcx : cosh ((π : ℂ) * x) ≠ 0 := cosh_pi_mul_real_ne_zero x
    have hcx' : cosh ((π : ℂ) * ((-x : ℝ) : ℂ)) = cosh (π * x) := by
      push_cast; rw [mul_neg, Complex.cosh_neg]
    have hden : 2 * cosh Z - 1 ≠ 0 := by
      rw [hZ, ← ofReal_cosh]
      have := Real.one_le_cosh (2 * π / 3 * x)
      intro h0
      have h1 : ((2 * Real.cosh (2 * π / 3 * x) - 1 : ℝ) : ℂ) = 0 := by exact_mod_cast h0
      have h2 := ofReal_eq_zero.1 h1
      linarith
    have h3 : cosh ((π : ℂ) * x) = cosh (3 * (Z / 2)) := by
      rw [hZ]; congr 1; push_cast; ring
    have hE : ∀ (c s : ℂ), cexp (π * I * τ * s ^ 2 - 2 * π * c * s) =
        cexp (π * I * τ * s ^ 2) * cexp (-(2 * π * c * s)) := fun c s ↦ by
      rw [← Complex.exp_add]; congr 1
    have hE2 : cexp (π * I * τ * (x : ℂ) ^ 2) = cexp (-(3 * β * Z ^ 2 / 2)) := by
      congr 1
      rw [hτβ, hZ]; push_cast
      linear_combination (2 * π ^ 2 / 3 * β * (x : ℂ) ^ 2) * I_sq
    have hsq : (((-x : ℝ) : ℂ)) ^ 2 = (x : ℂ) ^ 2 := by push_cast; ring
    have hc1 : cexp (-(2 * π * c₁ * x)) + cexp (-(2 * π * c₁ * ((-x : ℝ) : ℂ))) =
        2 * cosh ((a + 1 / 2) * Z) := by
      rw [Complex.cosh, hZ, hc₁]
      have e1 : -(2 * π * ((2 * a + 1) / 6 : ℂ) * ((-x : ℝ) : ℂ)) =
          (a + 1 / 2) * ((2 * π / 3 * x : ℝ) : ℂ) := by push_cast; ring
      have e2 : -(2 * π * ((2 * a + 1) / 6 : ℂ) * x) =
          -((a + 1 / 2) * ((2 * π / 3 * x : ℝ) : ℂ)) := by push_cast; ring
      rw [e1, e2]; ring
    have hc2 : cexp (-(2 * π * c₂ * x)) + cexp (-(2 * π * c₂ * ((-x : ℝ) : ℂ))) =
        2 * cosh ((a - 1 / 2) * Z) := by
      rw [Complex.cosh, hZ, hc₂]
      have e1 : -(2 * π * ((2 * a - 1) / 6 : ℂ) * ((-x : ℝ) : ℂ)) =
          (a - 1 / 2) * ((2 * π / 3 * x : ℝ) : ℂ) := by push_cast; ring
      have e2 : -(2 * π * ((2 * a - 1) / 6 : ℂ) * x) =
          -((a - 1 / 2) * ((2 * π / 3 * x : ℝ) : ℂ)) := by push_cast; ring
      rw [e1, e2]; ring
    have hcr := mordellKer_cross a Z
    rw [← h3] at hcr
    have t1 : ∀ c : ℂ, mordellHKer c τ x =
        cexp (-(3 * β * Z ^ 2 / 2)) * cexp (-(2 * π * c * x)) / cosh (π * x) := fun c ↦ by
      rw [mordellHKer, hE, hE2]
    have t2 : ∀ c : ℂ, mordellHKer c τ ((-x : ℝ) : ℂ) =
        cexp (-(3 * β * Z ^ 2 / 2)) * cexp (-(2 * π * c * ((-x : ℝ) : ℂ))) / cosh (π * x) :=
      fun c ↦ by rw [mordellHKer, hE, hsq, hE2, hcx']
    have t3 : g (2 * π / 3 * x) = cexp (-(3 * β * Z ^ 2 / 2)) * (2 * cosh (a * Z) /
        (2 * cosh Z - 1)) := rfl
    rw [t1, t1, t2, t2, t3]
    generalize cexp (-(3 * β * Z ^ 2 / 2)) = E at *
    generalize cosh ((π : ℂ) * x) = C at *
    generalize cexp (-(2 * π * c₁ * x)) = e1 at *
    generalize cexp (-(2 * π * c₁ * ((-x : ℝ) : ℂ))) = e3 at *
    generalize cexp (-(2 * π * c₂ * x)) = e2 at *
    generalize cexp (-(2 * π * c₂ * ((-x : ℝ) : ℂ))) = e4 at *
    rw [← add_div, ← add_div, ← add_div, div_eq_iff hcx,
      show 2 * (E * (2 * cosh (a * Z) / (2 * cosh Z - 1))) * C =
        4 * E * cosh (a * Z) * C / (2 * cosh Z - 1) by ring, eq_div_iff hden]
    linear_combination E * (2 * cosh Z - 1) * (hc1 + hc2) + 2 * E * hcr
  have hF : Integrable (fun x : ℝ ↦ mordellHKer c₁ τ x + mordellHKer c₂ τ x) :=
    (integrable_mordellHKer c₁ hτ).add (integrable_mordellHKer c₂ hτ)
  have hsplit : mordellH c₁ τ + mordellH c₂ τ = ∫ x in Ioi (0 : ℝ), 2 * g (2 * π / 3 * x) := by
    rw [mordellH, mordellH, ← integral_add (integrable_mordellHKer c₁ hτ)
      (integrable_mordellHKer c₂ hτ),
      ← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hF, compl_Ioi]
    have h := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ ↦ mordellHKer c₁ τ x + mordellHKer c₂ τ x)
    rw [neg_zero] at h
    rw [← h, ← integral_add hF.integrableOn hF.comp_neg.integrableOn]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hK x
  have h2 : (0 : ℝ) < 2 * π / 3 := by positivity
  have hJ : mordellInt a α = β * ∫ r in Ioi (0 : ℝ), g r := mordellInt_eq_inv_ray ha hα
  rw [hJ, hsplit, integral_const_mul, integral_comp_mul_left_Ioi g 0 h2, mul_zero,
    Complex.real_smul]
  generalize (∫ x in Ioi (0 : ℝ), g x) = J
  rw [hβ]
  push_cast
  field_simp

end QSeries.AppellLerch
