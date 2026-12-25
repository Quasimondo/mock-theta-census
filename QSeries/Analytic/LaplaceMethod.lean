module

public import QSeries.Analytic.SteepestDescent
import Mathlib.Tactic

/-!
# Laplace's method with a complex small parameter `t`

The form of Laplace's method used for state integrals: the exponent is `V/t` with complex `t`
(`t = −2πix`), the contour is parametrised by `s ∈ ℝ` with the saddle at `s = 0`, and the
integrand `f` is only known to be close to `e^{V/t}` near the saddle and bounded by
`Ce^{C|s|}|e^{V/t}|` elsewhere. With `T = |t|` and `u = T/t` (so `V/t = Vu/T`):

* (Taylor) `|V(s) − V₀ − A₂s²/2 − A₃s³| ≤ C₄s⁴` for `|s| ≤ r`;
* (L1) `Re((V(s) − V₀)·u) ≤ −c·min(s², |s|)` for all `s`;
* (L2) `|f(s)| ≤ Ce^{C|s|}|e^{V(s)/t}|` for all `s`, and `|f(s) − e^{V(s)/t}| ≤ CT|e^{V(s)/t}|`
  for `|s| ≤ r`.

Then (`laplace_method`) `f` is integrable and
`|∫ f − (2πt/(−A₂))^{1/2}e^{V₀/t}| ≤ K·T^{3/2}·|e^{V₀/t}|` for `0 < T ≤ T₀`, with `T₀`, `K`
depending only on `c, r, C₄, C` and a bound `Φ₃ ≥ |A₃|` (uniform in `t`, `V`, `f`, `A₂`, `A₃`).
The root is the principal one; `Re(2πt/(−A₂)) > 0` because (L1) forces `Re(−A₂u) ≥ c`.
`laplace_method_rel` states the error relative to the main term, given `|A₂| ≤ A`.

The proof reduces to `laplace_line` (`QSeries.Analytic.SteepestDescent`) with `T = |t|`,
`Ψ = (V − V₀)u`, `β = −A₂u`, `φ₃ = A₃u` and amplitude `1`; the difference `f − e^{V/t}` is
bounded by a Gaussian of width `√T` near the saddle and by `e^{−κ|s|}`, `κ ≍ 1/T`, away from it.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

lemma lm_min_ge (s : ℝ) : |s| - 1 ≤ min (s ^ 2) |s| := by
  rcases le_total (s ^ 2) |s| with h | h
  · rw [min_eq_left h]; nlinarith [sq_abs s, abs_nonneg s]
  · rw [min_eq_right h]; linarith

lemma lm_min_ge_mul {ρ s : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hs : ρ ≤ |s|) :
    ρ * |s| ≤ min (s ^ 2) |s| := by
  rcases le_total (s ^ 2) |s| with h | h
  · rw [min_eq_left h, ← sq_abs]; nlinarith [abs_nonneg s]
  · rw [min_eq_right h]; nlinarith [abs_nonneg s]

lemma lm_norm_u {t : ℂ} (ht : t ≠ 0) : ‖((‖t‖ : ℝ) : ℂ) / t‖ = 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.2 ht)]

lemma lm_exp_split {t : ℂ} (ht : t ≠ 0) (V0 Vs : ℂ) :
    cexp (Vs / t) = cexp (V0 / t) * cexp ((Vs - V0) * (((‖t‖ : ℝ) : ℂ) / t) / ‖t‖) := by
  have hT : ((‖t‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ht
  rw [← Complex.exp_add]; congr 1; field_simp; ring

lemma lm_integrable_exp_neg_abs {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun s : ℝ ↦ Real.exp (-(κ * |s|)) := integrable_exp_neg_mul_abs hκ

/-- The constant of `lm_remainder`. -/
def lmK (c ρ C : ℝ) : ℝ := C * Real.sqrt (π / c) + (C + 1) * 256 / (c * ρ * ρ) ^ 2 / (c * ρ)

lemma lm_T32 {T : ℝ} (hT : 0 < T) : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hT.le (by norm_num)]; norm_num

lemma lm_T3_le {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) : T ^ 3 ≤ T ^ (3 / 2 : ℝ) := by
  rw [lm_T32 hT]
  have hs1 : Real.sqrt T ≤ 1 := Real.sqrt_le_one.2 hT1
  have hsT : T ≤ Real.sqrt T := by
    have h1 := Real.mul_self_sqrt hT.le
    have h2 := mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg T)
    linarith
  have hT2 : T ^ 2 ≤ Real.sqrt T := by nlinarith
  calc T ^ 3 = T * T ^ 2 := by ring
    _ ≤ T * Real.sqrt T := by gcongr

lemma lm_far_exp {c ρ C T : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hC : 0 ≤ C) (hT : 0 < T)
    (hTc : T ≤ c * ρ / (2 * (C + 1))) (s : ℝ) :
    Real.exp (C * |s|) * Real.exp (-(c * ρ * |s|) / T) ≤
      Real.exp (-(c * ρ * ρ / (4 * T))) * Real.exp (-(c * ρ / (4 * T) * |s|)) ∨ |s| < ρ := by
  rcases lt_or_ge |s| ρ with h | h
  · exact Or.inr h
  left
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hCT : C * T ≤ c * ρ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hTc; nlinarith
  have e1 : C * |s| + -(c * ρ * |s|) / T = (C * T * |s| - c * ρ * |s|) / T := by
    field_simp; ring
  have e2 : -(c * ρ * ρ / (4 * T)) + -(c * ρ / (4 * T) * |s|) =
      (-(c * ρ * ρ / 4) - c * ρ / 4 * |s|) / T := by
    field_simp; ring
  rw [e1, e2, div_le_div_iff_of_pos_right hT]
  have : C * T * |s| ≤ c * ρ / 2 * |s| := mul_le_mul_of_nonneg_right hCT (abs_nonneg s)
  have : c * ρ * ρ ≤ c * ρ * |s| := mul_le_mul_of_nonneg_left h (by positivity)
  nlinarith [abs_nonneg s]

/-- **The remainder**: a function bounded by `CTN₀e^{−(c/T)s²}` on `|s| ≤ ρ` and by
`(C + 1)e^{C|s|}N₀e^{−cρ|s|/T}` elsewhere is integrable, with integral `O(N₀T^{3/2})`. -/
lemma lm_remainder {c ρ C T N0 : ℝ} (hc : 0 < c) (hρp : 0 < ρ) (hC : 0 ≤ C)
    (hT : 0 < T) (hT1 : T ≤ 1) (hTc : T ≤ c * ρ / (2 * (C + 1))) (hN0 : 0 ≤ N0)
    {g : ℝ → ℂ} (hgm : AEStronglyMeasurable g)
    (hloc : ∀ s : ℝ, |s| ≤ ρ → ‖g s‖ ≤ C * T * (N0 * Real.exp (-(c / T) * s ^ 2)))
    (hfar : ∀ s : ℝ, ρ < |s| →
      ‖g s‖ ≤ (C + 1) * Real.exp (C * |s|) * (N0 * Real.exp (-(c * ρ * |s|) / T))) :
    Integrable g ∧ ‖∫ s, g s‖ ≤ N0 * (lmK c ρ C * T ^ (3 / 2 : ℝ)) := by
  have hpi := Real.pi_pos
  set κ : ℝ := c * ρ / (4 * T) with hκ
  have hκp : 0 < κ := by positivity
  have hκ0 : 0 < c / T := by positivity
  set y : ℝ := c * ρ * ρ / (4 * T) with hy
  have hy0 : 0 < y := by positivity
  let D : ℝ → ℝ := fun s ↦ N0 * (C * T * Real.exp (-(c / T) * s ^ 2) +
    (C + 1) * Real.exp (-y) * Real.exp (-(κ * |s|)))
  have hi1 : Integrable fun s : ℝ ↦ C * T * Real.exp (-(c / T) * s ^ 2) :=
    (integrable_exp_neg_mul_sq hκ0).const_mul _
  have hi2 : Integrable fun s : ℝ ↦ (C + 1) * Real.exp (-y) * Real.exp (-(κ * |s|)) :=
    (integrable_exp_neg_mul_abs hκp).const_mul _
  have hDi : Integrable D := (hi1.add hi2).const_mul _
  have hDint : ∫ s, D s = N0 * (C * T * Real.sqrt (π / (c / T)) +
      (C + 1) * Real.exp (-y) * (2 / κ)) := by
    simp only [D]
    rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_gaussian, integral_exp_neg_mul_abs hκp]
  have hpt : ∀ s : ℝ, ‖g s‖ ≤ D s := by
    intro s
    have hD1 : 0 ≤ C * T * Real.exp (-(c / T) * s ^ 2) := by positivity
    have hD2 : 0 ≤ (C + 1) * Real.exp (-y) * Real.exp (-(κ * |s|)) := by positivity
    rcases le_or_gt |s| ρ with hs | hs
    · refine (hloc s hs).trans ?_
      simp only [D]; nlinarith
    · refine (hfar s hs).trans ?_
      rcases lm_far_exp hc hρp hC hT hTc s with h | h
      · have : (C + 1) * Real.exp (C * |s|) * (N0 * Real.exp (-(c * ρ * |s|) / T)) =
            N0 * ((C + 1) * (Real.exp (C * |s|) * Real.exp (-(c * ρ * |s|) / T))) := by ring
        rw [this]
        have h2 : (C + 1) * (Real.exp (C * |s|) * Real.exp (-(c * ρ * |s|) / T)) ≤
            (C + 1) * Real.exp (-y) * Real.exp (-(κ * |s|)) := by
          rw [hy, hκ]
          have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ C + 1)
          simp only [mul_assoc] at this ⊢; exact this
        simp only [D]; nlinarith
      · linarith
  refine ⟨Integrable.mono' hDi hgm (Eventually.of_forall hpt), ?_⟩
  refine (norm_integral_le_of_norm_le hDi (Eventually.of_forall hpt)).trans ?_
  rw [hDint]
  apply mul_le_mul_of_nonneg_left _ hN0
  have hsq : C * T * Real.sqrt (π / (c / T)) = C * Real.sqrt (π / c) * T ^ (3 / 2 : ℝ) := by
    rw [lm_T32 hT, show π / (c / T) = π / c * T by field_simp, Real.sqrt_mul (by positivity)]
    ring
  have h1 := exp_neg_le_two_div_sq hy0
  have e3 : 2 / y ^ 2 * (2 / κ) = 256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ 3 := by
    rw [hy, hκ]; field_simp; ring
  have h2 : Real.exp (-y) * (2 / κ) ≤ 256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ (3 / 2 : ℝ) := by
    calc Real.exp (-y) * (2 / κ) ≤ 2 / y ^ 2 * (2 / κ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ 3 := e3
      _ ≤ _ := by gcongr; exact lm_T3_le hT hT1
  have h3 : 0 ≤ (C + 1) * (256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ (3 / 2 : ℝ)) := by positivity
  rw [hsq, lmK]
  have h4 : (C + 1) * Real.exp (-y) * (2 / κ) ≤
      (C + 1) * (256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ (3 / 2 : ℝ)) := by
    rw [mul_assoc]; gcongr
  have e5 : (C * Real.sqrt (π / c) + (C + 1) * 256 / (c * ρ * ρ) ^ 2 / (c * ρ)) *
      T ^ (3 / 2 : ℝ) = C * Real.sqrt (π / c) * T ^ (3 / 2 : ℝ) +
      (C + 1) * (256 / (c * ρ * ρ) ^ 2 / (c * ρ) * T ^ (3 / 2 : ℝ)) := by ring
  rw [e5]; linarith

set_option maxHeartbeats 1000000 in
/-- **Laplace's method with complex `t`** (absolute error `O(|t|^{3/2})·|e^{V₀/t}|`). -/
theorem laplace_method {c r C₄ Φ3 C : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 : ℂ) (V f : ℝ → ℂ),
      ‖A3‖ ≤ Φ3 → Measurable V → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t)‖ ≤ C * ‖t‖ * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ≤
        K * ‖t‖ ^ (3 / 2 : ℝ) * ‖cexp (V0 / t)‖ := by
  have hpi := Real.pi_pos
  -- the local scale
  set s₀ : ℝ := min (min r 1) (c / (2 * (Φ3 + C₄ + 1))) with hs₀
  have hs₀p : 0 < s₀ := by positivity
  have hs₀r : s₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have hs₀1 : s₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hs₀c : s₀ ≤ c / (2 * (Φ3 + C₄ + 1)) := min_le_right _ _
  set δ : ℝ := min s₀ (c / (4 * (Φ3 + C₄ + 1))) with hδdef
  have hδp : 0 < δ := by positivity
  have hδs : δ ≤ s₀ := min_le_left _ _
  have hδ1 : δ ≤ 1 := hδs.trans hs₀1
  have hδr : δ ≤ r := hδs.trans hs₀r
  have hsmall : (Φ3 + C₄ * δ) * δ ≤ c / 4 := by
    have h1 : δ ≤ c / (4 * (Φ3 + C₄ + 1)) := min_le_right _ _
    have h2 : (Φ3 + C₄ * δ) * δ ≤ (Φ3 + C₄ + 1) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδp.le; nlinarith
    have h3 : (Φ3 + C₄ + 1) * δ ≤ c / 4 := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    linarith
  obtain ⟨CL, hCL⟩ := laplace_line (β₀ := c) (δ := δ) (Φ3 := Φ3) (C₄ := C₄) (G0 := 1) (G1 := 0)
    (L := 0) (A := 1) (c₁ := c * δ) hc hδp hΦ3 hC₄ zero_le_one le_rfl le_rfl zero_le_one
    (by positivity) hsmall
  -- the remainder scale
  set ρ : ℝ := min r 1 with hρdef
  have hρp : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  set T₀ : ℝ := min 1 (c * ρ / (2 * (C + 1))) with hT₀
  have hT₀p : 0 < T₀ := by positivity
  refine ⟨T₀, hT₀p, |CL| + lmK c ρ C, fun t ht htT V0 A2 A3 V f hA3 hVm hfm hTay hL1 hfb hfl ↦ ?_⟩
  set T : ℝ := ‖t‖ with hTdef
  have hT : 0 < T := norm_pos_iff.2 ht
  have hT1 : T ≤ 1 := htT.trans (min_le_left _ _)
  have hTc : T ≤ c * ρ / (2 * (C + 1)) := htT.trans (min_le_right _ _)
  set u : ℂ := ((T : ℝ) : ℂ) / t with hu
  have hu1 : ‖u‖ = 1 := lm_norm_u ht
  set Ψ : ℝ → ℂ := fun s ↦ (V s - V0) * u with hΨ
  set β : ℂ := -A2 * u with hβ
  set φ : ℂ := A3 * u with hφ
  have hφn : ‖φ‖ ≤ Φ3 := by rw [hφ, norm_mul, hu1, mul_one]; exact hA3
  have hTayΨ : ∀ v : ℝ, |v| ≤ δ → ‖Ψ v + β / 2 * v ^ 2 - φ * v ^ 3‖ ≤ C₄ * v ^ 4 := by
    intro v hv
    have e : Ψ v + β / 2 * v ^ 2 - φ * v ^ 3 = (V v - V0 - A2 / 2 * v ^ 2 - A3 * v ^ 3) * u := by
      simp only [hΨ, hβ, hφ]; ring
    rw [e, norm_mul, hu1, mul_one]; exact hTay v (hv.trans hδr)
  -- `Re β ≥ c`
  have hβre : c ≤ β.re := by
    have hL := hL1 s₀
    have hmin : min (s₀ ^ 2) |s₀| = s₀ ^ 2 := by
      rw [abs_of_pos hs₀p]; exact min_eq_left (by nlinarith)
    rw [hmin] at hL
    have hR := hTay s₀ (by rw [abs_of_pos hs₀p]; exact hs₀r)
    set R := V s₀ - V0 - A2 / 2 * s₀ ^ 2 - A3 * s₀ ^ 3
    have e : (V s₀ - V0) * u = -(β / 2) * s₀ ^ 2 + φ * s₀ ^ 3 + R * u := by
      simp only [hβ, hφ, R]; ring
    rw [e] at hL
    have hRe1 : (R * u).re ≥ -(C₄ * s₀ ^ 4) := by
      have := Complex.abs_re_le_norm (R * u)
      rw [norm_mul, hu1, mul_one] at this
      have := neg_abs_le (R * u).re; linarith
    have hRe2 : (φ * s₀ ^ 3).re ≥ -(Φ3 * s₀ ^ 3) := by
      have h1 := Complex.abs_re_le_norm (φ * (s₀ : ℂ) ^ 3)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs₀p.le] at h1
      have h2 : ‖φ‖ * s₀ ^ 3 ≤ Φ3 * s₀ ^ 3 := mul_le_mul_of_nonneg_right hφn (by positivity)
      have := neg_abs_le (φ * (s₀ : ℂ) ^ 3).re; linarith
    have hre : (-(β / 2) * (s₀ : ℂ) ^ 2).re = -(β.re / 2) * s₀ ^ 2 := by
      rw [show (s₀ : ℂ) ^ 2 = ((s₀ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
      simp
    rw [Complex.add_re, Complex.add_re, hre] at hL
    have hsc : (Φ3 + C₄) * s₀ ≤ c / 2 := by
      have h0 := hs₀c
      rw [le_div_iff₀ (by positivity)] at h0
      have : (Φ3 + C₄) * s₀ ≤ (Φ3 + C₄ + 1) * s₀ := by linarith
      linarith
    have h4 : C₄ * s₀ ^ 4 ≤ C₄ * s₀ ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs₀p.le hs₀1 (by norm_num)) hC₄
    have h5 : (Φ3 + C₄) * s₀ * s₀ ^ 2 ≤ c / 2 * s₀ ^ 2 :=
      mul_le_mul_of_nonneg_right hsc (by positivity)
    have h3 : Φ3 * s₀ ^ 3 + C₄ * s₀ ^ 4 ≤ c / 2 * s₀ ^ 2 := by
      have e1 : Φ3 * s₀ ^ 3 + C₄ * s₀ ^ 3 = (Φ3 + C₄) * s₀ * s₀ ^ 2 := by ring
      linarith
    have k2 : c / 2 * s₀ ^ 2 ≤ β.re / 2 * s₀ ^ 2 := by linarith
    have := le_of_mul_le_mul_right k2 (pow_pos hs₀p 2)
    linarith
  -- `|e^{Ψ/T}| ≤ e^{−c·min(s², |s|)/T}`
  have hEn : ∀ s : ℝ, ‖cexp (Ψ s / T)‖ ≤ Real.exp (-(c * min (s ^ 2) |s|) / T) := by
    intro s
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    rw [show Ψ s / (T : ℂ) = Ψ s * ((1 / T : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal,
      div_eq_mul_one_div (-(c * _))]
    exact mul_le_mul_of_nonneg_right (hL1 s) (by positivity)
  have hsplit : ∀ s : ℝ, cexp (V s / t) = cexp (V0 / t) * cexp (Ψ s / T) := fun s ↦
    lm_exp_split ht V0 (V s)
  -- integrability of `e^{Ψ/T}`
  have hκ0 : 0 < c / T := by positivity
  have hEi : Integrable fun s ↦ cexp (Ψ s / T) * 1 := by
    have hmeas : AEStronglyMeasurable (fun s ↦ cexp (Ψ s / T) * 1) := by
      apply Measurable.aestronglyMeasurable
      simp only [hΨ, mul_one]; fun_prop
    refine Integrable.mono' ((lm_integrable_exp_neg_abs hκ0).const_mul (Real.exp (c / T)))
      hmeas (Eventually.of_forall fun s ↦ ?_)
    rw [mul_one]
    refine (hEn s).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := lm_min_ge s
    rw [div_le_iff₀ hT]
    have e : (c / T + -(c / T * |s|)) * T = c - c * |s| := by field_simp; ring
    rw [e]; nlinarith
  -- the main term
  have hmain := hCL T hT hT1 β φ 1 0 Ψ (fun _ ↦ 1) hβre hφn (by simp) (by simp) hTayΨ
    (fun v _ ↦ by simp) (fun v hv ↦ by
      rw [mul_one, one_mul]
      refine (hEn v).trans (Real.exp_le_exp.2 ?_)
      have := lm_min_ge_mul hδp hδ1 hv
      rw [neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right hT]; nlinarith) hEi
  simp only [mul_one] at hmain
  have hβ2 : 2 * π * (T : ℂ) / β = 2 * π * t / -A2 := by
    have hTc : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hA2 : A2 ≠ 0 := by
      rintro rfl; simp [hβ] at hβre; linarith
    simp only [hβ, hu]; field_simp
  rw [hβ2] at hmain
  -- the remainder `f − e^{V/t}`
  set N0 := ‖cexp (V0 / t)‖ with hN0
  have hN0p : 0 ≤ N0 := norm_nonneg _
  have hVi : Integrable fun s ↦ cexp (V s / t) := by
    have : (fun s ↦ cexp (V s / t)) = fun s ↦ cexp (V0 / t) * (cexp (Ψ s / T) * 1) := by
      funext s; rw [hsplit, mul_one]
    rw [this]; exact hEi.const_mul _
  have hN : ∀ s, ‖cexp (V s / t)‖ = N0 * ‖cexp (Ψ s / T)‖ := fun s ↦ by rw [hsplit, norm_mul]
  obtain ⟨hRi, hR⟩ := lm_remainder (g := fun s ↦ f s - cexp (V s / t)) hc hρp hC hT hT1 hTc hN0p
    (hfm.sub hVi.aestronglyMeasurable) (fun s hs ↦ by
      refine (hfl s (hs.trans hρr)).trans ?_
      rw [hN]
      have hmin : min (s ^ 2) |s| = s ^ 2 := by
        apply min_eq_left; rw [← sq_abs]; nlinarith [abs_nonneg s]
      have h1 := hEn s
      rw [hmin, show -(c * s ^ 2) / T = -(c / T) * s ^ 2 by ring] at h1
      gcongr) (fun s hs ↦ by
      have hsum : ‖f s - cexp (V s / t)‖ ≤ (C * Real.exp (C * |s|) + 1) * ‖cexp (V s / t)‖ := by
        refine (norm_sub_le _ _).trans ?_; linarith [hfb s]
      refine hsum.trans ?_
      rw [hN]
      have hmin := lm_min_ge_mul hρp hρ1 hs.le
      have h1 : ‖cexp (Ψ s / T)‖ ≤ Real.exp (-(c * ρ * |s|) / T) := by
        refine (hEn s).trans (Real.exp_le_exp.2 ?_)
        rw [div_le_div_iff_of_pos_right hT]; nlinarith
      have hCe : C * Real.exp (C * |s|) + 1 ≤ (C + 1) * Real.exp (C * |s|) := by
        have := Real.one_le_exp (mul_nonneg hC (abs_nonneg s)); nlinarith
      gcongr)
  have hfi : Integrable f := by
    have := hRi.add hVi
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp
  refine ⟨hfi, ?_⟩
  have hVint : ∫ s, cexp (V s / t) = cexp (V0 / t) * ∫ s, cexp (Ψ s / T) := by
    simp_rw [hsplit]; rw [integral_const_mul]
  have hfeq : ∫ s, f s = (∫ s, (f s - cexp (V s / t))) + cexp (V0 / t) * ∫ s, cexp (Ψ s / T) := by
    rw [← hVint, ← integral_add hRi hVi]; congr 1; funext s; ring
  rw [hfeq]
  set M := (2 * π * t / -A2) ^ (1 / 2 : ℂ)
  have e : (∫ s, (f s - cexp (V s / t))) + cexp (V0 / t) * (∫ s, cexp (Ψ s / T)) -
      M * cexp (V0 / t) = (∫ s, (f s - cexp (V s / t))) +
      cexp (V0 / t) * ((∫ s, cexp (Ψ s / T)) - M) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hCL' : ‖(∫ s, cexp (Ψ s / T)) - M‖ ≤ |CL| * T ^ (3 / 2 : ℝ) :=
    hmain.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hR' : ‖∫ s, (f s - cexp (V s / t))‖ ≤ N0 * (lmK c ρ C * T ^ (3 / 2 : ℝ)) := hR
  calc ‖∫ s, (f s - cexp (V s / t))‖ + N0 * ‖(∫ s, cexp (Ψ s / T)) - M‖
      ≤ N0 * (lmK c ρ C * T ^ (3 / 2 : ℝ)) + N0 * (|CL| * T ^ (3 / 2 : ℝ)) := by
        gcongr
    _ = _ := by rw [lmK]; ring

lemma lm_norm_sqrt (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
    Real.sqrt_eq_rpow]

/-- **Laplace's method with complex `t`, relative form**: under the hypotheses of
`laplace_method` and `0 < |A₂| ≤ A`, with `M = (2πt/(−A₂))^{1/2}e^{V₀/t}`,
`|∫ f − M| ≤ K·|t|·|M|`, that is `∫ f = M·(1 + O(t))` uniformly. -/
theorem laplace_method_rel {c r C₄ Φ3 C A : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hA : 0 < A) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 : ℂ) (V f : ℝ → ℂ),
      A2 ≠ 0 → ‖A2‖ ≤ A → ‖A3‖ ≤ Φ3 → Measurable V → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t)‖ ≤ C * ‖t‖ * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ≤
        K * ‖t‖ * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ := by
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method hc hr hC₄ hΦ3 hC
  refine ⟨T₀, hT₀, |K| * Real.sqrt (A / (2 * π)), fun t ht htT V0 A2 A3 V f hA2 hA2A hA3 hVm hfm
    hTay hL1 hfb hfl ↦ ?_⟩
  obtain ⟨hfi, hb⟩ := hK t ht htT V0 A2 A3 V f hA3 hVm hfm hTay hL1 hfb hfl
  refine ⟨hfi, hb.trans ?_⟩
  have hpi := Real.pi_pos
  set T := ‖t‖
  have hT : 0 < T := norm_pos_iff.2 ht
  have hA2n : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  rw [norm_mul, lm_norm_sqrt, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_two, Real.norm_of_nonneg hpi.le, lm_T32 hT]
  set N0 := ‖cexp (V0 / t)‖
  have hN0 : 0 ≤ N0 := norm_nonneg _
  have hsq : Real.sqrt T ≤ Real.sqrt (A / (2 * π)) * Real.sqrt (2 * π * T / ‖A2‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [show A / (2 * π) * (2 * π * T / ‖A2‖) = T * (A / ‖A2‖) by field_simp]
    have : 1 ≤ A / ‖A2‖ := by rw [le_div_iff₀ hA2n]; linarith
    nlinarith
  calc K * (T * Real.sqrt T) * N0 ≤ |K| * (T * Real.sqrt T) * N0 := by
        gcongr; exact le_abs_self K
    _ ≤ |K| * (T * (Real.sqrt (A / (2 * π)) * Real.sqrt (2 * π * T / ‖A2‖))) * N0 := by
        gcongr
    _ = _ := by ring

end QSeries.Analytic
