module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-!
# Laplace's method for an amplitude vanishing to second order at the saddle

`integral_sq_mul_gaussian`: `∫ x² e^{−bx²} dx = √(π/b)/(2b)`.

`laplace_quad`: let `Ψ : ℝ → ℂ` satisfy `|Ψ(v) + (β/2)v²| ≤ C₃|v|³` on `|v| ≤ δ`
(`β > 0`, `C₃δ ≤ β/4`). Then there is `C` such that for all `0 < T ≤ 1`, `0 ≤ τ ≤ T` and every
amplitude `Q` with `|Q(v) − (av² + bτ)| ≤ C_R(|v|³ + τ|v| + τ²)` on `|v| ≤ δ`,

  `|∫_{−δ}^{δ} e^{Ψ(v)/T} Q(v) dv − (2πT/β)^{1/2}(aT/β + bτ)| ≤ C T²`.

The main term has the size `T^{3/2}`: the constant term and the linear term of `Q` are absent
(up to `τ`), and no expansion of `Q` beyond the bound is needed. The proof compares the
integrand with `e^{−βv²/(2T)}(av² + bτ)` pointwise, with the difference dominated by
`T^{3/2}(1 + u⁶)e^{−βu²/4}`, `u = v/√T`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory intervalIntegral
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- `∫ x² e^{−bx²} dx = √(π/b)/(2b)`. -/
theorem integral_sq_mul_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = √(π / b) / (2 * b) := by
  have h1 : ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) := by
    have := integral_comp_abs (f := fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2))
    simpa [sq_abs] using this
  have h2 : ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-b * x ^ 2) =
      ∫ x in Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-b * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp
  have hG : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hbp : b ^ (-((2 : ℝ) + 1) / 2) = (b * √b)⁻¹ := by
    rw [show -((2 : ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [h1, h2, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) hb, hG, hbp,
    Real.sqrt_div' _ hb.le]
  have hs : √b * √b = b := Real.mul_self_sqrt hb.le
  have hs0 : 0 < √b := Real.sqrt_pos.2 hb
  field_simp

/-- The dominating function `(1 + u⁶)e^{−cu²}`. -/
def lapDom (c u : ℝ) : ℝ := (1 + u ^ 6) * Real.exp (-c * u ^ 2)

lemma lapDom_nonneg (c u : ℝ) : 0 ≤ lapDom c u := by unfold lapDom; positivity

lemma integrable_lapDom {c : ℝ} (hc : 0 < c) : Integrable (lapDom c) := by
  have h0 := integrable_exp_neg_mul_sq hc
  have h6 := integrable_rpow_mul_exp_neg_mul_sq hc (s := 6) (by norm_num)
  have e : lapDom c = fun u ↦ Real.exp (-c * u ^ 2) + u ^ (6 : ℝ) * Real.exp (-c * u ^ 2) := by
    funext u
    rw [lapDom, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e]
  exact h0.add h6

lemma integral_lapDom_nonneg (c : ℝ) : 0 ≤ ∫ u, lapDom c u :=
  integral_nonneg (lapDom_nonneg c)

/-- `∫ lapDom c (v/s) dv = s ∫ lapDom c`. -/
lemma integral_lapDom_div (c : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ v, lapDom c (v / s) = s * ∫ u, lapDom c u := by
  rw [Measure.integral_comp_div (lapDom c) s, abs_of_pos hs, smul_eq_mul]

lemma pow_le_one_add_pow_six {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : k ≤ 6) : x ^ k ≤ 1 + x ^ 6 := by
  rcases le_total x 1 with h | h
  · have := pow_le_one₀ hx h (n := k)
    have := pow_nonneg hx 6
    linarith
  · have := pow_le_pow_right₀ h hk
    linarith

/-- The pointwise comparison on `|v| ≤ δ`: with `s = √T`, `u = v/s`,
`|e^{Ψ(v)/T}Q(v) − e^{−βv²/(2T)}(av² + bτ)| ≤ s³ K₁ (1 + u⁶)e^{−βu²/4}`. -/
lemma laplace_quad_pt {β δ C₃ CR : ℝ} (hβ : 0 < β) (hC₃ : 0 ≤ C₃)
    (hCδ : C₃ * δ ≤ β / 4) (hCR : 0 ≤ CR) {Ψv Qv a b : ℂ} {v T τ s : ℝ} (hv : |v| ≤ δ)
    (hΨ : ‖Ψv + β / 2 * v ^ 2‖ ≤ C₃ * |v| ^ 3) (hs0 : 0 < s) (hs1 : s ≤ 1) (hs2 : s ^ 2 = T)
    (hτ : 0 ≤ τ) (hτs : τ ≤ s ^ 2)
    (hQ : ‖Qv - (a * v ^ 2 + b * τ)‖ ≤ CR * (|v| ^ 3 + τ * |v| + τ ^ 2)) :
    ‖cexp (Ψv / T) * Qv - (Real.exp (-(β / (2 * T)) * v ^ 2) : ℂ) * (a * v ^ 2 + b * τ)‖ ≤
      s ^ 3 * (3 * CR + C₃ * (‖a‖ + ‖b‖)) * lapDom (β / 4) (v / s) := by
  have hT : 0 < T := by rw [← hs2]; positivity
  set c : ℝ := β / 4 with hc
  set b' : ℝ := β / (2 * T) with hb'
  set u := v / s with hu
  set R₃ := Ψv + β / 2 * v ^ 2 with hR₃
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hvu : ∀ k : ℕ, |v| ^ k = s ^ k * |u| ^ k := fun k ↦ by
    rw [hu, abs_div, abs_of_pos hs0, ← mul_pow, mul_div_cancel₀ _ hs0.ne']
  have hexp1 : -b' * v ^ 2 = -(2 * c) * u ^ 2 := by
    rw [hb', hc, hu, ← hs2]; field_simp; ring
  have hR' : ‖R₃‖ / T ≤ c * u ^ 2 := by
    rw [div_le_iff₀ hT]
    have h1 : C₃ * |v| ^ 3 ≤ β / 4 * v ^ 2 := by
      have : C₃ * |v| ≤ β / 4 := (mul_le_mul_of_nonneg_left hv hC₃).trans hCδ
      calc C₃ * |v| ^ 3 = C₃ * |v| * |v| ^ 2 := by ring
        _ ≤ β / 4 * |v| ^ 2 := by gcongr
        _ = β / 4 * v ^ 2 := by rw [sq_abs]
    have h2 : c * u ^ 2 * T = β / 4 * v ^ 2 := by
      rw [hc, hu, ← hs2]; field_simp
    linarith
  have hR'' : ‖R₃‖ / T ≤ C₃ * s * |u| ^ 3 := by
    rw [div_le_iff₀ hT]
    calc ‖R₃‖ ≤ C₃ * |v| ^ 3 := hΨ
      _ = C₃ * s * |u| ^ 3 * T := by rw [hvu, ← hs2]; ring
  have hsplit : cexp (Ψv / T) = (Real.exp (-b' * v ^ 2) : ℂ) * cexp (R₃ / T) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hR₃, hb']
    push_cast
    field_simp
    ring
  have hnT : ‖R₃ / (T : ℂ)‖ = ‖R₃‖ / T := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le]
  have hg0 : (0 : ℝ) ≤ Real.exp (-b' * v ^ 2) := (Real.exp_pos _).le
  have hgE : Real.exp (-b' * v ^ 2) * Real.exp (c * u ^ 2) = Real.exp (-c * u ^ 2) := by
    rw [← Real.exp_add, hexp1]; congr 1; ring
  have hn1 : Real.exp (-b' * v ^ 2) * ‖cexp (R₃ / T)‖ ≤ Real.exp (-c * u ^ 2) := by
    rw [← hgE]
    gcongr
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [hnT]; exact hR'
  have hn2 : Real.exp (-b' * v ^ 2) * ‖cexp (R₃ / T) - 1‖ ≤
      C₃ * s * |u| ^ 3 * Real.exp (-c * u ^ 2) := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (R₃ / T) 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one] at h
    rw [hnT] at h
    calc Real.exp (-b' * v ^ 2) * ‖cexp (R₃ / T) - 1‖ ≤
          Real.exp (-b' * v ^ 2) * (C₃ * s * |u| ^ 3 * Real.exp (c * u ^ 2)) := by
          gcongr
          refine h.trans ?_
          gcongr
      _ = C₃ * s * |u| ^ 3 * (Real.exp (-b' * v ^ 2) * Real.exp (c * u ^ 2)) := by ring
      _ = _ := by rw [hgE]
  have hmain : ‖a * v ^ 2 + b * τ‖ ≤ s ^ 2 * (‖a‖ * |u| ^ 2 + ‖b‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hτ, hvu]
    nlinarith [mul_le_mul_of_nonneg_left hτs (norm_nonneg b), norm_nonneg a, norm_nonneg b]
  have hrem : CR * (|v| ^ 3 + τ * |v| + τ ^ 2) ≤ s ^ 3 * CR * (|u| ^ 3 + |u| + 1) := by
    have h1 : τ * |v| ≤ s ^ 3 * |u| := by
      have := hvu 1
      rw [pow_one, pow_one, pow_one] at this
      rw [this]
      calc τ * (s * |u|) ≤ s ^ 2 * (s * |u|) := by gcongr
        _ = s ^ 3 * |u| := by ring
    have h2 : τ ^ 2 ≤ s ^ 3 := by
      calc τ ^ 2 ≤ (s ^ 2) ^ 2 := by gcongr
        _ = s ^ 3 * s := by ring
        _ ≤ s ^ 3 * 1 := by gcongr
        _ = s ^ 3 := mul_one _
    rw [hvu 3]
    nlinarith [mul_le_mul_of_nonneg_left h1 hCR, mul_le_mul_of_nonneg_left h2 hCR]
  have e : cexp (Ψv / T) * Qv - (Real.exp (-b' * v ^ 2) : ℂ) * (a * v ^ 2 + b * τ) =
      (Real.exp (-b' * v ^ 2) : ℂ) * cexp (R₃ / T) * (Qv - (a * v ^ 2 + b * τ)) +
      (Real.exp (-b' * v ^ 2) : ℂ) * (cexp (R₃ / T) - 1) * (a * v ^ 2 + b * τ) := by
    rw [hsplit]; ring
  have hE0 : 0 ≤ Real.exp (-c * u ^ 2) := (Real.exp_pos _).le
  have k1 := pow_le_one_add_pow_six hu0 (k := 1) (by norm_num)
  have k3 := pow_le_one_add_pow_six hu0 (k := 3) (by norm_num)
  have k5 := pow_le_one_add_pow_six hu0 (k := 5) (by norm_num)
  have k6 : |u| ^ 6 = u ^ 6 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  rw [k6, pow_one] at k1
  rw [k6] at k3 k5
  have hu6 : (0 : ℝ) ≤ u ^ 6 := by rw [← k6]; positivity
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hg0]
  calc Real.exp (-b' * v ^ 2) * ‖cexp (R₃ / T)‖ * ‖Qv - (a * v ^ 2 + b * τ)‖ +
        Real.exp (-b' * v ^ 2) * ‖cexp (R₃ / T) - 1‖ * ‖a * v ^ 2 + b * τ‖ ≤
        Real.exp (-c * u ^ 2) * (s ^ 3 * CR * (|u| ^ 3 + |u| + 1)) +
        C₃ * s * |u| ^ 3 * Real.exp (-c * u ^ 2) * (s ^ 2 * (‖a‖ * |u| ^ 2 + ‖b‖)) := by
        gcongr
        exact hQ.trans hrem
    _ = s ^ 3 * Real.exp (-c * u ^ 2) * (CR * (|u| ^ 3 + |u| + 1) +
        C₃ * (‖a‖ * |u| ^ 5 + ‖b‖ * |u| ^ 3)) := by ring
    _ ≤ s ^ 3 * Real.exp (-c * u ^ 2) * ((3 * CR + C₃ * (‖a‖ + ‖b‖)) * (1 + u ^ 6)) := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left k3 hCR, mul_le_mul_of_nonneg_left k1 hCR,
          mul_le_mul_of_nonneg_left k5 (mul_nonneg hC₃ (norm_nonneg a)),
          mul_le_mul_of_nonneg_left k3 (mul_nonneg hC₃ (norm_nonneg b)),
          mul_nonneg hCR hu6]
    _ = _ := by rw [lapDom]; ring

/-- The model integrand outside `|v| < δ`:
`|e^{−βv²/(2T)}(av² + bτ)| ≤ s⁴ K₂ (1 + u⁶)e^{−βu²/4}`. -/
lemma laplace_quad_tail {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {a b : ℂ} {v T τ s : ℝ}
    (hv : δ ≤ |v|) (hs0 : 0 < s) (hs2 : s ^ 2 = T) (hτ : 0 ≤ τ) (hτs : τ ≤ s ^ 2) :
    ‖(Real.exp (-(β / (2 * T)) * v ^ 2) : ℂ) * (a * v ^ 2 + b * τ)‖ ≤
      s ^ 4 * ((‖a‖ + ‖b‖) / δ ^ 2) * lapDom (β / 4) (v / s) := by
  have hT : 0 < T := by rw [← hs2]; positivity
  set c : ℝ := β / 4 with hc
  set b' : ℝ := β / (2 * T) with hb'
  set u := v / s with hu
  have hexp1 : -b' * v ^ 2 = -(2 * c) * u ^ 2 := by
    rw [hb', hc, hu, ← hs2]; field_simp; ring
  have hv2 : |v| ^ 2 = s ^ 2 * u ^ 2 := by
    rw [hu, sq_abs, ← mul_pow, mul_div_cancel₀ _ hs0.ne']
  have h1 : 1 ≤ s ^ 2 * u ^ 2 / δ ^ 2 := by
    rw [one_le_div (by positivity), ← hv2]
    gcongr
  have hmain : ‖a * v ^ 2 + b * τ‖ ≤ s ^ 2 * (‖a‖ * u ^ 2 + ‖b‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hτ, hv2]
    nlinarith [mul_le_mul_of_nonneg_left hτs (norm_nonneg b), norm_nonneg a, norm_nonneg b]
  have hge : Real.exp (-b' * v ^ 2) ≤ Real.exp (-c * u ^ 2) := by
    rw [hexp1]
    refine Real.exp_le_exp.2 ?_
    nlinarith [sq_nonneg u]
  have e2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have e4 : |u| ^ 4 = u ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have e6 : |u| ^ 6 = u ^ 6 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have k2 : u ^ 2 ≤ 1 + u ^ 6 := by
    have := pow_le_one_add_pow_six (abs_nonneg u) (k := 2) (by norm_num)
    rwa [e2, e6] at this
  have k4 : u ^ 4 ≤ 1 + u ^ 6 := by
    have := pow_le_one_add_pow_six (abs_nonneg u) (k := 4) (by norm_num)
    rwa [e4, e6] at this
  have hE0 : 0 ≤ Real.exp (-c * u ^ 2) := (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-b' * v ^ 2) * ‖a * (v : ℂ) ^ 2 + b * τ‖ ≤
        Real.exp (-c * u ^ 2) * (s ^ 2 * (‖a‖ * u ^ 2 + ‖b‖)) := by gcongr
    _ ≤ Real.exp (-c * u ^ 2) * (s ^ 2 * (‖a‖ * u ^ 2 + ‖b‖)) * (s ^ 2 * u ^ 2 / δ ^ 2) :=
        le_mul_of_one_le_right (by positivity) h1
    _ = s ^ 4 * Real.exp (-c * u ^ 2) * ((‖a‖ * u ^ 4 + ‖b‖ * u ^ 2) / δ ^ 2) := by ring
    _ ≤ s ^ 4 * Real.exp (-c * u ^ 2) * ((‖a‖ * (1 + u ^ 6) + ‖b‖ * (1 + u ^ 6)) / δ ^ 2) := by
        gcongr
    _ = _ := by rw [lapDom]; ring

/-- **Laplace's method with an amplitude vanishing to second order.** -/
theorem laplace_quad {β δ C₃ CR : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hC₃ : 0 ≤ C₃)
    (hCδ : C₃ * δ ≤ β / 4) (hCR : 0 ≤ CR) {Ψ : ℝ → ℂ}
    (hΨ : ∀ v : ℝ, |v| ≤ δ → ‖Ψ v + β / 2 * v ^ 2‖ ≤ C₃ * |v| ^ 3) (a b : ℂ) :
    ∃ C : ℝ, ∀ T τ : ℝ, 0 < T → T ≤ 1 → 0 ≤ τ → τ ≤ T → ∀ Q : ℝ → ℂ,
      (∀ v : ℝ, |v| ≤ δ → ‖Q v - (a * v ^ 2 + b * τ)‖ ≤ CR * (|v| ^ 3 + τ * |v| + τ ^ 2)) →
      IntervalIntegrable (fun v ↦ cexp (Ψ v / T) * Q v) volume (-δ) δ →
      ‖(∫ v in -δ..δ, cexp (Ψ v / T) * Q v) -
        (√(2 * π * T / β) : ℝ) * (a * T / β + b * τ)‖ ≤ C * T ^ 2 := by
  set c : ℝ := β / 4 with hc
  have hc0 : 0 < c := by positivity
  set M := ∫ u, lapDom c u with hM
  have hM0 : 0 ≤ M := integral_lapDom_nonneg c
  set K₁ : ℝ := 3 * CR + C₃ * (‖a‖ + ‖b‖) with hK₁
  set K₂ : ℝ := (‖a‖ + ‖b‖) / δ ^ 2 with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨M * (K₁ + K₂), fun T τ hT hT1 hτ hτT Q hQ hint ↦ ?_⟩
  set s := √T with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hT
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hT1
  have hτs : τ ≤ s ^ 2 := by rw [hs2]; exact hτT
  -- the model integrand
  set b' : ℝ := β / (2 * T) with hb'
  have hb'0 : 0 < b' := by positivity
  set P : ℝ → ℂ := fun v ↦ (Real.exp (-b' * v ^ 2) : ℂ) * (a * v ^ 2 + b * τ) with hP
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hDi : Integrable fun v : ℝ ↦ lapDom c (v / s) :=
    (integrable_lapDom hc0).comp_div hs0.ne'
  have hDint : ∫ v, lapDom c (v / s) = s * M := integral_lapDom_div c hs0
  -- the difference of the integrals over `[−δ, δ]`
  have hδ' : -δ ≤ δ := by linarith
  have hPi : IntervalIntegrable P volume (-δ) δ := hPc.intervalIntegrable _ _
  have hii : ‖(∫ v in -δ..δ, cexp (Ψ v / T) * Q v) - ∫ v in -δ..δ, P v‖ ≤ T ^ 2 * K₁ * M := by
    rw [← intervalIntegral.integral_sub hint hPi]
    refine (intervalIntegral.norm_integral_le_of_norm_le hδ' (g := fun v ↦
      s ^ 3 * K₁ * lapDom c (v / s)) (Eventually.of_forall fun v hv ↦ ?_)
      ((hDi.const_mul _).intervalIntegrable)).trans ?_
    · have hv' : |v| ≤ δ := abs_le.2 ⟨hv.1.le, hv.2⟩
      exact laplace_quad_pt hβ hC₃ hCδ hCR hv' (hΨ v hv') hs0 hs1 hs2 hτ hτs (hQ v hv')
    · rw [intervalIntegral.integral_of_le hδ']
      refine (setIntegral_le_integral (hDi.const_mul _)
        (Eventually.of_forall fun v ↦ mul_nonneg (by positivity) (lapDom_nonneg _ _))).trans_eq ?_
      rw [MeasureTheory.integral_const_mul, hDint, ← hs2]
      ring
  -- the tails of the model
  have hg2 : Integrable fun v : ℝ ↦ v ^ 2 * Real.exp (-b' * v ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb'0 (s := 2) (by norm_num)
    simpa [Real.rpow_two] using this
  have hg0 : Integrable fun v : ℝ ↦ Real.exp (-b' * v ^ 2) := integrable_exp_neg_mul_sq hb'0
  have hPe : P = fun v ↦ a * ((v ^ 2 * Real.exp (-b' * v ^ 2) : ℝ) : ℂ) +
      b * τ * ((Real.exp (-b' * v ^ 2) : ℝ) : ℂ) := by
    funext v; rw [hP]; push_cast; ring
  have hg2c : Integrable fun v : ℝ ↦ a * ((v ^ 2 * Real.exp (-b' * v ^ 2) : ℝ) : ℂ) :=
    hg2.ofReal.const_mul a
  have hg0c : Integrable fun v : ℝ ↦ b * τ * ((Real.exp (-b' * v ^ 2) : ℝ) : ℂ) :=
    hg0.ofReal.const_mul (b * τ)
  have hPint : Integrable P := by
    rw [hPe]
    exact hg2c.add hg0c
  have htail : ∀ v : ℝ, v ∈ (Ioc (-δ) δ)ᶜ → ‖P v‖ ≤ s ^ 4 * K₂ * lapDom c (v / s) :=
    fun v hv ↦ by
    have hvδ : δ ≤ |v| := by
      rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h.le
    exact laplace_quad_tail hβ hδ hvδ hs0 hs2 hτ hτs
  have hiii : ‖(∫ v, P v) - ∫ v in -δ..δ, P v‖ ≤ T ^ 2 * K₂ * M := by
    rw [intervalIntegral.integral_of_le hδ', ← integral_add_compl measurableSet_Ioc hPint,
      add_sub_cancel_left]
    refine (norm_integral_le_of_norm_le (g := fun v ↦ s ^ 4 * K₂ * lapDom c (v / s))
      (hDi.const_mul _).integrableOn
      ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall htail))).trans ?_
    refine (setIntegral_le_integral (hDi.const_mul _)
      (Eventually.of_forall fun v ↦ mul_nonneg (by positivity) (lapDom_nonneg _ _))).trans ?_
    rw [MeasureTheory.integral_const_mul, hDint, ← hs2]
    have : s ^ 4 * K₂ * (s * M) = (s ^ 2) ^ 2 * K₂ * M * s := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) hs1
  -- the Gaussian integrals
  have hiv : ∫ v, P v = (√(2 * π * T / β) : ℝ) * (a * T / β + b * τ) := by
    rw [hPe]
    beta_reduce
    rw [integral_add hg2c hg0c,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal,
      integral_gaussian, integral_sq_mul_gaussian hb'0]
    have e1 : π / b' = 2 * π * T / β := by rw [hb']; field_simp
    have e2 : 2 * b' = β / T := by rw [hb']; field_simp
    rw [e1, e2]
    push_cast
    field_simp
  rw [← hiv]
  calc ‖(∫ v in -δ..δ, cexp (Ψ v / T) * Q v) - ∫ v, P v‖ ≤
        ‖(∫ v in -δ..δ, cexp (Ψ v / T) * Q v) - ∫ v in -δ..δ, P v‖ +
        ‖(∫ v, P v) - ∫ v in -δ..δ, P v‖ := by
        rw [← norm_neg ((∫ v, P v) - ∫ v in -δ..δ, P v)]
        refine le_of_eq_of_le ?_ (norm_add_le _ _)
        congr 1; ring
    _ ≤ T ^ 2 * K₁ * M + T ^ 2 * K₂ * M := add_le_add hii hiii
    _ = M * (K₁ + K₂) * T ^ 2 := by ring

end QSeries.Analytic
