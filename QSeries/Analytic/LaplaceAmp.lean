module

public import QSeries.Analytic.LaplaceMethod
import Mathlib.Tactic

/-!
# Laplace's method with complex `t` and an amplitude

The version of `laplace_method` (`QSeries.Analytic.LaplaceMethod`) in which the integrand `f`
is close to `e^{V/t}·g` near the saddle, with an amplitude `g` that is only `C¹`-close to its
linear Taylor polynomial `g₀ + g₁s` (`|g(s) − g₀ − g₁s| ≤ Ls²` for `|s| ≤ r`) and bounded by
`Ce^{C|s|}` everywhere. This is needed for integrands with an extra factor `e^{w}`, where
`g(s) = e^{w₁ + s}` is not `1 + O(t)` near the saddle; its linear term integrates to `0`.

With `T = |t|`, under the hypotheses (Taylor), (L1) of `laplace_method` and
`|f(s)| ≤ Ce^{C|s|}|e^{V(s)/t}|` (all `s`), `|f(s) − e^{V(s)/t}g(s)| ≤ CT|e^{V(s)/t}|`
(`|s| ≤ r`), `laplace_amp` gives
`|∫ f − (2πt/(−A₂))^{1/2}e^{V₀/t}g₀| ≤ K·T^{3/2}·|e^{V₀/t}|`, uniformly for `T ≤ T₀`, with
`T₀`, `K` depending only on `c, r, C₄, C, Φ₃, G₀, G₁, L`. `laplace_amp_rel` is the relative
form, given `0 < |A₂| ≤ A` and `|g₀| ≥ γ > 0`.

`laplace_method_amp` is the special case of a first-order amplitude `1 + g₁s` with the weaker
local hypothesis `|f(s) − (1 + g₁s)e^{V(s)/t}| ≤ C(T + s²)|e^{V(s)/t}|` (`|s| ≤ r`), giving
`|∫ f − (2πt/(−A₂))^{1/2}e^{V₀/t}| ≤ K·T^{3/2}·|e^{V₀/t}|`; `laplace_method_amp_rel` is its
relative form (`0 < |A₂| ≤ A`). It applies `laplace_amp` to `e^{V/t}(1 + g₁s)` and bounds the
rest by `lm_remainder`, using `s²e^{−cs²/T} ≤ (2/c)·T·e^{−cs²/(2T)}`.

The proof is that of `laplace_method`: the main term `∫ e^{Ψ/T}g` is handled by
`laplace_line` with amplitude `g`, the remainder `f − e^{V/t}g` by `lm_remainder`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

lemma lma_exp_le {c m C T s y : ℝ} (hT : 0 < T) (hC : 0 ≤ C)
    (h : -(c * m) + C * T * |s| ≤ y * T) :
    Real.exp (-(c * m) / T) * (C * Real.exp (C * |s|)) ≤ C * Real.exp y := by
  rw [mul_left_comm, ← Real.exp_add]
  gcongr
  have e : -(c * m) / T + C * |s| = (-(c * m) + C * T * |s|) / T := by field_simp
  rw [e, div_le_iff₀ hT]; exact h

set_option maxHeartbeats 1000000 in
/-- **Laplace's method with complex `t` and amplitude `g`** (absolute error
`O(|t|^{3/2})·|e^{V₀/t}|`). -/
theorem laplace_amp {c r C₄ Φ3 C G0 G1 L : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hL : 0 ≤ L) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 g0 g1 : ℂ) (V f g : ℝ → ℂ),
      ‖A3‖ ≤ Φ3 → ‖g0‖ ≤ G0 → ‖g1‖ ≤ G1 → Measurable V → Measurable g →
      AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, |s| ≤ r → ‖g s - g0 - g1 * s‖ ≤ L * s ^ 2) →
      (∀ s : ℝ, ‖g s‖ ≤ C * Real.exp (C * |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) * g s‖ ≤ C * ‖t‖ * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) * g0‖ ≤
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
  obtain ⟨CL, hCL⟩ := laplace_line (β₀ := c) (δ := δ) (Φ3 := Φ3) (C₄ := C₄) (G0 := G0)
    (G1 := G1) (L := L) (A := C) (c₁ := c * δ / 2) hc hδp hΦ3 hC₄ hG0 hG1 hL hC
    (by positivity) hsmall
  -- the remainder scale
  set ρ : ℝ := min r 1 with hρdef
  have hρp : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  set T₀ : ℝ := min 1 (min (c * ρ / (2 * (2 * C + 1))) (c * δ / (2 * (C + 1)))) with hT₀
  have hT₀p : 0 < T₀ := by positivity
  refine ⟨T₀, hT₀p, |CL| + lmK c ρ (2 * C), fun t ht htT V0 A2 A3 g0 g1 V f g hA3 hg0 hg1 hVm
    hgm hfm hTay hL1 hgT hgb hfb hfl ↦ ?_⟩
  set T : ℝ := ‖t‖ with hTdef
  have hT : 0 < T := norm_pos_iff.2 ht
  have hT1 : T ≤ 1 := htT.trans (min_le_left _ _)
  have hTc : T ≤ c * ρ / (2 * (2 * C + 1)) :=
    htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTδ : T ≤ c * δ / (2 * (C + 1)) :=
    htT.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCT : C * T ≤ c * δ / 2 := by
    rw [le_div_iff₀ (by positivity)] at hTδ; nlinarith
  have hCT1 : C * T ≤ c / 2 := by nlinarith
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
  have hEg : ∀ s : ℝ, ‖cexp (Ψ s / T) * g s‖ ≤
      Real.exp (-(c * min (s ^ 2) |s|) / T) * (C * Real.exp (C * |s|)) := fun s ↦ by
    rw [norm_mul]; gcongr; exacts [hEn s, hgb s]
  have hsplit : ∀ s : ℝ, cexp (V s / t) = cexp (V0 / t) * cexp (Ψ s / T) := fun s ↦
    lm_exp_split ht V0 (V s)
  -- integrability of `e^{Ψ/T}g`
  have hκ0 : 0 < c / (2 * T) := by positivity
  have hEi : Integrable fun s ↦ cexp (Ψ s / T) * g s := by
    have hmeas : AEStronglyMeasurable (fun s ↦ cexp (Ψ s / T) * g s) := by
      apply Measurable.aestronglyMeasurable
      simp only [hΨ]; fun_prop
    refine Integrable.mono'
      ((lm_integrable_exp_neg_abs hκ0).const_mul (C * Real.exp (c / T)))
      hmeas (Eventually.of_forall fun s ↦ ?_)
    refine (hEg s).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    apply lma_exp_le hT hC
    have := lm_min_ge s
    have e : (c / T + -(c / (2 * T) * |s|)) * T = c - c / 2 * |s| := by field_simp; ring
    rw [e]
    have : C * T * |s| ≤ c / 2 * |s| := mul_le_mul_of_nonneg_right hCT1 (abs_nonneg s)
    nlinarith
  -- the main term
  have hmain := hCL T hT hT1 β φ g0 g1 Ψ g hβre hφn hg0 hg1 hTayΨ
    (fun v hv ↦ hgT v (hv.trans hδr)) (fun v hv ↦ by
      refine (hEg v).trans (lma_exp_le hT hC ?_)
      have := lm_min_ge_mul hδp hδ1 hv
      have e : -(c * δ / 2 * |v| / T) * T = -(c * δ / 2 * |v|) := by field_simp
      rw [e]
      have : C * T * |v| ≤ c * δ / 2 * |v| := mul_le_mul_of_nonneg_right hCT (abs_nonneg v)
      nlinarith) hEi
  have hβ2 : 2 * π * (T : ℂ) / β = 2 * π * t / -A2 := by
    have hTc : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    have hA2 : A2 ≠ 0 := by
      rintro rfl; simp [hβ] at hβre; linarith
    simp only [hβ, hu]; field_simp
  rw [hβ2] at hmain
  -- the remainder `f − e^{V/t}g`
  set N0 := ‖cexp (V0 / t)‖ with hN0
  have hN0p : 0 ≤ N0 := norm_nonneg _
  have hVi : Integrable fun s ↦ cexp (V s / t) * g s := by
    have : (fun s ↦ cexp (V s / t) * g s) = fun s ↦ cexp (V0 / t) * (cexp (Ψ s / T) * g s) := by
      funext s; rw [hsplit, mul_assoc]
    rw [this]; exact hEi.const_mul _
  have hN : ∀ s, ‖cexp (V s / t)‖ = N0 * ‖cexp (Ψ s / T)‖ := fun s ↦ by rw [hsplit, norm_mul]
  have hTc2 : T ≤ c * ρ / (2 * (2 * C + 1)) := hTc
  obtain ⟨hRi, hR⟩ := lm_remainder (C := 2 * C) (g := fun s ↦ f s - cexp (V s / t) * g s)
    hc hρp (by positivity) hT hT1 hTc2 hN0p
    (hfm.sub hVi.aestronglyMeasurable) (fun s hs ↦ by
      refine (hfl s (hs.trans hρr)).trans ?_
      rw [hN]
      have hmin : min (s ^ 2) |s| = s ^ 2 := by
        apply min_eq_left; rw [← sq_abs]; nlinarith [abs_nonneg s]
      have h1 := hEn s
      rw [hmin, show -(c * s ^ 2) / T = -(c / T) * s ^ 2 by ring] at h1
      have h2 : C * T ≤ 2 * C * T := by nlinarith
      gcongr) (fun s hs ↦ by
      have hsum : ‖f s - cexp (V s / t) * g s‖ ≤
          (2 * C * Real.exp (C * |s|)) * ‖cexp (V s / t)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
        have := hfb s
        have := mul_le_mul_of_nonneg_left (hgb s) (norm_nonneg (cexp (V s / t)))
        linarith
      refine hsum.trans ?_
      rw [hN]
      have hmin := lm_min_ge_mul hρp hρ1 hs.le
      have h1 : ‖cexp (Ψ s / T)‖ ≤ Real.exp (-(c * ρ * |s|) / T) := by
        refine (hEn s).trans (Real.exp_le_exp.2 ?_)
        rw [div_le_div_iff_of_pos_right hT]; nlinarith
      have hCe : 2 * C * Real.exp (C * |s|) ≤ (2 * C + 1) * Real.exp (2 * C * |s|) := by
        have := Real.exp_le_exp.2 (show C * |s| ≤ 2 * C * |s| by
          nlinarith [abs_nonneg s])
        have := Real.exp_pos (2 * C * |s|)
        nlinarith
      gcongr)
  have hfi : Integrable f := by
    have := hRi.add hVi
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp
  refine ⟨hfi, ?_⟩
  have hVint : ∫ s, cexp (V s / t) * g s = cexp (V0 / t) * ∫ s, cexp (Ψ s / T) * g s := by
    simp_rw [hsplit, mul_assoc]; rw [integral_const_mul]
  have hfeq : ∫ s, f s = (∫ s, (f s - cexp (V s / t) * g s)) +
      cexp (V0 / t) * ∫ s, cexp (Ψ s / T) * g s := by
    rw [← hVint, ← integral_add hRi hVi]; congr 1; funext s; ring
  rw [hfeq]
  set M := (2 * π * t / -A2) ^ (1 / 2 : ℂ)
  have e : (∫ s, (f s - cexp (V s / t) * g s)) + cexp (V0 / t) * (∫ s, cexp (Ψ s / T) * g s) -
      M * cexp (V0 / t) * g0 = (∫ s, (f s - cexp (V s / t) * g s)) +
      cexp (V0 / t) * ((∫ s, cexp (Ψ s / T) * g s) - M * g0) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hCL' : ‖(∫ s, cexp (Ψ s / T) * g s) - M * g0‖ ≤ |CL| * T ^ (3 / 2 : ℝ) :=
    hmain.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hR' : ‖∫ s, (f s - cexp (V s / t) * g s)‖ ≤ N0 * (lmK c ρ (2 * C) * T ^ (3 / 2 : ℝ)) :=
    hR
  calc ‖∫ s, (f s - cexp (V s / t) * g s)‖ + N0 * ‖(∫ s, cexp (Ψ s / T) * g s) - M * g0‖
      ≤ N0 * (lmK c ρ (2 * C) * T ^ (3 / 2 : ℝ)) + N0 * (|CL| * T ^ (3 / 2 : ℝ)) := by
        gcongr
    _ = _ := by ring

/-- **Laplace's method with complex `t` and amplitude `g`, relative form**: under the
hypotheses of `laplace_amp`, `0 < |A₂| ≤ A` and `|g₀| ≥ γ > 0`, with
`M = (2πt/(−A₂))^{1/2}e^{V₀/t}g₀`, `|∫ f − M| ≤ K·|t|·|M|`. -/
theorem laplace_amp_rel {c r C₄ Φ3 C G0 G1 L A γ : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hC₄ : 0 ≤ C₄) (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hG0 : 0 ≤ G0) (hG1 : 0 ≤ G1) (hL : 0 ≤ L)
    (hA : 0 < A) (hγ : 0 < γ) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 g0 g1 : ℂ) (V f g : ℝ → ℂ),
      A2 ≠ 0 → ‖A2‖ ≤ A → γ ≤ ‖g0‖ →
      ‖A3‖ ≤ Φ3 → ‖g0‖ ≤ G0 → ‖g1‖ ≤ G1 → Measurable V → Measurable g →
      AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, |s| ≤ r → ‖g s - g0 - g1 * s‖ ≤ L * s ^ 2) →
      (∀ s : ℝ, ‖g s‖ ≤ C * Real.exp (C * |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r → ‖f s - cexp (V s / t) * g s‖ ≤ C * ‖t‖ * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) * g0‖ ≤
        K * ‖t‖ * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t) * g0‖ := by
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp hc hr hC₄ hΦ3 hC hG0 hG1 hL
  refine ⟨T₀, hT₀, |K| * Real.sqrt (A / (2 * π)) / γ, fun t ht htT V0 A2 A3 g0 g1 V f g hA2
    hA2A hγg hA3 hg0 hg1 hVm hgm hfm hTay hL1 hgT hgb hfb hfl ↦ ?_⟩
  obtain ⟨hfi, hb⟩ := hK t ht htT V0 A2 A3 g0 g1 V f g hA3 hg0 hg1 hVm hgm hfm hTay hL1 hgT
    hgb hfb hfl
  refine ⟨hfi, hb.trans ?_⟩
  have hpi := Real.pi_pos
  set T := ‖t‖
  have hT : 0 < T := norm_pos_iff.2 ht
  have hA2n : 0 < ‖A2‖ := norm_pos_iff.2 hA2
  rw [norm_mul, norm_mul, lm_norm_sqrt, norm_div, norm_neg, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_two, Real.norm_of_nonneg hpi.le, lm_T32 hT]
  set N0 := ‖cexp (V0 / t)‖
  have hN0 : 0 ≤ N0 := norm_nonneg _
  have hsq : Real.sqrt T ≤ Real.sqrt (A / (2 * π)) * Real.sqrt (2 * π * T / ‖A2‖) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [show A / (2 * π) * (2 * π * T / ‖A2‖) = T * (A / ‖A2‖) by field_simp]
    have : 1 ≤ A / ‖A2‖ := by rw [le_div_iff₀ hA2n]; linarith
    nlinarith
  have hg1' : 1 ≤ ‖g0‖ / γ := by rw [le_div_iff₀ hγ]; linarith
  set S := Real.sqrt (A / (2 * π)) * Real.sqrt (2 * π * T / ‖A2‖)
  have hS : 0 ≤ S := by positivity
  calc K * (T * Real.sqrt T) * N0 ≤ |K| * (T * Real.sqrt T) * N0 := by
        gcongr; exact le_abs_self K
    _ ≤ |K| * (T * S) * N0 := by gcongr
    _ ≤ |K| * (T * S) * N0 * (‖g0‖ / γ) := le_mul_of_one_le_right (by positivity) hg1'
    _ = _ := by simp only [S, T]; field_simp

lemma lmb_sq_exp {c T s : ℝ} (hc : 0 < c) (hT : 0 < T) :
    s ^ 2 * Real.exp (-(c / T) * s ^ 2) ≤ 2 / c * T * Real.exp (-(c / 2 / T) * s ^ 2) := by
  set x : ℝ := c / 2 / T * s ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have e1 : -(c / T) * s ^ 2 = -(c / 2 / T) * s ^ 2 + -x := by rw [hx]; ring
  have e2 : s ^ 2 = 2 / c * T * x := by rw [hx]; field_simp
  rw [e1, Real.exp_add]
  have h2 : x * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]; exact h1
  have h3 : 0 ≤ Real.exp (-(c / 2 / T) * s ^ 2) := (Real.exp_pos _).le
  calc s ^ 2 * (Real.exp (-(c / 2 / T) * s ^ 2) * Real.exp (-x))
      = 2 / c * T * Real.exp (-(c / 2 / T) * s ^ 2) * (x * Real.exp (-x)) := by
        rw [e2]; ring
    _ ≤ 2 / c * T * Real.exp (-(c / 2 / T) * s ^ 2) * 1 := by gcongr
    _ = _ := mul_one _

lemma lmb_amp_bound {G1 : ℝ} (hG1 : 0 ≤ G1) (g1 : ℂ) (hg1 : ‖g1‖ ≤ G1) (s : ℝ) :
    ‖1 + g1 * s‖ ≤ (1 + G1) * Real.exp ((1 + G1) * |s|) := by
  have h1 : ‖1 + g1 * s‖ ≤ 1 + G1 * |s| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
  have h2 : 1 + G1 * |s| ≤ Real.exp ((1 + G1) * |s|) := by
    have := Real.add_one_le_exp ((1 + G1) * |s|)
    nlinarith [abs_nonneg s]
  have h3 : Real.exp ((1 + G1) * |s|) ≤ (1 + G1) * Real.exp ((1 + G1) * |s|) := by
    have := Real.exp_pos ((1 + G1) * |s|)
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **Laplace's method with complex `t` and a first-order amplitude** (absolute error
`O(|t|^{3/2})·|e^{V₀/t}|`). -/
theorem laplace_method_amp {c r C₄ Φ3 C G1 : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hG1 : 0 ≤ G1) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 g1 : ℂ) (V f : ℝ → ℂ),
      ‖A3‖ ≤ Φ3 → ‖g1‖ ≤ G1 → Measurable V → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r →
        ‖f s - (1 + g1 * s) * cexp (V s / t)‖ ≤ C * (‖t‖ + s ^ 2) * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ≤
        K * ‖t‖ ^ (3 / 2 : ℝ) * ‖cexp (V0 / t)‖ := by
  set Ca : ℝ := 1 + G1 with hCa
  have hCa0 : 0 ≤ Ca := by positivity
  obtain ⟨Ta, hTa, Ka, hKa⟩ := laplace_amp (G0 := 1) (L := 0) hc hr hC₄ hΦ3 hCa0 zero_le_one
    hG1 le_rfl
  set C2 : ℝ := C * (1 + 2 / c) + C + Ca with hC2
  have hC2p : 0 ≤ C2 := by positivity
  set ρ : ℝ := min r 1 with hρdef
  have hρp : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hρr : ρ ≤ r := min_le_left _ _
  have hc2 : 0 < c / 2 := by positivity
  set T₀ : ℝ := min Ta (min 1 (c / 2 * ρ / (2 * (C2 + 1)))) with hT₀
  have hT₀p : 0 < T₀ := by positivity
  refine ⟨T₀, hT₀p, |Ka| + lmK (c / 2) ρ C2, fun t ht htT V0 A2 A3 g1 V f hA3 hg1 hVm hfm
    hTay hL1 hfb hfl ↦ ?_⟩
  set T : ℝ := ‖t‖ with hTdef
  have hT : 0 < T := norm_pos_iff.2 ht
  have hTa' : T ≤ Ta := htT.trans (min_le_left _ _)
  have hT1 : T ≤ 1 := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTc : T ≤ c / 2 * ρ / (2 * (C2 + 1)) :=
    htT.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the main term, from `laplace_amp` with `g = 1 + g₁s`
  set f1 : ℝ → ℂ := fun s ↦ cexp (V s / t) * (1 + g1 * s) with hf1
  have hf1m : AEStronglyMeasurable f1 := by
    apply Measurable.aestronglyMeasurable; simp only [hf1]; fun_prop
  obtain ⟨hf1i, hf1b⟩ := hKa t ht hTa' V0 A2 A3 1 g1 V f1 (fun s ↦ 1 + g1 * s) hA3
    (by simp) hg1 hVm (by fun_prop) hf1m hTay hL1 (fun s _ ↦ by simp)
    (lmb_amp_bound hG1 g1 hg1) (fun s ↦ by
      simp only [hf1]; rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (lmb_amp_bound hG1 g1 hg1 s) (norm_nonneg _))
    (fun s _ ↦ by simp only [hf1, sub_self, norm_zero]; positivity)
  rw [mul_one] at hf1b
  -- the remainder `f − f₁`
  set u : ℂ := ((T : ℝ) : ℂ) / t with hu
  set Ψ : ℝ → ℂ := fun s ↦ (V s - V0) * u with hΨ
  have hEn : ∀ s : ℝ, ‖cexp (Ψ s / T)‖ ≤ Real.exp (-(c * min (s ^ 2) |s|) / T) := by
    intro s
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    rw [show Ψ s / (T : ℂ) = Ψ s * ((1 / T : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal,
      div_eq_mul_one_div (-(c * _))]
    exact mul_le_mul_of_nonneg_right (hL1 s) (by positivity)
  have hsplit : ∀ s : ℝ, cexp (V s / t) = cexp (V0 / t) * cexp (Ψ s / T) := fun s ↦
    lm_exp_split ht V0 (V s)
  set N0 := ‖cexp (V0 / t)‖ with hN0
  have hN0p : 0 ≤ N0 := norm_nonneg _
  have hN : ∀ s, ‖cexp (V s / t)‖ = N0 * ‖cexp (Ψ s / T)‖ := fun s ↦ by rw [hsplit, norm_mul]
  obtain ⟨hRi, hR⟩ := lm_remainder (c := c / 2) (C := C2) (g := fun s ↦ f s - f1 s)
    hc2 hρp hC2p hT hT1 hTc hN0p (hfm.sub hf1m) (fun s hs ↦ by
      have h0 := hfl s (hs.trans hρr)
      rw [show (1 + g1 * s) * cexp (V s / t) = f1 s by simp only [hf1]; ring] at h0
      refine h0.trans ?_
      rw [hN]
      have hmin : min (s ^ 2) |s| = s ^ 2 := by
        apply min_eq_left; rw [← sq_abs]; nlinarith [abs_nonneg s, abs_nonneg s]
      have h1 := hEn s
      rw [hmin, show -(c * s ^ 2) / T = -(c / T) * s ^ 2 by ring] at h1
      have h2 := lmb_sq_exp (s := s) hc hT
      have h3 : Real.exp (-(c / T) * s ^ 2) ≤ Real.exp (-(c / 2 / T) * s ^ 2) := by
        apply Real.exp_le_exp.2
        have : c / 2 / T * s ^ 2 ≤ c / T * s ^ 2 := by
          gcongr; linarith
        linarith
      have hE0 : 0 ≤ ‖cexp (Ψ s / T)‖ := norm_nonneg _
      have h4 : C * (T + s ^ 2) * ‖cexp (Ψ s / T)‖ ≤
          C * (T * Real.exp (-(c / 2 / T) * s ^ 2) + s ^ 2 * Real.exp (-(c / T) * s ^ 2)) := by
        rw [mul_assoc]; gcongr
        calc (T + s ^ 2) * ‖cexp (Ψ s / T)‖ ≤ (T + s ^ 2) * Real.exp (-(c / T) * s ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ _ := by nlinarith [sq_nonneg s]
      have h5 : C * (T * Real.exp (-(c / 2 / T) * s ^ 2) + s ^ 2 * Real.exp (-(c / T) * s ^ 2))
          ≤ C2 * T * Real.exp (-(c / 2 / T) * s ^ 2) := by
        have hE := Real.exp_pos (-(c / 2 / T) * s ^ 2)
        have h6 : C * (1 + 2 / c) ≤ C2 := by rw [hC2]; linarith
        have h7 : C * (s ^ 2 * Real.exp (-(c / T) * s ^ 2)) ≤
            C * (2 / c * T * Real.exp (-(c / 2 / T) * s ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hC
        have h8 : C * (1 + 2 / c) * (T * Real.exp (-(c / 2 / T) * s ^ 2)) ≤
            C2 * (T * Real.exp (-(c / 2 / T) * s ^ 2)) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
        nlinarith
      calc C * (T + s ^ 2) * (N0 * ‖cexp (Ψ s / T)‖)
          = N0 * (C * (T + s ^ 2) * ‖cexp (Ψ s / T)‖) := by ring
        _ ≤ N0 * (C2 * T * Real.exp (-(c / 2 / T) * s ^ 2)) :=
          mul_le_mul_of_nonneg_left (h4.trans h5) hN0p
        _ = C2 * T * (N0 * Real.exp (-(c / 2 / T) * s ^ 2)) := by ring) (fun s hs ↦ by
      have hsum : ‖f s - f1 s‖ ≤ (C2 + 1) * Real.exp (C2 * |s|) * ‖cexp (V s / t)‖ := by
        refine (norm_sub_le _ _).trans ?_
        have h1 := hfb s
        have h2 : ‖f1 s‖ ≤ Ca * Real.exp (Ca * |s|) * ‖cexp (V s / t)‖ := by
          simp only [hf1]; rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (lmb_amp_bound hG1 g1 hg1 s) (norm_nonneg _)
        have hC1 : 0 ≤ C * (1 + 2 / c) := by positivity
        have hCs : C ≤ C2 := by rw [hC2]; linarith
        have hCas : Ca ≤ C2 := by rw [hC2]; linarith
        have e1 : Real.exp (C * |s|) ≤ Real.exp (C2 * |s|) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCs (abs_nonneg s))
        have e2 : Real.exp (Ca * |s|) ≤ Real.exp (C2 * |s|) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCas (abs_nonneg s))
        have hE := norm_nonneg (cexp (V s / t))
        have hX := Real.exp_pos (C2 * |s|)
        have k1 : C * Real.exp (C * |s|) ≤ C * Real.exp (C2 * |s|) :=
          mul_le_mul_of_nonneg_left e1 hC
        have k2 : Ca * Real.exp (Ca * |s|) ≤ Ca * Real.exp (C2 * |s|) :=
          mul_le_mul_of_nonneg_left e2 hCa0
        have k3 : C + Ca ≤ C2 + 1 := by rw [hC2]; linarith
        have k4 : (C * Real.exp (C * |s|) + Ca * Real.exp (Ca * |s|)) ≤
            (C2 + 1) * Real.exp (C2 * |s|) := by nlinarith
        have := mul_le_mul_of_nonneg_right k4 hE
        nlinarith
      refine hsum.trans ?_
      rw [hN]
      have hmin := lm_min_ge_mul hρp hρ1 hs.le
      have h1 : ‖cexp (Ψ s / T)‖ ≤ Real.exp (-(c / 2 * ρ * |s|) / T) := by
        refine (hEn s).trans (Real.exp_le_exp.2 ?_)
        rw [div_le_div_iff_of_pos_right hT]
        have k1 : c * (ρ * |s|) ≤ c * min (s ^ 2) |s| := mul_le_mul_of_nonneg_left hmin hc.le
        have k2 : 0 ≤ c * (ρ * |s|) := by positivity
        nlinarith
      gcongr)
  have hfi : Integrable f := by
    have := hRi.add hf1i
    refine this.congr (Eventually.of_forall fun s ↦ ?_)
    simp
  refine ⟨hfi, ?_⟩
  have hfeq : ∫ s, f s = (∫ s, (f s - f1 s)) + ∫ s, f1 s := by
    rw [← integral_add hRi hf1i]; congr 1; funext s; ring
  rw [hfeq]
  set M := (2 * π * t / -A2) ^ (1 / 2 : ℂ) * cexp (V0 / t)
  have e : (∫ s, (f s - f1 s)) + (∫ s, f1 s) - M = (∫ s, (f s - f1 s)) + ((∫ s, f1 s) - M) := by
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hR' : ‖∫ s, (f s - f1 s)‖ ≤ N0 * (lmK (c / 2) ρ C2 * T ^ (3 / 2 : ℝ)) := hR
  have hKa' : Ka * T ^ (3 / 2 : ℝ) * N0 ≤ |Ka| * T ^ (3 / 2 : ℝ) * N0 := by
    gcongr; exact le_abs_self Ka
  calc ‖∫ s, (f s - f1 s)‖ + ‖(∫ s, f1 s) - M‖
      ≤ N0 * (lmK (c / 2) ρ C2 * T ^ (3 / 2 : ℝ)) + |Ka| * T ^ (3 / 2 : ℝ) * N0 := by
        linarith
    _ = _ := by ring

/-- **Laplace's method with complex `t` and a first-order amplitude, relative form**: under
the hypotheses of `laplace_method_amp` and `0 < |A₂| ≤ A`, with
`M = (2πt/(−A₂))^{1/2}e^{V₀/t}`, `|∫ f − M| ≤ K·|t|·|M|`. -/
theorem laplace_method_amp_rel {c r C₄ Φ3 C A G1 : ℝ} (hc : 0 < c) (hr : 0 < r) (hC₄ : 0 ≤ C₄)
    (hΦ3 : 0 ≤ Φ3) (hC : 0 ≤ C) (hA : 0 < A) (hG1 : 0 ≤ G1) :
    ∃ T₀ > 0, ∃ K : ℝ, ∀ t : ℂ, t ≠ 0 → ‖t‖ ≤ T₀ → ∀ (V0 A2 A3 g1 : ℂ) (V f : ℝ → ℂ),
      A2 ≠ 0 → ‖A2‖ ≤ A → ‖A3‖ ≤ Φ3 → ‖g1‖ ≤ G1 → Measurable V → AEStronglyMeasurable f →
      (∀ s : ℝ, |s| ≤ r → ‖V s - V0 - A2 / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4) →
      (∀ s : ℝ, ((V s - V0) * (((‖t‖ : ℝ) : ℂ) / t)).re ≤ -(c * min (s ^ 2) |s|)) →
      (∀ s : ℝ, ‖f s‖ ≤ C * Real.exp (C * |s|) * ‖cexp (V s / t)‖) →
      (∀ s : ℝ, |s| ≤ r →
        ‖f s - (1 + g1 * s) * cexp (V s / t)‖ ≤ C * (‖t‖ + s ^ 2) * ‖cexp (V s / t)‖) →
      Integrable f ∧
      ‖(∫ s, f s) - (2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ ≤
        K * ‖t‖ * ‖(2 * π * t / (-A2)) ^ (1 / 2 : ℂ) * cexp (V0 / t)‖ := by
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_method_amp hc hr hC₄ hΦ3 hC hG1
  refine ⟨T₀, hT₀, |K| * Real.sqrt (A / (2 * π)), fun t ht htT V0 A2 A3 g1 V f hA2 hA2A hA3
    hg1 hVm hfm hTay hL1 hfb hfl ↦ ?_⟩
  obtain ⟨hfi, hb⟩ := hK t ht htT V0 A2 A3 g1 V f hA3 hg1 hVm hfm hTay hL1 hfb hfl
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
