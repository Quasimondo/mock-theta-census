module

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Periodic holomorphic functions of polynomial growth are bounded at `i∞`

`bdd_of_periodic_growth`: if `f` is holomorphic on the upper half-plane, periodic with a
period `h > 0`, and `‖f(z)‖ ≤ K(1 + (Im z)^A)` for `Im z ≥ y₀`, `0 ≤ Re z ≤ h`, then `f` is
bounded on some half-plane `Im z ≥ y₁` (Hecke's argument). Its cusp function
`F(q) = f(h log q/(2πi))` on the punctured unit disc satisfies
`‖q·F(q)‖ ≤ K(1 + Y^A)e^{−2πY/h} → 0` (`Y = Im z → ∞`), so the singularity at `0` is removable
(`Complex.differentiableOn_update_limUnder_of_isLittleO`) and `F` is bounded near `0`.
-/

@[expose] public section

noncomputable section

open Complex Filter Asymptotics Function.Periodic
open scoped Real Topology

namespace QSeries.Modular

/-- `K(1 + Y^A)e^{−cY} → 0` as `Y → ∞`, for `c > 0`. -/
lemma tendsto_poly_mul_exp_neg {c K : ℝ} (hc : 0 < c) (A : ℕ) :
    Tendsto (fun Y : ℝ ↦ K * (1 + Y ^ A) * Real.exp (-(c * Y))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y : ℝ ↦ Real.exp (-(c * Y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun Y : ℝ ↦ (c * Y) ^ A * Real.exp (-(c * Y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero A).comp (tendsto_id.const_mul_atTop hc)
  have h3 : Tendsto (fun Y : ℝ ↦ Y ^ A * Real.exp (-(c * Y))) atTop (𝓝 0) := by
    have := h2.const_mul ((c ^ A)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun Y ↦ ?_
    rw [mul_pow, mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  have := (h1.add h3).const_mul K
  rw [add_zero, mul_zero] at this
  refine this.congr fun Y ↦ ?_
  ring

/-- **Hecke's argument**: a periodic holomorphic function on the upper half-plane with
polynomial growth `‖f(z)‖ ≤ K(1 + (Im z)^A)` for `Im z ≥ y₀`, `0 ≤ Re z ≤ h`, is bounded for
`Im z ≥ y₁`. -/
theorem bdd_of_periodic_growth {f : ℂ → ℂ} {h : ℝ} (hh : 0 < h) (hf : Function.Periodic f h)
    (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) {K y0 : ℝ} {A : ℕ}
    (hg0 : ∀ z : ℂ, y0 ≤ z.im → 0 ≤ z.re → z.re ≤ h → ‖f z‖ ≤ K * (1 + z.im ^ A)) :
    ∃ M y1 : ℝ, ∀ z : ℂ, y1 ≤ z.im → ‖f z‖ ≤ M := by
  have hg : ∀ z : ℂ, y0 ≤ z.im → ‖f z‖ ≤ K * (1 + z.im ^ A) := by
    intro z hz
    set n := ⌊z.re / h⌋ with hn
    have h1 : (n : ℝ) ≤ z.re / h := Int.floor_le _
    have h2 : z.re / h < n + 1 := Int.lt_floor_add_one _
    have e : f z = f (z - (n : ℂ) * h) := by
      rw [hf.sub_int_mul_eq]
    have hre : (z - (n : ℂ) * h).re = z.re - n * h := by simp
    have him : (z - (n : ℂ) * h).im = z.im := by simp
    rw [e, ← him]
    refine hg0 _ (by rw [him]; exact hz) ?_ ?_ <;> rw [hre]
    · rw [le_div_iff₀ hh] at h1; linarith
    · rw [div_lt_iff₀ hh] at h2; linarith
  set F := cuspFunction h f with hF
  have hc : 0 < 2 * π / h := by positivity
  -- `F` is holomorphic on the punctured unit disc
  have hdiff : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}) := by
    intro q ⟨hq1, hq0⟩
    have hq0' : q ≠ 0 := hq0
    have him : 0 < (invQParam h q).im := by
      rw [im_invQParam]
      have hn : ‖q‖ < 1 := by simpa using hq1
      have hl : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.2 hq0') hn
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.2 hh) (by positivity)) hl
    have := differentiableAt_cuspFunction hh.ne' hf (hd _ him)
    rw [qParam_right_inv hh.ne' hq0'] at this
    exact this.differentiableWithinAt
  -- `F(q) − F(0) = o(1/q)`
  have hY : Tendsto (fun q ↦ (invQParam h q).im) (𝓝[≠] (0 : ℂ)) atTop :=
    tendsto_comap_iff.1 (invQParam_tendsto (h := h) hh)
  have hlo : (fun q ↦ F q - F 0) =o[𝓝[≠] (0 : ℂ)] fun q ↦ (q - 0)⁻¹ := by
    rw [isLittleO_iff_tendsto' (eventually_nhdsWithin_of_forall fun q (hq : q ≠ 0) h0 ↦
      absurd (by simpa using h0) hq)]
    simp only [sub_zero, div_inv_eq_mul]
    have hev : ∀ᶠ q in 𝓝[≠] (0 : ℂ), ‖(F q - F 0) * q‖ ≤
        K * (1 + (invQParam h q).im ^ A) * Real.exp (-(2 * π / h * (invQParam h q).im)) +
          ‖F 0‖ * ‖q‖ := by
      filter_upwards [hY.eventually_ge_atTop y0, self_mem_nhdsWithin] with q hq hq0
      have hq0' : q ≠ 0 := hq0
      have hFq : F q = f (invQParam h q) := cuspFunction_eq_of_ne_zero h f hq0'
      have hnq : ‖q‖ = Real.exp (-(2 * π / h * (invQParam h q).im)) := by
        rw [im_invQParam]
        have : -(2 * π / h * (-h / (2 * π) * Real.log ‖q‖)) = Real.log ‖q‖ := by
          field_simp
        rw [this, Real.exp_log (norm_pos_iff.2 hq0')]
      rw [sub_mul, hFq]
      refine (norm_sub_le _ _).trans (add_le_add ?_ (by rw [norm_mul]))
      rw [norm_mul, ← hnq]
      exact mul_le_mul_of_nonneg_right (hg _ hq) (norm_nonneg _)
    refine squeeze_zero_norm' hev ?_
    have h1 := (tendsto_poly_mul_exp_neg (K := K) hc A).comp hY
    have h2 : Tendsto (fun q : ℂ ↦ ‖F 0‖ * ‖q‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have := ((continuous_norm.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))).const_mul ‖F 0‖
      simpa using this
    simpa using h1.add h2
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  have hD := Complex.differentiableOn_update_limUnder_of_isLittleO hball hdiff hlo
  rw [← cuspFunction_zero_eq_limUnder_nhds_ne, hF, Function.update_eq_self] at hD
  -- `F` is continuous at `0`, hence bounded near `0`
  have hcont : ContinuousAt F 0 := (hD.differentiableAt hball).continuousAt
  obtain ⟨r, hr0, hr⟩ := Metric.continuousAt_iff.1 hcont 1 one_pos
  refine ⟨‖F 0‖ + 1, -(h / (2 * π)) * Real.log (r / 2), fun z hz ↦ ?_⟩
  have hq : ‖qParam h z‖ < r := by
    rw [norm_qParam]
    have hr2 : 0 < r / 2 := by positivity
    have : -2 * π * z.im / h ≤ Real.log (r / 2) := by
      have e : -2 * π * z.im / h = -(2 * π / h) * z.im := by ring
      rw [e]
      have e2 : Real.log (r / 2) = -(2 * π / h) * (-(h / (2 * π)) * Real.log (r / 2)) := by
        field_simp
      rw [e2]
      exact mul_le_mul_of_nonpos_left hz (by linarith)
    calc Real.exp (-2 * π * z.im / h) ≤ Real.exp (Real.log (r / 2)) := Real.exp_le_exp.2 this
      _ = r / 2 := Real.exp_log hr2
      _ < r := by linarith
  have := hr (show dist (qParam h z) 0 < r by simpa using hq)
  have e := eq_cuspFunction hh.ne' hf z
  rw [← hF] at e
  rw [dist_eq_norm, e] at this
  have h3 := norm_sub_norm_le (f z) (F 0)
  linarith

end QSeries.Modular
