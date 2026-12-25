module

public import QSeries.Analytic.LineStrip
public import QSeries.Analytic.RaySectorExp
import Mathlib.Tactic

/-!
# Shifting a line across a strip with an exponential bound

The exponential analogue of `integral_line_sub_of_pgram` and `integral_line_sub_strip` of
`QSeries.Analytic.LineStrip`, for integrands bounded by `Ce^{−κ|r|}` far out in the strip
`g + ℝe + [0, T]w` (instead of a Gaussian bound):

* `integral_line_sub_of_pgram_exp`: if the boundary integrals of the parallelograms
  `g − Se + [0, 2S]e + [0, T]w` all equal `K` for large `S`, then
  `∫ f(g + re)e dr − ∫ f(g + Tw + re)e dr = K`, both integrals converging absolutely;
* `integral_line_sub_strip_exp`: **one simple pole** `p` inside the strip with
  `(y − p)f(y) → c`: the difference of the two line integrals is `2πic`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- A line integral converges absolutely if the integrand is continuous on the line and bounded
by `Ce^{−κ|r|}` for `|r| ≥ R₀`. -/
theorem integrable_line_of_bound_exp {f : ℂ → ℂ} {g e : ℂ} {C κ R₀ : ℝ} (hκ : 0 < κ)
    (hc : ∀ r : ℝ, ContinuousAt f (g + r * e))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ‖f (g + r * e)‖ ≤ C * Real.exp (-(κ * |r|))) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) := by
  have hcont : Continuous (fun r : ℝ ↦ f (g + r * e) * e) := by
    refine Continuous.mul (continuous_iff_continuousAt.2 fun r ↦ ?_) continuous_const
    exact ContinuousAt.comp (f := fun r : ℝ ↦ g + r * e) (hc r) (by fun_prop)
  refine integrable_of_bound_exp_abs (C := C * ‖e‖) (R₀ := R₀) hcont hκ fun r hr ↦ ?_
  rw [norm_mul]
  calc ‖f (g + r * e)‖ * ‖e‖ ≤ C * Real.exp (-(κ * |r|)) * ‖e‖ :=
        mul_le_mul_of_nonneg_right (hb r hr) (norm_nonneg _)
    _ = _ := by ring

/-- **Shifting a line across a strip**, exponential version, given the boundary integrals of the
parallelograms `g − Se + [0, 2S]e + [0, T]w` for large `S`. -/
theorem integral_line_sub_of_pgram_exp {f : ℂ → ℂ} {g e w K : ℂ} {T S₀ C κ R₀ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hc0 : ∀ r : ℝ, ContinuousAt f (g + r * e))
    (hcT : ∀ r : ℝ, ContinuousAt f (g + r * e + T * w))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖f (g + r * e + t * w)‖ ≤ C * Real.exp (-(κ * |r|)))
    (hpg : ∀ S : ℝ, S₀ < S → pgramInt f (g - S * e) e w (2 * S) T = K) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) ∧
      Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) ∧
      (∫ r : ℝ, f (g + r * e) * e) - ∫ r : ℝ, f (g + T * w + r * e) * e = K := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have e0 : ∀ r : ℝ, g + r * e = g + r * e + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  have eT : ∀ r : ℝ, g + T * w + r * e = g + r * e + (T : ℂ) * w := fun r ↦ by ring
  have i0 : Integrable (fun r : ℝ ↦ f (g + r * e) * e) := by
    refine integrable_line_of_bound_exp (C := C) (R₀ := R₀) hκ hc0 fun r hr ↦ ?_
    rw [e0]; exact hb r hr 0 hT0
  have i1 : Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) := by
    refine integrable_line_of_bound_exp (C := C) (R₀ := R₀) hκ (fun r ↦ ?_) fun r hr ↦ ?_
    · rw [eT]; exact hcT r
    · rw [eT]; exact hb r hr T hTT
  refine ⟨i0, i1, ?_⟩
  have bot : ∀ S : ℝ, segInt f (g - S * e) (g - S * e + ((2 * S : ℝ) : ℂ) * e) =
      ∫ r in (-S)..S, f (g + r * e) * e := by
    intro S
    rw [segInt_add_mul]
    have := intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ f (g + r * e) * e) (a := 0)
      (b := 2 * S) S
    rw [show (0 : ℝ) - S = -S by ring, show 2 * S - S = S by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    push_cast; ring_nf
  have top : ∀ S : ℝ, segInt f (g - S * e + T * w) (g - S * e + ((2 * S : ℝ) : ℂ) * e + T * w) =
      ∫ r in (-S)..S, f (g + T * w + r * e) * e := by
    intro S
    rw [show g - S * e + ((2 * S : ℝ) : ℂ) * e + T * w =
      g - S * e + T * w + ((2 * S : ℝ) : ℂ) * e by ring, segInt_add_mul]
    have := intervalIntegral.integral_comp_sub_right (fun r : ℝ ↦ f (g + T * w + r * e) * e)
      (a := 0) (b := 2 * S) S
    rw [show (0 : ℝ) - S = -S by ring, show 2 * S - S = S by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    push_cast; ring_nf
  have hexp : Tendsto (fun S : ℝ ↦ |C| * Real.exp (-(κ * S)) * ‖(T : ℂ) * w‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun S : ℝ ↦ Real.exp (-(κ * S))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop hκ))
    simpa using (h1.const_mul |C|).mul_const ‖(T : ℂ) * w‖
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun S : ℝ ↦ segInt f (g + (σ * S : ℝ) * e) (g + (σ * S : ℝ) * e + T * w)) atTop
        (𝓝 0) := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
    have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
    have habs : |σ * R| = R := by rw [abs_mul, hσa, one_mul, abs_of_nonneg hR0]
    have h3 := norm_segInt_le (h := f) (a := g + ((σ * R : ℝ) : ℂ) * e)
      (c := g + ((σ * R : ℝ) : ℂ) * e + T * w) (B := |C| * Real.exp (-(κ * R))) fun t ht ↦ by
      have e3 : g + ((σ * R : ℝ) : ℂ) * e + t * (g + ((σ * R : ℝ) : ℂ) * e + T * w -
          (g + ((σ * R : ℝ) : ℂ) * e)) = g + ((σ * R : ℝ) : ℂ) * e + ((t * T : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [e3]
      have h := hb (σ * R) (by rw [habs]; exact (le_max_left _ _).trans hR) (t * T)
        ⟨mul_nonneg ht.1 hT, mul_le_of_le_one_left hT ht.2⟩
      rw [habs] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
    rwa [add_sub_cancel_left] at h3
  have tb := intervalIntegral_tendsto_integral i0 tendsto_neg_atTop_atBot tendsto_id
  have tt := intervalIntegral_tendsto_integral i1 tendsto_neg_atTop_atBot tendsto_id
  have tr := side 1 (Or.inl rfl)
  have tl := side (-1) (Or.inr rfl)
  have tot := ((tb.add tr).sub (tl.add tt))
  rw [add_zero, zero_add] at tot
  refine tendsto_nhds_unique tot (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop S₀] with S hS
  have h := hpg S hS
  rw [pgramInt, bot S, top S] at h
  have e4 : g - S * e + ((2 * S : ℝ) : ℂ) * e = g + ((1 * S : ℝ) : ℂ) * e := by push_cast; ring
  have e5 : g - S * e = g + ((-1 * S : ℝ) : ℂ) * e := by push_cast; ring
  have e6 : g - S * e + ((2 * S : ℝ) : ℂ) * e + T * w = g + ((1 * S : ℝ) : ℂ) * e + T * w := by
    push_cast; ring
  rw [e6, e4, e5] at h
  simp only [id]
  rw [← h]

/-- **Shifting a line across a strip with one pole**, exponential version. Let `Im(w/e) > 0`,
and let `f` be holomorphic at every point of the closed strip `g + ℝe + [0, T]w` except the
interior point `p = g + r_p e + t_p w` (`0 < t_p < T`), holomorphic on a punctured neighbourhood
of `p`, with `(y − p)f(y) → c`, and `‖f(g + re + tw)‖ ≤ Ce^{−κ|r|}` for `|r| ≥ R₀`,
`t ∈ [0, T]`. Then both line integrals converge absolutely and
`∫ f(g + re)e dr − ∫ f(g + Tw + re)e dr = 2πic`. -/
theorem integral_line_sub_strip_exp {f : ℂ → ℂ} {g e w c : ℂ} {T rp tp C κ R₀ : ℝ}
    (he : 0 < (w / e).im) (ht0 : 0 < tp) (htT : tp < T) (hκ : 0 < κ)
    (hd : ∀ r : ℝ, ∀ t ∈ Icc 0 T, g + r * e + t * w ≠ g + rp * e + tp * w →
      DifferentiableAt ℂ f (g + r * e + t * w))
    (hloc : ∀ᶠ y in 𝓝[≠] (g + rp * e + tp * w), DifferentiableAt ℂ f y)
    (hres : Tendsto (fun y ↦ (y - (g + rp * e + tp * w)) * f y)
      (𝓝[≠] (g + rp * e + tp * w)) (𝓝 c))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖f (g + r * e + t * w)‖ ≤ C * Real.exp (-(κ * |r|))) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) ∧
      Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) ∧
      (∫ r : ℝ, f (g + r * e) * e) - ∫ r : ℝ, f (g + T * w + r * e) * e = 2 * π * I * c := by
  have hT : 0 ≤ T := (ht0.trans htT).le
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hne : ∀ r : ℝ, ∀ t : ℝ, (t = 0 ∨ t = T) → g + r * e + t * w ≠ g + rp * e + tp * w := by
    intro r t ht h
    obtain ⟨-, h2⟩ := pgram_pt_inj (y₀ := g) (e₁ := e) (e₂ := w) he h
    rcases ht with ht | ht <;> linarith
  have e0 : ∀ r : ℝ, g + r * e = g + r * e + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  refine integral_line_sub_of_pgram_exp (S₀ := |rp|) hT hκ (fun r ↦ ?_) (fun r ↦ ?_) hb
    fun S hS ↦ ?_
  · rw [e0]; exact (hd r 0 hT0 (by rw [← e0, e0]; exact hne r 0 (Or.inl rfl))).continuousAt
  · exact (hd r T hTT (hne r T (Or.inr rfl))).continuousAt
  · have e1 : g - S * e + ((rp + S : ℝ) : ℂ) * e + tp * w = g + rp * e + tp * w := by
      push_cast; ring
    rw [← e1] at hres hloc
    refine pgramInt_eq_residue he (sp := rp + S) (tp := tp) (by linarith [neg_abs_le rp])
      (by linarith [le_abs_self rp]) ht0 htT (fun s _ t ht hne' ↦ ?_) hloc hres
    have e2 : g - S * e + s * e + t * w = g + ((s - S : ℝ) : ℂ) * e + t * w := by push_cast; ring
    rw [e2] at hne' ⊢
    rw [e1] at hne'
    exact hd _ t ht hne'

end QSeries.Analytic
