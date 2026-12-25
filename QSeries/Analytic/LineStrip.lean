module

public import QSeries.Analytic.RaySector
public import QSeries.Analytic.GaussLine
import Mathlib.Tactic

/-!
# Line integrals: splitting into rays, moving the base point, and shifting across a strip

For a line `g + ℝe` and `f : ℂ → ℂ`:

* `integrable_line_of_bound`: `r ↦ f(g + re)·e` is integrable if `f` is continuous on the line
  and `‖f(g + re)‖ ≤ Ce^{−κr² + L|r|}` for `|r| ≥ R₀` (`κ > 0`);
* `integral_line_eq_rays`: the line integral is the difference of the two ray integrals from `g`;
* `integral_line_base`: the line integral does not depend on the base point `g + te`;
* `pgramInt_eq_residue`: **the residue theorem for one pole on a parallelogram**, for `f`
  holomorphic on the closed parallelogram except at one interior point `p`, with
  `(y − p)f(y) → c` as `y → p`: the boundary integral is `2πic`;
* `integral_line_sub_strip`: **shifting a line across a strip**. If `f` is holomorphic on the
  closed strip `g + ℝe + [0, T]w` (`Im(w/e) > 0`) except at one interior point `p` with
  `(y − p)f(y) → c`, and has a Gaussian bound far out in the strip, then
  `∫ f(g + re)e dr − ∫ f(g + Tw + re)e dr = 2πic`; `integral_line_eq_strip` is the case without
  a pole.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- A line integral converges absolutely if the integrand is continuous on the line and bounded
by `Ce^{−κr² + L|r|}` for `|r| ≥ R₀`. -/
theorem integrable_line_of_bound {f : ℂ → ℂ} {g e : ℂ} {C κ L R₀ : ℝ} (hκ : 0 < κ)
    (hc : ∀ r : ℝ, ContinuousAt f (g + r * e))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ‖f (g + r * e)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|)) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) := by
  have hcont : Continuous (fun r : ℝ ↦ f (g + r * e) * e) :=
    continuous_iff_continuousAt.2 fun r ↦
      ((hc r).comp (f := fun r : ℝ ↦ g + r * e) (by fun_prop)).mul continuousAt_const
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -|R₀|) (b := |R₀|)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hk2 : 0 < κ / 2 := by positivity
  set K := max (max M 0 * Real.exp (κ / 2 * R₀ ^ 2))
    (|C| * ‖e‖ * Real.exp (L ^ 2 / (2 * κ)))
  refine Integrable.mono' ((integrable_exp_neg_mul_sq hk2).const_mul K)
    hcont.aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
  rcases le_or_gt |r| |R₀| with h | h
  · have h1 : ‖f (g + r * e) * e‖ ≤ max M 0 := (hM r (abs_le.1 h)).trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp (κ / 2 * R₀ ^ 2) * Real.exp (-(κ / 2) * r ^ 2) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : r ^ 2 ≤ R₀ ^ 2 := by rw [← sq_abs r, ← sq_abs R₀]; gcongr
      nlinarith
    calc ‖f (g + r * e) * e‖ ≤ max M 0 * (Real.exp (κ / 2 * R₀ ^ 2) *
          Real.exp (-(κ / 2) * r ^ 2)) := by
          nlinarith [le_max_right M 0]
      _ = max M 0 * Real.exp (κ / 2 * R₀ ^ 2) * Real.exp (-(κ / 2) * r ^ 2) := by ring
      _ ≤ K * Real.exp (-(κ / 2) * r ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hr : R₀ ≤ |r| := (le_abs_self R₀).trans h.le
    have hq := quad_abs_le (b := κ) (L := L) (t := r) hκ
    rw [norm_mul]
    calc ‖f (g + r * e)‖ * ‖e‖ ≤ |C| * Real.exp (-(κ * r ^ 2) + L * |r|) * ‖e‖ :=
          mul_le_mul_of_nonneg_right ((hb r hr).trans (mul_le_mul_of_nonneg_right
            (le_abs_self C) (Real.exp_pos _).le)) (norm_nonneg _)
      _ ≤ |C| * Real.exp (-(κ / 2 * r ^ 2) + L ^ 2 / (2 * κ)) * ‖e‖ := by gcongr
      _ = |C| * ‖e‖ * Real.exp (L ^ 2 / (2 * κ)) * Real.exp (-(κ / 2) * r ^ 2) := by
          rw [Real.exp_add]; ring_nf
      _ ≤ K * Real.exp (-(κ / 2) * r ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- The line integral is the difference of the ray integrals in the directions `e` and `−e`. -/
theorem integral_line_eq_rays {f : ℂ → ℂ} {g e : ℂ}
    (hi : Integrable (fun r : ℝ ↦ f (g + r * e) * e)) :
    ∫ r : ℝ, f (g + r * e) * e = (∫ r in Ioi (0 : ℝ), f (g + r * e) * e) -
      ∫ r in Ioi (0 : ℝ), f (g + r * (-e)) * (-e) := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn]
  have h : ∫ r in Iic (0 : ℝ), f (g + r * e) * e =
      -∫ r in Ioi (0 : ℝ), f (g + r * (-e)) * (-e) := by
    have := integral_comp_neg_Ioi 0 (fun r : ℝ ↦ f (g + r * e) * e)
    rw [neg_zero] at this
    rw [← this, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    push_cast; ring_nf
  rw [h]; ring

/-- The line integral does not depend on the base point. -/
theorem integral_line_base (f : ℂ → ℂ) (g e : ℂ) (t : ℝ) :
    ∫ r : ℝ, f (g + t * e + r * e) * e = ∫ r : ℝ, f (g + r * e) * e := by
  have := integral_add_right_eq_self (μ := volume) (fun r : ℝ ↦ f (g + r * e) * e) t
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only; push_cast; ring_nf

/-- The parametrisation of a parallelogram is injective. -/
lemma pgram_pt_inj {y₀ e₁ e₂ : ℂ} (he : 0 < (e₂ / e₁).im) {s t s' t' : ℝ}
    (h : y₀ + s * e₁ + t * e₂ = y₀ + s' * e₁ + t' * e₂) : s = s' ∧ t = t' := by
  have he₁ : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he
  have h1 : ((s - s' : ℝ) : ℂ) + ((t - t' : ℝ) : ℂ) * (e₂ / e₁) = 0 := by
    have : ((s - s' : ℝ) : ℂ) * e₁ + ((t - t' : ℝ) : ℂ) * e₂ = 0 := by
      push_cast; linear_combination h
    field_simp; linear_combination this
  have h2 := congrArg Complex.im h1
  simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero,
    zero_im] at h2
  have ht : t - t' = 0 := (mul_eq_zero.1 h2).resolve_right he.ne'
  have h3 := congrArg Complex.re h1
  simp only [add_re, ofReal_re, mul_re, ofReal_im, ht, zero_mul, sub_zero, add_zero,
    zero_re] at h3
  constructor <;> linarith

/-- **The residue theorem for one pole on a parallelogram.** If `f` is holomorphic at every point
of the closed parallelogram `y₀ + [0, S]e₁ + [0, T]e₂` (`Im(e₂/e₁) > 0`) other than the interior
point `p = y₀ + s_p e₁ + t_p e₂`, holomorphic on a punctured neighbourhood of `p`, and
`(y − p)f(y) → c` as `y → p`, then the boundary integral of `f` is `2πic`. -/
theorem pgramInt_eq_residue {f : ℂ → ℂ} {y₀ e₁ e₂ c : ℂ} {S T sp tp : ℝ}
    (he : 0 < (e₂ / e₁).im) (hs0 : 0 < sp) (hsS : sp < S) (ht0 : 0 < tp) (htT : tp < T)
    (hd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, y₀ + s * e₁ + t * e₂ ≠ y₀ + sp * e₁ + tp * e₂ →
      DifferentiableAt ℂ f (y₀ + s * e₁ + t * e₂))
    (hloc : ∀ᶠ y in 𝓝[≠] (y₀ + sp * e₁ + tp * e₂), DifferentiableAt ℂ f y)
    (hres : Tendsto (fun y ↦ (y - (y₀ + sp * e₁ + tp * e₂)) * f y)
      (𝓝[≠] (y₀ + sp * e₁ + tp * e₂)) (𝓝 c)) :
    pgramInt f y₀ e₁ e₂ S T = 2 * π * I * c := by
  set p := y₀ + sp * e₁ + tp * e₂ with hp
  set h : ℂ → ℂ := fun y ↦ f y - c * (y - p)⁻¹ with hh
  set h' : ℂ → ℂ := Function.update h p (limUnder (𝓝[≠] p) h) with hh'
  have hdh : ∀ y, y ≠ p → DifferentiableAt ℂ f y → DifferentiableAt ℂ h y := fun y hy hf ↦
    hf.sub ((differentiableAt_const _).mul ((differentiableAt_id.sub_const p).inv
      (sub_ne_zero.2 hy)))
  -- `h'` is holomorphic at `p`
  have hdp : DifferentiableAt ℂ h' p := by
    obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ ball p ε, z ≠ p → DifferentiableAt ℂ f z := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hloc
      obtain ⟨ε, hε, h⟩ := hloc
      exact ⟨ε, hε, fun z hz hzp ↦ h hz hzp⟩
    have hdon : DifferentiableOn ℂ h (ball p ε \ {p}) := fun z hz ↦
      (hdh z hz.2 (hball z hz.1 hz.2)).differentiableWithinAt
    have key : ∀ᶠ z in 𝓝[≠] p, (h z - h p) / (z - p)⁻¹ =
        ((z - p) * f z - c) - h p * (z - p) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z - p ≠ 0 := sub_ne_zero.2 hz
      simp only [hh]
      field_simp
    have ho : (fun z ↦ h z - h p) =o[𝓝[≠] p] fun z ↦ (z - p)⁻¹ := by
      rw [Asymptotics.isLittleO_iff_tendsto (fun z hz ↦ by
        rw [inv_eq_zero, sub_eq_zero] at hz; rw [hz, sub_self])]
      refine Tendsto.congr' (EventuallyEq.symm key) ?_
      have t1 : Tendsto (fun z ↦ (z - p) * f z - c) (𝓝[≠] p) (𝓝 0) := by
        rw [← sub_self c]; exact hres.sub tendsto_const_nhds
      have t3 : Tendsto (fun z ↦ h p * (z - p)) (𝓝[≠] p) (𝓝 0) := by
        rw [show (0 : ℂ) = h p * (p - p) by simp]
        exact ((continuousAt_const.mul
          (continuousAt_id.sub continuousAt_const)).tendsto).mono_left nhdsWithin_le_nhds
      simpa using t1.sub t3
    have hup := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds p hε)
      hdon ho
    exact hup.differentiableAt (ball_mem_nhds p hε)
  have hdall : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, DifferentiableAt ℂ h' (y₀ + s * e₁ + t * e₂) := by
    intro s hs t ht
    by_cases hy : y₀ + s * e₁ + t * e₂ = p
    · rw [hy]; exact hdp
    · have he' : h' =ᶠ[𝓝 (y₀ + s * e₁ + t * e₂)] h := by
        filter_upwards [isOpen_ne.mem_nhds hy] with z hz
        simp [hh', Function.update_of_ne hz]
      exact (hdh _ hy (hd s hs t ht hy)).congr_of_eventuallyEq he'
  have h0 := pgramInt_eq_zero (hs0.trans hsS).le (ht0.trans htT).le hdall
  -- boundary points are not `p`
  have hbd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt f (y₀ + s * e₁ + t * e₂) ∧
      (∀ q ∈ ({p} : Finset ℂ), ContinuousAt (fun y ↦ (y - q)⁻¹) (y₀ + s * e₁ + t * e₂)) ∧
      h' (y₀ + s * e₁ + t * e₂) = f (y₀ + s * e₁ + t * e₂) -
        ∑ q ∈ ({p} : Finset ℂ), c * (y₀ + s * e₁ + t * e₂ - q)⁻¹ := by
    intro s hs t ht hb
    have hnp : y₀ + s * e₁ + t * e₂ ≠ p := by
      intro e
      obtain ⟨h1, h2⟩ := pgram_pt_inj he e
      rcases hb with hb | hb | hb | hb <;> linarith
    refine ⟨(hd s hs t ht hnp).continuousAt, fun q hq ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hq
      subst hq
      exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.2 hnp)
    · simp [hh', Function.update_of_ne hnp, hh]
  have hS0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, (hs0.trans hsS).le⟩
  have hSS : S ∈ Icc 0 S := ⟨(hs0.trans hsS).le, le_rfl⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, (ht0.trans htT).le⟩
  have hTT : T ∈ Icc 0 T := ⟨(ht0.trans htT).le, le_rfl⟩
  have hm : ∀ {τ : ℝ} {L : ℝ}, 0 ≤ L → τ ∈ Icc (0 : ℝ) 1 → τ * L ∈ Icc 0 L := fun hL hτ ↦
    ⟨mul_nonneg hτ.1 hL, mul_le_of_le_one_left hL hτ.2⟩
  have hSn : 0 ≤ S := (hs0.trans hsS).le
  have hTn : 0 ≤ T := (ht0.trans htT).le
  have s1 := segInt_eq_sub_sum (k := h') (f := f) (g := fun q y ↦ (y - q)⁻¹)
    (P := {p}) (r := fun _ ↦ c) (a := y₀) (c := y₀ + S * e₁) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + S * e₁ - y₀) = y₀ + ((τ * S : ℝ) : ℂ) * e₁ + ((0 : ℝ) : ℂ) * e₂ := by
        push_cast; ring
      rw [e]; exact hbd _ (hm hSn hτ) _ hT0 (Or.inr (Or.inr (Or.inl rfl)))
  have s2 := segInt_eq_sub_sum (k := h') (f := f) (g := fun q y ↦ (y - q)⁻¹)
    (P := {p}) (r := fun _ ↦ c) (a := y₀ + S * e₁) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + S * e₁)) =
          y₀ + ((S : ℝ) : ℂ) * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by push_cast; ring
      rw [e]; exact hbd _ hSS _ (hm hTn hτ) (Or.inr (Or.inl rfl))
  have s3 := segInt_eq_sub_sum (k := h') (f := f) (g := fun q y ↦ (y - q)⁻¹)
    (P := {p}) (r := fun _ ↦ c) (a := y₀) (c := y₀ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + T * e₂ - y₀) = y₀ + ((0 : ℝ) : ℂ) * e₁ + ((τ * T : ℝ) : ℂ) * e₂ := by
        push_cast; ring
      rw [e]; exact hbd _ hS0 _ (hm hTn hτ) (Or.inl rfl)
  have s4 := segInt_eq_sub_sum (k := h') (f := f) (g := fun q y ↦ (y - q)⁻¹)
    (P := {p}) (r := fun _ ↦ c) (a := y₀ + T * e₂) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + T * e₂)) =
          y₀ + ((τ * S : ℝ) : ℂ) * e₁ + ((T : ℝ) : ℂ) * e₂ := by push_cast; ring
      rw [e]; exact hbd _ (hm hSn hτ) _ hTT (Or.inr (Or.inr (Or.inr rfl)))
  have hw : pgramInt (fun y ↦ (y - p)⁻¹) y₀ e₁ e₂ S T = 2 * π * I :=
    pgramInt_inv_sub he hs0 hsS ht0 htT
  have hsplit : pgramInt h' y₀ e₁ e₂ S T = pgramInt f y₀ e₁ e₂ S T -
      c * pgramInt (fun y ↦ (y - p)⁻¹) y₀ e₁ e₂ S T := by
    simp only [Finset.sum_singleton] at s1 s2 s3 s4
    simp only [pgramInt, s1, s2, s3, s4]
    ring
  rw [h0, hw] at hsplit
  linear_combination -hsplit

/-- **Shifting a line across a strip**, given the boundary integrals of the parallelograms
`g − Se + [0, 2S]e + [0, T]w` for large `S`: if they all equal `K`, `f` is continuous on the two
lines and `‖f(g + re + tw)‖ ≤ Ce^{−κr² + L|r|}` for `|r| ≥ R₀`, `t ∈ [0, T]`, then both line
integrals converge absolutely and `∫ f(g + re)e dr − ∫ f(g + Tw + re)e dr = K`. -/
theorem integral_line_sub_of_pgram {f : ℂ → ℂ} {g e w K : ℂ} {T S₀ C κ L R₀ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hc0 : ∀ r : ℝ, ContinuousAt f (g + r * e))
    (hcT : ∀ r : ℝ, ContinuousAt f (g + r * e + T * w))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖f (g + r * e + t * w)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|))
    (hpg : ∀ S : ℝ, S₀ < S → pgramInt f (g - S * e) e w (2 * S) T = K) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) ∧
      Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) ∧
      (∫ r : ℝ, f (g + r * e) * e) - ∫ r : ℝ, f (g + T * w + r * e) * e = K := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have e0 : ∀ r : ℝ, g + r * e = g + r * e + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  have eT : ∀ r : ℝ, g + T * w + r * e = g + r * e + (T : ℂ) * w := fun r ↦ by ring
  have i0 : Integrable (fun r : ℝ ↦ f (g + r * e) * e) := by
    refine integrable_line_of_bound (C := C) (L := L) (R₀ := R₀) hκ hc0 fun r hr ↦ ?_
    rw [e0]; exact hb r hr 0 hT0
  have i1 : Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) := by
    refine integrable_line_of_bound (C := C) (L := L) (R₀ := R₀) hκ (fun r ↦ ?_) fun r hr ↦ ?_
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
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun S : ℝ ↦ segInt f (g + (σ * S : ℝ) * e) (g + (σ * S : ℝ) * e + T * w)) atTop
        (𝓝 0) := by
    intro σ hσ
    have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    refine tendsto_segInt_zero (C := C) (L := L) (K := ‖(T : ℂ) * w‖) hκ ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      rw [add_sub_cancel_left]
      nlinarith [norm_nonneg ((T : ℂ) * w)]
    · filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR t ht
      have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
      have habs : |σ * R| = R := by rw [abs_mul, hσa, one_mul, abs_of_nonneg hR0]
      have e3 : g + ((σ * R : ℝ) : ℂ) * e + t * (g + ((σ * R : ℝ) : ℂ) * e + T * w -
          (g + ((σ * R : ℝ) : ℂ) * e)) = g + ((σ * R : ℝ) : ℂ) * e + ((t * T : ℝ) : ℂ) * w := by
        push_cast; ring
      rw [e3]
      have h := hb (σ * R) (by rw [habs]; exact (le_max_left _ _).trans hR) (t * T)
        ⟨mul_nonneg ht.1 hT, mul_le_of_le_one_left hT ht.2⟩
      rw [habs, show (σ * R) ^ 2 = R ^ 2 by rw [mul_pow, ← sq_abs σ, hσa]; ring] at h
      exact h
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

/-- **Shifting a line across a strip with one pole.** Let `Im(w/e) > 0`, and let `f` be
holomorphic at every point of the closed strip `g + ℝe + [0, T]w` except the interior point
`p = g + r_p e + t_p w` (`0 < t_p < T`), holomorphic on a punctured neighbourhood of `p`, with
`(y − p)f(y) → c`, and `‖f(g + re + tw)‖ ≤ Ce^{−κr² + L|r|}` for `|r| ≥ R₀`, `t ∈ [0, T]`. Then
both line integrals converge absolutely and
`∫ f(g + re)e dr − ∫ f(g + Tw + re)e dr = 2πic`. -/
theorem integral_line_sub_strip {f : ℂ → ℂ} {g e w c : ℂ} {T rp tp C κ L R₀ : ℝ}
    (he : 0 < (w / e).im) (ht0 : 0 < tp) (htT : tp < T) (hκ : 0 < κ)
    (hd : ∀ r : ℝ, ∀ t ∈ Icc 0 T, g + r * e + t * w ≠ g + rp * e + tp * w →
      DifferentiableAt ℂ f (g + r * e + t * w))
    (hloc : ∀ᶠ y in 𝓝[≠] (g + rp * e + tp * w), DifferentiableAt ℂ f y)
    (hres : Tendsto (fun y ↦ (y - (g + rp * e + tp * w)) * f y)
      (𝓝[≠] (g + rp * e + tp * w)) (𝓝 c))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖f (g + r * e + t * w)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|)) :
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
  refine integral_line_sub_of_pgram (S₀ := |rp|) hT hκ (fun r ↦ ?_) (fun r ↦ ?_) hb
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

/-- **Shifting a line across a strip without poles**: both line integrals converge absolutely
and agree. -/
theorem integral_line_eq_strip {f : ℂ → ℂ} {g e w : ℂ} {T C κ L R₀ : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ)
    (hd : ∀ r : ℝ, ∀ t ∈ Icc 0 T, DifferentiableAt ℂ f (g + r * e + t * w))
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 T,
      ‖f (g + r * e + t * w)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|)) :
    Integrable (fun r : ℝ ↦ f (g + r * e) * e) ∧
      Integrable (fun r : ℝ ↦ f (g + T * w + r * e) * e) ∧
      ∫ r : ℝ, f (g + r * e) * e = ∫ r : ℝ, f (g + T * w + r * e) * e := by
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have e0 : ∀ r : ℝ, g + r * e = g + r * e + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  obtain ⟨i0, i1, h⟩ := integral_line_sub_of_pgram (K := 0) (S₀ := 0) hT hκ
    (fun r ↦ by rw [e0]; exact (hd r 0 hT0).continuousAt) (fun r ↦ (hd r T hTT).continuousAt)
    hb fun S hS ↦ pgramInt_eq_zero (by linarith) hT fun s _ t ht ↦ by
      have e2 : g - S * e + s * e + t * w = g + ((s - S : ℝ) : ℂ) * e + t * w := by
        push_cast; ring
      rw [e2]; exact hd _ t ht
  exact ⟨i0, i1, sub_eq_zero.1 h⟩

end QSeries.Analytic
