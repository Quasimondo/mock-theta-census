module

public import QSeries.Analytic.QuadCauchy
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import QSeries.Analytic.Faddeev
import Mathlib.Tactic

/-!
# Rotating a ray across a sector with an exponential bound

The exponential analogue of `QSeries.Analytic.RaySector`:

* `integrableOn_ray_of_bound_exp`: a ray integral `∫₀^∞ f(y₀ + rv)v dr` converges absolutely if
  `f` is continuous on the ray and `‖f(y₀ + rv)‖ ≤ Ce^{−κr}` far out (`κ > 0`);
* `ray_rotate_of_sector_bound_exp`: if `f` is holomorphic on the closed sector
  `{g + av + cw : a, c ≥ 0}` and `‖f(g + av + cw)‖ ≤ Ce^{−κ(a+c)}` for `a + c ≥ R₀` (`κ > 0`), then
  the ray integrals in the directions `v` and `w` converge absolutely and are equal;
* `integrable_of_bound_exp_abs`: a continuous `g : ℝ → ℂ` with `‖g(r)‖ ≤ Ce^{−κ|r|}` for
  `|r| ≥ R₀` is integrable.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace QSeries.Analytic

/-- A ray integral with an exponential bound far out converges absolutely. -/
theorem integrableOn_ray_of_bound_exp {f : ℂ → ℂ} {y₀ v : ℂ}
    (hc : ∀ r : ℝ, 0 ≤ r → ContinuousAt f (y₀ + r * v)) {C κ r₀ : ℝ} (hκ : 0 < κ)
    (hb : ∀ r : ℝ, r₀ ≤ r → ‖f (y₀ + r * v)‖ ≤ C * Real.exp (-(κ * r))) :
    IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi 0) := by
  set r₁ := max r₀ 0
  have hcont : ContinuousOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ici 0) := fun r hr ↦
    (((hc r hr).comp (f := fun r : ℝ ↦ y₀ + r * v) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have h1 : IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Icc 0 r₁) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have h2 : IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi r₁) := by
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi r₁ hκ).const_mul (|C| * ‖v‖)) ?_
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr ↦ ?_))
    · exact (hcont.mono fun r hr ↦ le_trans (le_max_right _ _) (le_of_lt hr)).aestronglyMeasurable
        measurableSet_Ioi
    · have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) (le_of_lt hr)
      rw [norm_mul]
      calc ‖f (y₀ + r * v)‖ * ‖v‖ ≤ |C| * Real.exp (-(κ * r)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((hb r hr0).trans (mul_le_mul_of_nonneg_right
              (le_abs_self C) (Real.exp_pos _).le)) (norm_nonneg _)
        _ = _ := by ring_nf
  refine (h1.union h2).mono_set fun r hr ↦ ?_
  rcases le_or_gt r r₁ with h | h
  · exact Or.inl ⟨le_of_lt hr, h⟩
  · exact Or.inr h

/-- `R·e^{−κR} → 0`. -/
lemma tendsto_mul_exp_neg_mul {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-(κ * R))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hκ)
  have h2 := h.div_const κ
  rw [zero_div] at h2
  refine h2.congr fun R ↦ ?_
  simp only [Function.comp_apply, pow_one, id]
  field_simp

/-- **Rotating a ray across a sector** with an exponential bound in `a + c` on the sector
`g + ℝ₊v + ℝ₊w`: both ray integrals converge absolutely and agree. -/
theorem ray_rotate_of_sector_bound_exp {f : ℂ → ℂ} {g v w : ℂ}
    (hd : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (g + a * v + c * w))
    {C κ R₀ : ℝ} (hκ : 0 < κ)
    (hb : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → R₀ ≤ a + c →
      ‖f (g + a * v + c * w)‖ ≤ C * Real.exp (-(κ * (a + c)))) :
    IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), f (g + r * v) * v = ∫ r in Ioi (0 : ℝ), f (g + r * w) * w := by
  have ev : ∀ r : ℝ, g + r * v = g + r * v + ((0 : ℝ) : ℂ) * w := fun r ↦ by simp
  have ew : ∀ r : ℝ, g + r * w = g + ((0 : ℝ) : ℂ) * v + r * w := fun r ↦ by simp
  have iv : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := C) (r₀ := max R₀ 0) (fun r hr ↦ ?_) hκ
      fun r hr ↦ ?_
    · rw [ev]; exact (hd r hr 0 le_rfl).continuousAt
    · have h := hb r 0 ((le_max_right _ _).trans hr) le_rfl (by
        rw [add_zero]; exact (le_max_left _ _).trans hr)
      rw [add_zero] at h
      rw [ev]; exact h
  have iw : IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0) := by
    refine integrableOn_ray_of_bound_exp (C := C) (r₀ := max R₀ 0) (fun r hr ↦ ?_) hκ
      fun r hr ↦ ?_
    · rw [ew]; exact (hd 0 le_rfl r hr).continuousAt
    · have h := hb 0 r le_rfl ((le_max_right _ _).trans hr) (by
        rw [zero_add]; exact (le_max_left _ _).trans hr)
      rw [zero_add] at h
      rw [ew]; exact h
  refine ⟨iv, iw, integral_ray_rotate (fun a ha c hc ↦ hd a ha c hc) ?_ iv iw⟩
  have t := (tendsto_mul_exp_neg_mul hκ).const_mul (|C| * ‖w - v‖)
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [eventually_ge_atTop (max R₀ 0)] with R hR
  have hR0 : 0 ≤ R := (le_max_right _ _).trans hR
  have h3 := norm_segInt_le (h := f) (a := g + R * v) (c := g + R * w)
    (B := |C| * Real.exp (-(κ * R))) fun t ht ↦ by
      have h1 : 0 ≤ R * (1 - t) := mul_nonneg hR0 (by linarith [ht.2])
      have h2 : 0 ≤ R * t := mul_nonneg hR0 ht.1
      have e : g + R * v + t * (g + R * w - (g + R * v)) =
          g + ((R * (1 - t) : ℝ) : ℂ) * v + ((R * t : ℝ) : ℂ) * w := by push_cast; ring
      have es : R * (1 - t) + R * t = R := by ring
      have h := hb _ _ h1 h2 (by rw [es]; exact (le_max_left _ _).trans hR)
      rw [es] at h
      rw [e]
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have hlen : ‖g + R * w - (g + R * v)‖ = R * ‖w - v‖ := by
    rw [show g + R * w - (g + R * v) = (R : ℂ) * (w - v) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR0]
  rw [hlen] at h3
  calc ‖segInt f (g + R * v) (g + R * w)‖ ≤ |C| * Real.exp (-(κ * R)) * (R * ‖w - v‖) := h3
    _ = _ := by ring

/-- A continuous function on `ℝ` with an exponential bound `Ce^{−κ|r|}` for `|r| ≥ R₀` is
integrable. -/
theorem integrable_of_bound_exp_abs {g : ℝ → ℂ} (hc : Continuous g) {C κ R₀ : ℝ} (hκ : 0 < κ)
    (hb : ∀ r : ℝ, R₀ ≤ |r| → ‖g r‖ ≤ C * Real.exp (-(κ * |r|))) : Integrable g := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
    hc.continuousOn
  set K := max (|M| * Real.exp (κ * R₀)) |C|
  refine Integrable.mono' ((integrable_exp_neg_mul_abs hκ).const_mul K) hc.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ ?_)
  rcases le_or_gt R₀ |r| with h | h
  · exact (hb r h).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_max_right _ _)) (Real.exp_pos _).le)
  · have hr : r ∈ Icc (-R₀) R₀ := ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
    have h1 : ‖g r‖ ≤ |M| := (hM r hr).trans (le_abs_self M)
    have h2 : 1 ≤ Real.exp (κ * R₀) * Real.exp (-(κ * |r|)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖g r‖ ≤ |M| * (Real.exp (κ * R₀) * Real.exp (-(κ * |r|))) := by
          nlinarith [abs_nonneg M]
      _ = |M| * Real.exp (κ * R₀) * Real.exp (-(κ * |r|)) := by ring
      _ ≤ K * Real.exp (-(κ * |r|)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end QSeries.Analytic
