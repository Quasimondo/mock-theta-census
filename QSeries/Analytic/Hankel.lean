module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-!
# Hankel contours for functions holomorphic on `ℂ ∖ {0}`

For `g` holomorphic on `ℂ ∖ {0}`, the integral of `g` over a Hankel contour, from `−∞` to `−∞`
once around `0` in the positive sense, equals the circle integral `∮_{|z|=1} g`, provided the
integral converges and `g` decays at `−∞` (`hankel_eq_circleIntegral`). The contour is: the ray
`Im z = −a` from `−∞ − ia` to `x₁ − ia`, any `C¹` path in the slit plane `ℂ ∖ (−∞, 0]` from
`x₁ − ia` to `x₂ + ib`, and the ray `Im z = b` from `x₂ + ib` back to `−∞ + ib` (`a, b > 0`).

The proof: `w ↦ g(e^w)e^w` is entire, so it has a primitive `Φ` (Morera on `ℂ`, Mathlib's
`Differentiable.isExactOn_univ`). Along a path `z(s)` with a continuous logarithm `L(s)` the
integral of `g` is `Φ(L(end)) − Φ(L(start))` (`integral_eq_logPrim_sub`); on the slit plane `L` is
the principal logarithm. `Φ(w + 2πi) − Φ(w)` is a constant, the circle integral
(`logPrim_add_two_pi_I_sub`). Truncating the contour at `Re z = −X` and closing it by the vertical
segment (with the logarithm `log(X − iy) + πi`) gives the circle integral plus the segment, and
the segment tends to `0`.

This replaces Hankel's formula for `1/Γ` in arguments that only need integer powers of `z`
(no branch of `z^{−s}`); it is not the Hankel representation of `1/Γ(s)` for complex `s`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

variable {g : ℂ → ℂ}

/-- `w ↦ g(e^w)e^w` is entire when `g` is holomorphic on `ℂ ∖ {0}`. -/
lemma differentiable_comp_exp_mul_exp (hg : DifferentiableOn ℂ g {0}ᶜ) :
    Differentiable ℂ (fun w ↦ g (cexp w) * cexp w) := fun w ↦
  ((hg.differentiableAt (isOpen_compl_singleton.mem_nhds (exp_ne_zero w))).comp w
    differentiableAt_exp).mul differentiableAt_exp

/-- A primitive of `g(e^w)e^w` on `ℂ`. -/
lemma exists_logPrim (hg : DifferentiableOn ℂ g {0}ᶜ) :
    ∃ Φ : ℂ → ℂ, ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w := by
  obtain ⟨Φ, hΦ⟩ := (differentiable_comp_exp_mul_exp hg).isExactOn_univ
  exact ⟨Φ, fun w ↦ hΦ w (mem_univ w)⟩

lemma continuousAt_of_differentiableOn_compl_zero (hg : DifferentiableOn ℂ g {0}ᶜ) {z : ℂ}
    (hz : z ≠ 0) : ContinuousAt g z :=
  (hg.differentiableAt (isOpen_compl_singleton.mem_nhds hz)).continuousAt

/-- The integral along a path with a logarithm `L`: `∫ g(e^L)e^L L' = Φ(L(b)) − Φ(L(a))`. -/
lemma integral_eq_logPrim_sub {Φ : ℂ → ℂ} (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w)
    {L L' : ℝ → ℂ} {a b : ℝ} (hL : ∀ s ∈ [[a, b]], HasDerivAt L (L' s) s)
    (hi : IntervalIntegrable (fun s ↦ g (cexp (L s)) * cexp (L s) * L' s) volume a b) :
    ∫ s in a..b, g (cexp (L s)) * cexp (L s) * L' s = Φ (L b) - Φ (L a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ (hΦ (L s)).comp s (hL s hs)) hi

/-- `Φ(w + 2πi) − Φ(w) = ∮_{|z|=1} g` for every `w`. -/
lemma logPrim_add_two_pi_I_sub (hg : DifferentiableOn ℂ g {0}ᶜ) {Φ : ℂ → ℂ}
    (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w) (w : ℂ) :
    Φ (w + 2 * π * I) - Φ w = ∮ z in C(0, 1), g z := by
  have hD : ∀ w, HasDerivAt (fun w ↦ Φ (w + 2 * π * I) - Φ w) 0 w := fun w ↦ by
    have h := ((hΦ (w + 2 * π * I)).comp_add_const w (2 * π * I)).sub (hΦ w)
    refine h.congr_deriv ?_
    rw [Complex.exp_add, exp_two_pi_mul_I, mul_one, sub_self]
  have hc := is_const_of_deriv_eq_zero (fun w ↦ (hD w).differentiableAt)
    (fun w ↦ (hD w).deriv) w 0
  rw [hc, circleIntegral, zero_add]
  have hL : ∀ θ ∈ [[(0 : ℝ), 2 * π]], HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * I) I θ := fun θ _ ↦ by
    simpa using (hasDerivAt_id (θ : ℂ)).mul_const I |>.comp_ofReal
  have hcont : Continuous fun θ : ℝ ↦ g (cexp ((θ : ℂ) * I)) * cexp ((θ : ℂ) * I) * I := by
    refine Continuous.mul (Continuous.mul ?_ (by fun_prop)) continuous_const
    exact continuous_iff_continuousAt.2 fun θ ↦
      (continuousAt_of_differentiableOn_compl_zero hg (exp_ne_zero _)).comp
        (f := fun θ : ℝ ↦ cexp ((θ : ℂ) * I)) (by fun_prop)
  have h := integral_eq_logPrim_sub hΦ hL (hcont.intervalIntegrable _ _)
  simp only [ofReal_zero, zero_mul] at h
  rw [show (2 * π * I : ℂ) = ((2 * π : ℝ) : ℂ) * I by push_cast; ring, ← h]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [deriv_circleMap, circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul]
  ring

/-- The integral along a path in the slit plane: `∫ g(z)z' = Φ(log z(b)) − Φ(log z(a))`. -/
lemma integral_slit_eq_logPrim_sub {Φ : ℂ → ℂ}
    (hΦ : ∀ w, HasDerivAt Φ (g (cexp w) * cexp w) w)
    {z z' : ℝ → ℂ} {a b : ℝ} (hz : ∀ s ∈ [[a, b]], HasDerivAt z (z' s) s)
    (hzs : ∀ s ∈ [[a, b]], z s ∈ slitPlane)
    (hi : IntervalIntegrable (fun s ↦ g (z s) * z' s) volume a b) :
    ∫ s in a..b, g (z s) * z' s = Φ (Complex.log (z b)) - Φ (Complex.log (z a)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Φ (Complex.log (z s)))
    (fun s hs ↦ ?_) hi
  have h := (hΦ (Complex.log (z s))).comp s ((hasDerivAt_log (hzs s hs)).comp s (hz s hs))
  have h0 : z s ≠ 0 := slitPlane_ne_zero (hzs s hs)
  refine h.congr_deriv ?_
  rw [exp_log h0]; field_simp

/-- The integral of a function holomorphic on `ℂ ∖ {0}` over a Hankel contour (rays `Im z = −a`
and `Im z = b` to `−∞`, joined by a path in the slit plane) is the circle integral
`∮_{|z|=1} g`, when the ray integrals converge and the vertical segments at `Re z = −X` tend
to `0`. -/
theorem hankel_eq_circleIntegral (hg : DifferentiableOn ℂ g {0}ᶜ) {a b x₁ x₂ : ℝ}
    (ha : 0 < a) (hb : 0 < b) {γ γ' : ℝ → ℂ} (hγ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ slitPlane) (hγ0 : γ 0 = x₁ - a * I)
    (hγ1 : γ 1 = x₂ + b * I) (hγi : IntervalIntegrable (fun s ↦ g (γ s) * γ' s) volume 0 1)
    (hlo : IntegrableOn (fun x : ℝ ↦ g (x - a * I)) (Iic x₁))
    (hup : IntegrableOn (fun x : ℝ ↦ g (x + b * I)) (Iic x₂))
    (hdec : Tendsto (fun X : ℝ ↦ ∫ y in (-a)..b, g (-X + y * I)) atTop (𝓝 0)) :
    (∫ x in Iic x₁, g (x - a * I)) + (∫ s in (0 : ℝ)..1, g (γ s) * γ' s) -
      (∫ x in Iic x₂, g (x + b * I)) = ∮ z in C(0, 1), g z := by
  obtain ⟨Φ, hΦ⟩ := exists_logPrim hg
  set S : ℝ → ℂ := fun X ↦ (∫ x in (-X)..x₁, g (x - a * I)) +
    (∫ s in (0 : ℝ)..1, g (γ s) * γ' s) - ∫ x in (-X)..x₂, g (x + b * I)
  have hlim1 : Tendsto S atTop (𝓝 ((∫ x in Iic x₁, g (x - a * I)) +
      (∫ s in (0 : ℝ)..1, g (γ s) * γ' s) - (∫ x in Iic x₂, g (x + b * I)))) :=
    ((intervalIntegral_tendsto_integral_Iic x₁ hlo tendsto_neg_atTop_atBot).add
      tendsto_const_nhds).sub (intervalIntegral_tendsto_integral_Iic x₂ hup
        tendsto_neg_atTop_atBot)
  have hS : ∀ X : ℝ, max 1 (max (-x₁) (-x₂)) ≤ X →
      S X = (∮ z in C(0, 1), g z) + I * ∫ y in (-a)..b, g (-X + y * I) := fun X hX ↦ by
    have hX0 : 0 < X := by linarith [le_max_left 1 (max (-x₁) (-x₂))]
    have hX1 : -X ≤ x₁ := by
      linarith [le_max_left (-x₁) (-x₂), le_max_right 1 (max (-x₁) (-x₂))]
    have hX2 : -X ≤ x₂ := by
      linarith [le_max_right (-x₁) (-x₂), le_max_right 1 (max (-x₁) (-x₂))]
    -- the rays
    have hray : ∀ c : ℂ, c.im ≠ 0 → ∀ e : ℝ, -X ≤ e →
        IntegrableOn (fun x : ℝ ↦ g (x + c)) (Iic e) →
        ∫ x in (-X)..e, g (x + c) =
          Φ (Complex.log (e + c)) - Φ (Complex.log (((-X : ℝ) : ℂ) + c)) := by
      intro c hc e he hint
      have h := integral_slit_eq_logPrim_sub (g := g) hΦ (z := fun x : ℝ ↦ (x : ℂ) + c)
        (z' := fun _ ↦ 1) (a := -X) (b := e)
        (fun s _ ↦ by simpa using ((hasDerivAt_id (s : ℂ)).add_const c).comp_ofReal)
        (fun s _ ↦ Or.inr (by simpa using hc))
        (by simpa using (hint.mono_set (by
          rw [uIcc_of_le he]; exact Icc_subset_Iic_self)).intervalIntegrable)
      simpa using h
    have hlo' := hray (-(a * I)) (by simpa using ha.ne') x₁ hX1
      (by simpa [sub_eq_add_neg] using hlo)
    have hup' := hray (b * I) (by simpa using hb.ne') x₂ hX2 hup
    have hmid := integral_slit_eq_logPrim_sub (g := g) hΦ (a := 0) (b := 1)
      (fun s hs ↦ hγ s (by rwa [uIcc_of_le zero_le_one] at hs))
      (fun s hs ↦ hγs s (by rwa [uIcc_of_le zero_le_one] at hs)) hγi
    rw [hγ0, hγ1] at hmid
    -- the vertical segment, with the logarithm `log(X − iy) + πi`
    set L : ℝ → ℂ := fun y ↦ Complex.log ((X : ℂ) - y * I) + π * I
    have hsl : ∀ y : ℝ, (X : ℂ) - y * I ∈ slitPlane := fun y ↦ Or.inl (by simpa using hX0)
    have hexpL : ∀ y : ℝ, cexp (L y) = -X + y * I := fun y ↦ by
      simp only [L]
      rw [Complex.exp_add, exp_log (slitPlane_ne_zero (hsl y)), exp_pi_mul_I]; ring
    have hLd : ∀ y ∈ [[-a, b]], HasDerivAt L (((X : ℂ) - y * I)⁻¹ * (-I)) y := fun y _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ (X : ℂ) - y * I) (-I) y := by
        simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_sub (X : ℂ)).comp_ofReal
      exact ((hasDerivAt_log (hsl y)).comp y h1).add_const _
    have hvcont : Continuous fun y : ℝ ↦ g (-X + y * I) := by
      refine continuous_iff_continuousAt.2 fun y ↦
        (continuousAt_of_differentiableOn_compl_zero hg ?_).comp (by fun_prop)
      intro h; have := congrArg re h; simp at this; linarith
    have hvert : ∫ y in (-a)..b, g (cexp (L y)) * cexp (L y) * (((X : ℂ) - y * I)⁻¹ * (-I)) =
        I * ∫ y in (-a)..b, g (-X + y * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have h0 : (X : ℂ) - y * I ≠ 0 := slitPlane_ne_zero (hsl y)
      simp only [hexpL]
      field_simp
      ring
    have hv := integral_eq_logPrim_sub hΦ hLd (by
      rw [intervalIntegrable_congr (g := fun y : ℝ ↦ g (-X + y * I) * I) (fun y _ ↦ by
        have h0 : (X : ℂ) - y * I ≠ 0 := slitPlane_ne_zero (hsl y)
        simp only [hexpL]; field_simp; ring)]
      exact (hvcont.mul continuous_const).intervalIntegrable _ _)
    rw [hvert] at hv
    -- the logarithms at the ends of the segment
    have hLb : L b = Complex.log (((-X : ℝ) : ℂ) + b * I) := by
      have him : ((X : ℂ) - b * I).im < 0 := by simpa using hb
      simp only [L]
      rw [show (((-X : ℝ) : ℂ) + b * I) = -((X : ℂ) - b * I) by push_cast; ring,
        Complex.log, Complex.log, norm_neg,
        arg_neg_eq_arg_add_pi_of_im_neg him]
      push_cast; ring
    have hLa : L (-a) = Complex.log (((-X : ℝ) : ℂ) + -(a * I)) + 2 * π * I := by
      have him : 0 < ((X : ℂ) + a * I).im := by simpa using ha
      simp only [L]
      rw [show (((-X : ℝ) : ℂ) + -(a * I)) = -((X : ℂ) + a * I) by push_cast; ring,
        Complex.log, Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos him]
      push_cast; ring_nf
    rw [hLb, hLa] at hv
    have hper := logPrim_add_two_pi_I_sub hg hΦ (Complex.log (((-X : ℝ) : ℂ) + -(a * I)))
    simp only [S]
    simp only [sub_eq_add_neg (_ : ℂ) ((a : ℂ) * I)] at hmid ⊢
    rw [hlo', hup', hmid]
    rw [show ((-X : ℝ) : ℂ) = -(X : ℂ) by push_cast; ring] at hv hper ⊢
    linear_combination -hv + hper
  have hlim2 : Tendsto S atTop (𝓝 ((∮ z in C(0, 1), g z) + I * 0)) := by
    refine Tendsto.congr' (EventuallyEq.symm ?_) (tendsto_const_nhds.add (hdec.const_mul I))
    filter_upwards [eventually_ge_atTop (max 1 (max (-x₁) (-x₂)))] with X hX
    exact hS X hX
  rw [mul_zero, add_zero] at hlim2
  exact tendsto_nhds_unique hlim1 hlim2

/-- **Residue from a Laurent expansion on the unit circle.** If `f(z) = Σ_i c_i z^{e_i}` on
`|z| = 1` with `Σ‖c_i‖ < ∞` (any countable index set, integer exponents), then
`∮_{|z|=1} f = 2πi·Σ_{e_i = −1} c_i`. -/
theorem hasSum_circleIntegral_of_laurent {ι : Type*} [Countable ι] {c : ι → ℂ} {e : ι → ℤ}
    {f : ℂ → ℂ} (hc : Summable fun i ↦ ‖c i‖)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i ↦ c i * z ^ e i) (f z)) :
    HasSum (fun i ↦ if e i = -1 then 2 * π * I * c i else 0) (∮ z in C(0, 1), f z) := by
  have hc0 : ∀ θ, circleMap 0 1 θ ≠ 0 := fun θ h0 ↦ by
    have := norm_circleMap_zero 1 θ; rw [h0, norm_zero] at this; norm_num at this
  set F : ι → C(ℝ, ℂ) := fun i ↦ ⟨fun θ ↦ deriv (circleMap 0 1) θ •
      (c i * circleMap 0 1 θ ^ e i), by
    simp only [deriv_circleMap, smul_eq_mul]
    exact ((continuous_circleMap 0 1).mul continuous_const).mul (continuous_const.mul
      ((continuous_circleMap 0 1).zpow₀ _ fun θ ↦ Or.inl (hc0 θ)))⟩
  have hb : ∀ i θ, ‖F i θ‖ = ‖c i‖ := fun i θ ↦ by
    simp [F, norm_zpow, norm_circleMap_zero]
  have hsum : Summable fun i ↦
      ‖(F i).restrict (⟨uIcc 0 (2 * π), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ :=
    hc.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ (hb i x).le
  have hI := intervalIntegral.hasSum_intervalIntegral_of_summable_norm hsum
  have hR : ∫ θ in (0 : ℝ)..2 * π, ∑' i, F i θ = ∮ z in C(0, 1), f z := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [F, ContinuousMap.coe_mk]
    rw [tsum_const_smul'' (deriv (circleMap 0 1) θ),
      (hf _ (by rw [norm_circleMap_zero]; norm_num)).tsum_eq]
  have hL : ∀ i, ∫ θ in (0 : ℝ)..2 * π, F i θ = if e i = -1 then 2 * π * I * c i else 0 := by
    intro i
    have h : ∫ θ in (0 : ℝ)..2 * π, F i θ = ∮ z in C(0, 1), c i * (z - 0) ^ e i := by
      simp only [circleIntegral, F, ContinuousMap.coe_mk, sub_zero]
    rw [h, circleIntegral.integral_const_mul]
    split_ifs with hi
    · simp only [hi, zpow_neg_one]
      rw [circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self one_pos)]
      ring
    · rw [circleIntegral.integral_sub_zpow_of_ne hi, mul_zero]
  rw [hR] at hI
  exact hI.congr_fun fun i ↦ (hL i).symm

end QSeries.Analytic
