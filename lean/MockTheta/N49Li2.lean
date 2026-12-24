module

public import MockTheta.N47F
public import MockTheta.Z8P300d
import Mathlib.Tactic

/-!
# The principal dilogarithm `Li2c` in the strip and on its cut

Facts about `Li₂(z) = ∫₀¹ z·f(tz) dt` (`V189.Li2c`, `f(w) = −log(1 − w)/w`) used for v19
Lemma B:

* `n49_Li2c_reflect`: `Li₂(−e^w) + Li₂(−e^{−w}) = −π²/6 − w²/2` for `|Im w| < π`;
* `n49_tendsto_Li2c_cut`: for real `X ≥ 1`, `Li₂(Xe^{−iθ}) → Li₂(X)` as `θ → 0⁺`, that is, on
  the cut `[1, ∞)` the integral is the boundary value from below, `Li₂(X − i0)` (dominated
  convergence; `|1 − tXe^{−iθ}| ≥ |1 − tX|`);
* `n49_Li2c_one`: `Li₂(1) = Σ 1/k²` (the integral agrees with the series also at `1`);
* `n49_im_Li2c_nonpos`: `Im Li₂(X) ≤ 0` for real `X`;
* `n49_Li2_conj`: the series `V210.Li2` commutes with complex conjugation.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N49

open MockTheta.V189 MockTheta.N47 QSeries.Analytic

lemma n49_Li2c_neg_one : Li2c (-1) = -((π : ℂ) ^ 2 / 12) := by
  rw [Li2c_eq_Li2 (by simp) (by norm_num), MockTheta.Z8.z8_Li2_neg_one]

/-- `log(1 + e^w) = log(1 + e^{−w}) + w` for `|Im w| < π`. -/
lemma n49_log_one_add_exp {w : ℂ} (hw : |w.im| < π) :
    Complex.log (1 + cexp w) = Complex.log (1 + cexp (-w)) + w := by
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-π) π
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUc : Convex ℝ U := (convex_Ioo (-π) π).linear_preimage Complex.imLm
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < π := fun z ↦ by simp [U, abs_lt]
  have hneg : ∀ z : ℂ, |z.im| < π → |(-z).im| < π := fun z h ↦ by rwa [neg_im, abs_neg]
  set E : ℂ → ℂ := fun z ↦ Complex.log (1 + cexp z) - Complex.log (1 + cexp (-z)) - z
  have hE : ∀ z ∈ U, HasDerivAt E 0 z := by
    intro z hz
    have hz' := (hmem z).1 hz
    have h1 := ((hasDerivAt_exp z).const_add 1).clog (one_add_exp_mem_slitPlane hz')
    have h2 := (((hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).const_add 1).clog
      (one_add_exp_mem_slitPlane (hneg z hz'))
    refine ((h1.sub h2).sub (hasDerivAt_id z)).congr_deriv ?_
    have ha : 1 + cexp z ≠ 0 := slitPlane_ne_zero (one_add_exp_mem_slitPlane hz')
    have hb : 1 + cexp (-z) ≠ 0 := slitPlane_ne_zero (one_add_exp_mem_slitPlane (hneg z hz'))
    simp only [Function.comp_apply]
    rw [Complex.exp_neg] at hb ⊢
    have h0 := Complex.exp_ne_zero z
    have hb' : cexp z + 1 ≠ 0 := by rwa [add_comm]
    field_simp
    ring
  have hdiff : DifferentiableOn ℂ E U := fun z hz ↦
    (hE z hz).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv E) 0 := fun z hz ↦ (hE z hz).deriv
  have h0 : (0 : ℂ) ∈ U := (hmem 0).2 (by simpa using Real.pi_pos)
  have hc := hU.is_const_of_deriv_eq_zero hUc.isPreconnected hdiff hderiv ((hmem w).2 hw) h0
  have hE0 : E 0 = 0 := by simp [E]
  rw [hE0] at hc
  simp only [E] at hc
  linear_combination hc

/-- **Reflection**: `Li₂(−e^w) + Li₂(−e^{−w}) = −π²/6 − w²/2` for `|Im w| < π`. -/
theorem n49_Li2c_reflect {w : ℂ} (hw : |w.im| < π) :
    Li2c (-cexp w) + Li2c (-cexp (-w)) = -((π : ℂ) ^ 2 / 6) - w ^ 2 / 2 := by
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-π) π
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUc : Convex ℝ U := (convex_Ioo (-π) π).linear_preimage Complex.imLm
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < π := fun z ↦ by simp [U, abs_lt]
  have hneg : ∀ z : ℂ, |z.im| < π → |(-z).im| < π := fun z h ↦ by rwa [neg_im, abs_neg]
  set D : ℂ → ℂ := fun z ↦ Li2c (-cexp z) + Li2c (-cexp (-z)) + z ^ 2 / 2
  have hD : ∀ z ∈ U, HasDerivAt D 0 z := by
    intro z hz
    have hz' := (hmem z).1 hz
    have h1 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud hz')).comp z (hasDerivAt_exp z).neg
    have h2 := (hasDerivAt_Li2c (n47_neg_exp_mem_Ud (hneg z hz'))).comp z
      ((hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)).neg
    have h3 : HasDerivAt (fun z : ℂ ↦ z ^ 2 / 2) z z := by
      have := (hasDerivAt_pow 2 z).div_const 2
      simpa using this
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hne : -cexp z ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero z)
    have hne' : -cexp (-z) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero (-z))
    rw [fL_eq hne, fL_eq hne', sub_neg_eq_add, sub_neg_eq_add, n49_log_one_add_exp hz']
    field_simp
    ring
  have hdiff : DifferentiableOn ℂ D U := fun z hz ↦
    (hD z hz).differentiableAt.differentiableWithinAt
  have hderiv : U.EqOn (deriv D) 0 := fun z hz ↦ (hD z hz).deriv
  have h0 : (0 : ℂ) ∈ U := (hmem 0).2 (by simpa using Real.pi_pos)
  have hc := hU.is_const_of_deriv_eq_zero hUc.isPreconnected hdiff hderiv ((hmem w).2 hw) h0
  have hD0 : D 0 = -((π : ℂ) ^ 2 / 6) := by
    simp only [D, neg_zero, Complex.exp_zero, n49_Li2c_neg_one]; ring
  rw [hD0] at hc
  simp only [D] at hc
  linear_combination hc

/-- The series `Li₂` commutes with conjugation. -/
lemma n49_Li2_conj (z : ℂ) : V210.Li2 (conj z) = conj (V210.Li2 z) := by
  rw [V210.Li2, V210.Li2, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_
  rw [map_div₀, map_pow, map_pow, map_add, map_one, Complex.conj_natCast]

/-! ### The cut -/

lemma n49_mem_Ud_of_im_ne {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) : (t : ℂ) * z ∈ Uslit := by
  rcases eq_or_ne t 0 with h | h
  · subst h; simpa using zero_mem_Ud
  · exact mem_Ud.2 (Or.inr (by simp [h, hz]))

lemma n49_norm_one_sub_ge {X t θ : ℝ} (htX : 0 ≤ t * X) :
    |1 - t * X| ≤ ‖1 - (t : ℂ) * ((X : ℂ) * cexp (-(θ * I)))‖ := by
  have e : (1 : ℂ) - (t : ℂ) * ((X : ℂ) * cexp (-(θ * I))) =
      ((1 - t * X * Real.cos θ : ℝ) : ℂ) + ((t * X * Real.sin θ : ℝ) : ℂ) * I := by
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [e, ← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_add_mul_I]
  refine Real.sqrt_le_sqrt ?_
  have hc := Real.cos_le_one θ
  have hs := Real.sin_sq_add_cos_sq θ
  nlinarith [mul_nonneg htX (sub_nonneg.2 hc)]

lemma n49_norm_log_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
  rw [Complex.log]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  linarith [abs_arg_le_pi z]

lemma n49_intervalIntegrable_log_affine (X : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (1 - t * X)) volume 0 1 := by
  rcases eq_or_ne X 0 with h | h
  · subst h; simp
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (1 - u)) volume (1 - 1) (1 - (1 - X)) :=
    (intervalIntegral.intervalIntegrable_log' (a := 1) (b := 1 - X)).comp_sub_left 1
  have h2 := h1.comp_mul_right (c := X)
  simp only [sub_self, sub_sub_cancel, zero_div, div_self h] at h2
  exact h2

/-- **The cut**: for real `X ≥ 1`, `Li₂(Xe^{−iθ}) → Li₂(X)` as `θ → 0⁺`. -/
theorem n49_tendsto_Li2c_cut {X : ℝ} (hX : 1 ≤ X) :
    Tendsto (fun θ : ℝ ↦ Li2c ((X : ℂ) * cexp (-(θ * I)))) (𝓝[>] 0) (𝓝 (Li2c X)) := by
  have hX0 : 0 < X := by linarith
  set z : ℝ → ℂ := fun θ ↦ (X : ℂ) * cexp (-(θ * I))
  have hzn : ∀ θ, ‖z θ‖ = X := fun θ ↦ by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX0.le]
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have hzim : ∀ θ, (z θ).im = -(X * Real.sin θ) := fun θ ↦ by
    simp only [z]
    rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hz0 : Tendsto z (𝓝 0) (𝓝 (X : ℂ)) := by
    have : Continuous z := by fun_prop
    simpa [z] using this.tendsto 0
  -- eventually `0 < θ < π`
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < π := by
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < π :=
      nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with θ h h' using ⟨h', h⟩
  have hsin : ∀ θ, 0 < θ → θ < π → (z θ).im ≠ 0 := fun θ h0 h1 ↦ by
    rw [hzim]; have := Real.sin_pos_of_pos_of_lt_pi h0 h1; nlinarith
  set bound : ℝ → ℝ := fun t ↦ 2 * X * (|Real.log (1 - t * X)| + Real.log (1 + X) + π + 1)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · -- measurability
    filter_upwards [hev] with θ ⟨h0, h1⟩
    refine Continuous.aestronglyMeasurable ?_
    refine continuous_const.mul ?_
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    exact ((differentiableOn_fL.differentiableAt
      (isOpen_Ud.mem_nhds (n49_mem_Ud_of_im_ne (hsin θ h0 h1) t))).continuousAt).comp
      (f := fun t : ℝ ↦ (t : ℂ) * z θ) (by fun_prop)
  · -- the bound
    filter_upwards [hev] with θ ⟨h0, h1⟩
    have hne : ∀ᵐ t : ℝ, t ≠ 1 / X := by
      simpa using (Set.countable_singleton (1 / X)).ae_notMem volume
    filter_upwards [hne] with t ht htI
    rw [Set.uIoc_of_le zero_le_one] at htI
    obtain ⟨ht0, ht1⟩ := htI
    have htz0 : (t : ℂ) * z θ ≠ 0 := by
      refine mul_ne_zero (ofReal_ne_zero.2 ht0.ne') fun h ↦ ?_
      have := hzn θ; rw [h, norm_zero] at this; linarith
    have hF : z θ * fL ((t : ℂ) * z θ) = -Complex.log (1 - (t : ℂ) * z θ) / t := by
      rw [fL_eq htz0]
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      have hz : z θ ≠ 0 := fun h ↦ htz0 (by rw [h, mul_zero])
      field_simp
    rw [hF, norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have hb0 : 0 ≤ |Real.log (1 - t * X)| + Real.log (1 + X) + π := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + X)
      positivity
    rcases le_or_gt t (1 / (2 * X)) with hts | hts
    · -- `|tz| ≤ ½`
      have hn : ‖-((t : ℂ) * z θ)‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hzn]
        rw [le_div_iff₀ (by positivity)] at hts; nlinarith
      have hl := Complex.norm_log_one_add_half_le_self hn
      rw [← sub_eq_add_neg, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        hzn] at hl
      rw [div_le_iff₀ ht0]
      have : 3 / 2 * (t * X) ≤ bound t * t := by
        simp only [bound]
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * X) hb0) ht0.le]
      linarith
    · -- `t > 1/(2X)`
      have hti : 1 / t < 2 * X := by
        rw [div_lt_iff₀ ht0]; rw [div_lt_iff₀ (by positivity)] at hts; linarith
      have hlog := n49_norm_log_le (1 - (t : ℂ) * z θ)
      have hge := n49_norm_one_sub_ge (X := X) (t := t) (θ := θ) (by positivity)
      have hle : ‖1 - (t : ℂ) * z θ‖ ≤ 1 + X := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hzn]
        nlinarith
      have hb : 0 < |1 - t * X| := abs_pos.2 (fun h ↦ ht (eq_div_of_mul_eq hX0.ne' (by linarith)))
      have hlabs : |Real.log ‖1 - (t : ℂ) * z θ‖| ≤
          |Real.log (1 - t * X)| + Real.log (1 + X) := by
        have hpos : 0 < ‖1 - (t : ℂ) * z θ‖ := lt_of_lt_of_le hb hge
        rw [← Real.log_abs (1 - t * X)]
        have hl1 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + X)
        rcases le_or_gt 1 ‖1 - (t : ℂ) * z θ‖ with h1 | h1
        · rw [abs_of_nonneg (Real.log_nonneg h1)]
          have := Real.log_le_log hpos hle
          linarith [abs_nonneg (Real.log |1 - t * X|)]
        · rw [abs_of_neg (Real.log_neg hpos h1)]
          have h2 := Real.log_le_log hb hge
          have h3 : Real.log |1 - t * X| < 0 := Real.log_neg hb (lt_of_le_of_lt hge h1)
          rw [abs_of_neg h3]; linarith
      have hnum : ‖Complex.log (1 - (t : ℂ) * z θ)‖ ≤
          |Real.log (1 - t * X)| + Real.log (1 + X) + π := by linarith
      calc ‖Complex.log (1 - (t : ℂ) * z θ)‖ / t =
            ‖Complex.log (1 - (t : ℂ) * z θ)‖ * (1 / t) := by ring
        _ ≤ (|Real.log (1 - t * X)| + Real.log (1 + X) + π) * (2 * X) := by
            gcongr
        _ ≤ bound t := by simp only [bound]; nlinarith
  · -- integrability of the bound
    have h := (n49_intervalIntegrable_log_affine X).abs
    exact ((h.add intervalIntegrable_const).add intervalIntegrable_const |>.add
      intervalIntegrable_const).const_mul (2 * X)
  · -- pointwise limits
    have hne : ∀ᵐ t : ℝ, t ≠ 1 / X := by
      simpa using (Set.countable_singleton (1 / X)).ae_notMem volume
    filter_upwards [hne] with t ht htI
    rw [Set.uIoc_of_le zero_le_one] at htI
    obtain ⟨ht0, ht1⟩ := htI
    have hzt : Tendsto (fun θ ↦ (t : ℂ) * z θ) (𝓝[>] 0) (𝓝 ((t : ℂ) * X)) :=
      (hz0.const_mul _).mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne (show t * X ≠ 1 from fun h ↦ ht (eq_div_of_mul_eq hX0.ne' h)) with
      hlt | hgt
    · -- `tX < 1`: continuity of `f`
      have hmem : (t : ℂ) * X ∈ Uslit := mem_Ud.2 (Or.inl (by simpa using hlt))
      have hc := (differentiableOn_fL.differentiableAt (isOpen_Ud.mem_nhds hmem)).continuousAt
      exact ((hz0.mono_left nhdsWithin_le_nhds)).mul (hc.tendsto.comp hzt)
    · -- `tX > 1`: continuity of `log` from the upper half-plane
      have htX0 : (t : ℂ) * X ≠ 0 := by
        refine mul_ne_zero (ofReal_ne_zero.2 ht0.ne') (ofReal_ne_zero.2 hX0.ne')
      have hf : (X : ℂ) * fL ((t : ℂ) * X) = -Complex.log (1 - (t : ℂ) * X) / t := by
        rw [fL_eq htX0]
        have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
        have : (X : ℂ) ≠ 0 := ofReal_ne_zero.2 hX0.ne'
        field_simp
      rw [hf]
      have hre : (1 - (t : ℂ) * X).re < 0 := by simp; linarith
      have him : (1 - (t : ℂ) * X).im = 0 := by simp
      have hlog := continuousWithinAt_log_of_re_neg_of_im_zero hre him
      have hin : Tendsto (fun θ ↦ 1 - (t : ℂ) * z θ) (𝓝[>] 0)
          (𝓝[{z : ℂ | 0 ≤ z.im}] (1 - (t : ℂ) * X)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.sub hzt, ?_⟩
        filter_upwards [hev] with θ ⟨h0, h1⟩
        simp only [sub_im, one_im, im_ofReal_mul, hzim]
        have := Real.sin_pos_of_pos_of_lt_pi h0 h1
        nlinarith
      have hL := (hlog.tendsto.comp hin).neg.div_const (t : ℂ)
      refine hL.congr' ?_
      filter_upwards [hev] with θ ⟨h0, h1⟩
      have htz0 : (t : ℂ) * z θ ≠ 0 := by
        refine mul_ne_zero (ofReal_ne_zero.2 ht0.ne') fun h ↦ ?_
        have := hzn θ; rw [h, norm_zero] at this; linarith
      have hz : z θ ≠ 0 := fun h ↦ htz0 (by rw [h, mul_zero])
      simp only [Function.comp_apply]
      rw [fL_eq htz0]
      have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      field_simp
      simp only [z]; ring

/-- `Li₂(1) = Σ 1/k²`: the integral agrees with the series at `1`. -/
theorem n49_Li2c_one : Li2c 1 = V210.Li2 1 := by
  have h1 := n49_tendsto_Li2c_cut (X := 1) le_rfl
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < θ ∧ θ < π := by
    have h : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ < π := nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)
    filter_upwards [h, self_mem_nhdsWithin] with θ h h' using ⟨h', h⟩
  have hn : ∀ θ : ℝ, ‖((1 : ℝ) : ℂ) * cexp (-(θ * I))‖ = 1 := fun θ ↦ by
    rw [ofReal_one, one_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h2 : Tendsto (fun θ : ℝ ↦ V210.Li2 (((1 : ℝ) : ℂ) * cexp (-(θ * I)))) (𝓝[>] 0)
      (𝓝 (V210.Li2 1)) := by
    have hc : ContinuousWithinAt V210.Li2 (Metric.closedBall 0 1) 1 :=
      continuousOn_Li2 1 (by simp)
    refine hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Continuous fun θ : ℝ ↦ ((1 : ℝ) : ℂ) * cexp (-(θ * I)) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    · exact Eventually.of_forall fun θ ↦ by rw [Metric.mem_closedBall, dist_zero_right, hn θ]
  have h3 : Tendsto (fun θ : ℝ ↦ Li2c (((1 : ℝ) : ℂ) * cexp (-(θ * I)))) (𝓝[>] 0)
      (𝓝 (V210.Li2 1)) := by
    refine h2.congr' ?_
    filter_upwards [hev] with θ ⟨h0, h1⟩
    refine (Li2c_eq_Li2 (hn θ).le fun h ↦ ?_).symm
    have him := congrArg Complex.im h
    rw [ofReal_one, one_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at him
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_one, mul_zero, zero_add,
      one_im, Real.sin_neg] at him
    have := Real.sin_pos_of_pos_of_lt_pi h0 h1
    linarith
  have := tendsto_nhds_unique h1 h3
  simpa using this

/-- `Im Li₂(X) ≤ 0` for real `X` (on the cut the integral is the value from below). -/
theorem n49_im_Li2c_nonpos (X : ℝ) : (Li2c X).im ≤ 0 := by
  rw [Li2c]
  by_cases hI : IntervalIntegrable (fun t : ℝ ↦ (X : ℂ) * fL ((t : ℂ) * X)) volume 0 1
  · have h := intervalIntegral.intervalIntegral_im hI
    simp only [RCLike.im_to_complex] at h
    rw [← h]
    have hn : 0 ≤ ∫ t in (0 : ℝ)..1, -((X : ℂ) * fL ((t : ℂ) * X)).im := by
      refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
      rcases eq_or_ne ((t : ℂ) * X) 0 with h0 | h0
      · rw [h0, fL_zero]; simp
      have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul h0
      have hX0 : (X : ℂ) ≠ 0 := right_ne_zero_of_mul h0
      have htp : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ ht0 (by rw [← h]; simp))
      rw [fL_eq h0]
      have e : (X : ℂ) * (-Complex.log (1 - (t : ℂ) * X) / ((t : ℂ) * X)) =
          -Complex.log (1 - (t : ℂ) * X) / (t : ℂ) := by field_simp
      rw [e, show (1 : ℂ) - (t : ℂ) * X = ((1 - t * X : ℝ) : ℂ) by push_cast; ring]
      rw [neg_div, neg_im, neg_neg, Complex.div_ofReal_im, Complex.log_im]
      exact div_nonneg (Complex.arg_nonneg_iff.2 (by simp)) htp.le
    rw [intervalIntegral.integral_neg] at hn
    linarith
  · rw [intervalIntegral.integral_undef hI]; simp

end MockTheta.N49
