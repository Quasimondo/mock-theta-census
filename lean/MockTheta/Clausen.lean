module

public import MockTheta.LemmaP186
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# The dilogarithm on `ℂ ∖ [1, ∞)` and the Clausen function

`Li₂(z) = ∫₀¹ z·f(tz) dt`, `f(w) = −log(1 − w)/w` (`f(0) = 1`, a `dslope`), is analytic on
`ℂ ∖ [1, ∞)` with `Li₂′ = f` (the integral over the segment is a primitive on a domain star-shaped
about `0`), and it is the series `Σ z^k/k²` on the closed unit disc without `1` (equal derivatives
on the open disc, continuity on the boundary). On the unit circle: `Re Li₂(e^{ix}) = π²/6 −
x(2π − x)/4` for `0 ≤ x ≤ 2π` (the Fourier series of the Bernoulli polynomial `B₂`, Mathlib), and
`Im Li₂(e^{ix}) = Cl₂(x)` with `Cl₂′(x) = −log(2 sin(x/2))` on `(0, 2π)`. Consequences: `Cl₂` is
odd and `2π`-periodic, increases on `[0, π/3]` and decreases on `[π/3, π]`, `|Cl₂| ≤ Cl₂(π/3) = V`,
and `Cl₂(y) ≤ y(1 − log(2 sin(y/2)))` for `0 < y ≤ π/3`. Also `1 ≤ V ≤ 1.025`, from the series in
blocks of six terms.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.V189

/-! ### `Li₂` on `ℂ ∖ [1, ∞)` -/

/-- `ℂ ∖ [1, ∞)`. -/
def Uslit : Set ℂ := {z | 1 - z ∈ slitPlane}

lemma isOpen_Ud : IsOpen Uslit := isOpen_slitPlane.preimage (by fun_prop)

lemma mem_Ud {z : ℂ} : z ∈ Uslit ↔ z.re < 1 ∨ z.im ≠ 0 := by
  change 1 - z ∈ slitPlane ↔ _
  rw [mem_slitPlane_iff]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero, sub_pos]

lemma zero_mem_Ud : (0 : ℂ) ∈ Uslit := mem_Ud.2 (Or.inl (by simp))

lemma smul_mem_Ud {z : ℂ} (hz : z ∈ Uslit) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t : ℂ) * z ∈ Uslit := by
  rcases eq_or_lt_of_le ht0 with h | h
  · subst h; simpa using zero_mem_Ud
  rw [mem_Ud] at hz ⊢
  simp only [re_ofReal_mul, im_ofReal_mul]
  rcases hz with hz | hz
  · left
    rcases le_or_gt z.re 0 with h0 | h0
    · nlinarith
    · nlinarith
  · right; exact mul_ne_zero h.ne' hz

lemma mem_Ud_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : z ∈ Uslit := by
  rw [mem_Ud]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  apply hz1
  apply Complex.ext
  · simp; linarith
  · simp [h2]

lemma differentiableOn_negLog : DifferentiableOn ℂ (fun w ↦ -Complex.log (1 - w)) Uslit :=
  fun w hw ↦ ((differentiableAt_log hw).comp w ((differentiableAt_const _).sub
    differentiableAt_id)).neg.differentiableWithinAt

/-- `f(w) = −log(1 − w)/w`, with `f(0) = 1`. -/
def fL (w : ℂ) : ℂ := dslope (fun w ↦ -Complex.log (1 - w)) 0 w

lemma differentiableOn_fL : DifferentiableOn ℂ fL Uslit :=
  (differentiableOn_dslope (isOpen_Ud.mem_nhds zero_mem_Ud)).2 differentiableOn_negLog

lemma fL_eq {w : ℂ} (hw : w ≠ 0) : fL w = -Complex.log (1 - w) / w := by
  rw [fL, dslope_of_ne _ hw, slope_def_module]; simp [div_eq_inv_mul]

/-- `Li₂(z) = ∫₀¹ z·f(tz) dt` on `ℂ ∖ [1, ∞)`. -/
def Li2c (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, z * fL (t * z)

/-- The integral `∫₀¹ z·f(tz) dt` is a primitive of `f` on a domain star-shaped about `0`. -/
theorem hasDerivAt_Li2c {z0 : ℂ} (hz0 : z0 ∈ Uslit) : HasDerivAt Li2c (fL z0) z0 := by
  set f := fL
  have hf : DifferentiableOn ℂ f Uslit := differentiableOn_fL
  set f' := deriv f
  have hf' : DifferentiableOn ℂ f' Uslit := hf.deriv isOpen_Ud
  obtain ⟨ε0, hε0, hb⟩ := Metric.isOpen_iff.1 isOpen_Ud z0 hz0
  set ε := ε0 / 2
  have hε : 0 < ε := by positivity
  have hcb : closedBall z0 ε ⊆ Uslit :=
    (closedBall_subset_ball (by simp only [ε]; linarith)).trans hb
  set K := (fun q : ℂ × ℝ ↦ (q.2 : ℂ) * q.1) '' (closedBall z0 ε ×ˢ Icc 0 1)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hKU : K ⊆ Uslit := by
    rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩; exact smul_mem_Ud (hcb h1) h2.1 h2.2
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hf'.continuousOn.mono hKU)
  have hmemK : ∀ z ∈ closedBall z0 ε, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ K :=
    fun z hz t ht ↦ ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  have hdiffAt : ∀ w ∈ Uslit, HasDerivAt f (f' w) w := fun w hw ↦
    (hf.differentiableAt (isOpen_Ud.mem_nhds hw)).hasDerivAt
  set F : ℂ → ℝ → ℂ := fun z t ↦ z * f (t * z)
  set F' : ℂ → ℝ → ℂ := fun z t ↦ f (t * z) + t * z * f' (t * z)
  have hcont : ∀ z ∈ closedBall z0 ε, ContinuousOn (F z) (Icc 0 1) := by
    intro z hz
    refine continuousOn_const.mul ((hf.continuousOn.mono hKU).comp (by fun_prop) ?_)
    intro t ht; exact hmemK z hz t ht
  have hcont' : ∀ z ∈ closedBall z0 ε, ContinuousOn (F' z) (Icc 0 1) := by
    intro z hz
    have h1 : ContinuousOn (fun t : ℝ ↦ f ((t : ℂ) * z)) (Icc 0 1) :=
      (hf.continuousOn.mono hKU).comp (by fun_prop) (fun t ht ↦ hmemK z hz t ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ f' ((t : ℂ) * z)) (Icc 0 1) :=
      (hf'.continuousOn.mono hKU).comp (by fun_prop) (fun t ht ↦ hmemK z hz t ht)
    exact h1.add ((by fun_prop : Continuous fun t : ℝ ↦ (t : ℂ) * z).continuousOn.mul h2)
  have hsub : Ι (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hball : ball z0 ε ⊆ closedBall z0 ε := ball_subset_closedBall
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := z0) (a := 0) (b := 1) (μ := volume)
    (bound := fun _ ↦ M1 + (‖z0‖ + ε) * M2) (ball_mem_nhds z0 hε)
    (eventually_of_mem (ball_mem_nhds z0 hε) fun z hz ↦
      ((hcont z (hball hz)).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hcont z0 (mem_closedBall_self hε.le)).mono (by
      rw [uIcc_of_le zero_le_one])).intervalIntegrable
    (((hcont' z0 (mem_closedBall_self hε.le)).mono hsub).aestronglyMeasurable
      measurableSet_uIoc) ?_ intervalIntegrable_const ?_
  rotate_left
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    have htI := hsub ht
    have hzc := hball hz
    have hk := hmemK z hzc t htI
    simp only [F']
    have hz' : ‖z‖ ≤ ‖z0‖ + ε := by
      have h1 := mem_closedBall.1 hzc
      rw [dist_eq_norm] at h1
      linarith [norm_le_insert' z z0]
    have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htI.1]; exact htI.2
    calc ‖f (t * z) + t * z * f' (t * z)‖ ≤ ‖f (t * z)‖ + ‖(t : ℂ)‖ * ‖z‖ * ‖f' (t * z)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ M1 + 1 * (‖z0‖ + ε) * M2 :=
          add_le_add (hM1 _ hk) (mul_le_mul (mul_le_mul ht1 hz' (norm_nonneg _) zero_le_one)
            (hM2 _ hk) (norm_nonneg _) (by positivity))
      _ = M1 + (‖z0‖ + ε) * M2 := by ring
  · refine Eventually.of_forall fun t ht z hz ↦ ?_
    have htI := hsub ht
    have hk := hKU (hmemK z (hball hz) t htI)
    have h1 : HasDerivAt (fun z ↦ f ((t : ℂ) * z)) (f' (t * z) * t) z :=
      (hdiffAt _ hk).comp z (((hasDerivAt_id z).const_mul (t : ℂ)).congr_deriv (by simp))
    have := (hasDerivAt_id z).mul h1
    refine this.congr_deriv ?_
    simp only [F', id]; ring
  -- the integral of `F'` is `f(z0)`
  refine key.2.congr_deriv ?_
  have hG : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * f (t * z0)) (F' z0 t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hk := hKU (hmemK z0 (mem_closedBall_self hε.le) t ht)
    have h1 : HasDerivAt (fun w : ℂ ↦ w * f (w * z0)) (F' z0 t) (t : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ ↦ f (w * z0)) (f' (t * z0) * z0) (t : ℂ) :=
        (hdiffAt _ hk).comp (t : ℂ) (hasDerivAt_mul_const z0)
      refine ((hasDerivAt_id (t : ℂ)).mul h2).congr_deriv ?_
      simp only [F', id]; ring
    exact h1.comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG key.1]
  simp

lemma fL_zero : fL 0 = 1 := by
  rw [fL, dslope_same]
  have h : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-1) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).clog (by simp)
    simpa using this
  exact (h.neg.congr_deriv (neg_neg 1)).deriv

lemma hasSum_fL {z : ℂ} (hz : ‖z‖ < 1) : HasSum (fun k : ℕ ↦ z ^ k / ((k : ℂ) + 1)) (fL z) := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [fL_zero]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext k; rcases k with _ | k <;> simp
  · rw [fL_eq h0]
    convert (Complex.hasSum_taylorSeries_neg_log' hz).div_const z using 1
    funext k; field_simp; ring

lemma Li2c_zero : Li2c 0 = 0 := by simp [Li2c]

lemma Li2_zero' : V210.Li2 0 = 0 := by simp [V210.Li2]

lemma hasDerivAt_Li2_series {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt V210.Li2 (fL z) z := by
  set r := (1 + ‖z‖) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hzr : ‖z‖ < r := by simp only [r]; linarith
  have hn : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n ↦ by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]; exact_mod_cast n.succ_ne_zero
  have hd : ∀ (n : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) r →
      HasDerivAt (fun w : ℂ ↦ w ^ (n + 1) / ((n : ℂ) + 1) ^ 2) (y ^ n / ((n : ℂ) + 1)) y := by
    intro n y _
    refine ((hasDerivAt_pow (n + 1) y).div_const _).congr_deriv ?_
    have := hn n
    push_cast; field_simp
  have hb : ∀ (n : ℕ) (y : ℂ), y ∈ ball (0 : ℂ) r → ‖y ^ n / ((n : ℂ) + 1)‖ ≤ r ^ n := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_div, norm_pow]
    have h1 : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    calc ‖y‖ ^ n / ‖(n : ℂ) + 1‖ ≤ ‖y‖ ^ n / 1 := by gcongr
      _ ≤ r ^ n := by rw [div_one]; gcongr
  have := hasDerivAt_tsum_of_isPreconnected (summable_geometric_of_lt_one hr0 hr1)
    isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hd hb
    (mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hzr)) (by simp)
    (mem_ball_zero_iff.2 hzr)
  rw [(hasSum_fL hz).tsum_eq] at this
  exact this

lemma ball_subset_Ud : ball (0 : ℂ) 1 ⊆ Uslit := fun z hz ↦
  mem_Ud_of_norm_le (mem_ball_zero_iff.1 hz).le (fun h ↦ by
    rw [h, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl _ hz)

/-- `Li₂` of `ℂ ∖ [1, ∞)` is the series on the closed unit disc without `1`. -/
theorem Li2c_eq_Li2 {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : Li2c z = V210.Li2 z := by
  have hopen : EqOn Li2c V210.Li2 (ball 0 1) := by
    intro w hw
    have hdiff : DifferentiableOn ℂ (fun w ↦ Li2c w - V210.Li2 w) (ball 0 1) := fun y hy ↦
      ((hasDerivAt_Li2c (ball_subset_Ud hy)).sub
        (hasDerivAt_Li2_series (mem_ball_zero_iff.1 hy))).differentiableAt.differentiableWithinAt
    have hderiv : EqOn (deriv fun w ↦ Li2c w - V210.Li2 w) 0 (ball 0 1) := fun y hy ↦ by
      have hd := (hasDerivAt_Li2c (ball_subset_Ud hy)).sub
        (hasDerivAt_Li2_series (mem_ball_zero_iff.1 hy))
      simp only [Pi.zero_apply]
      exact hd.deriv.trans (sub_self _)
    have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hdiff hderiv (mem_ball_self one_pos) hw
    rw [Li2c_zero, Li2_zero', sub_zero] at this
    exact sub_eq_zero.1 this.symm
  have hT : closedBall (0 : ℂ) 1 \ {1} ⊆ Uslit := fun w hw ↦
    mem_Ud_of_norm_le (mem_closedBall_zero_iff.1 hw.1) hw.2
  refine hopen.of_subset_closure (t := closedBall (0 : ℂ) 1 \ {1}) ?_ ?_ ?_ ?_
    ⟨mem_closedBall_zero_iff.2 hz, hz1⟩
  · exact fun w hw ↦ (hasDerivAt_Li2c (hT hw)).continuousAt.continuousWithinAt
  · exact continuousOn_Li2.mono sdiff_subset
  · intro w hw
    exact ⟨ball_subset_closedBall hw, fun h ↦ by
      rw [h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw⟩
  · rw [closure_ball 0 one_ne_zero]; exact sdiff_subset

/-! ### The unit circle -/

/-- `Cl₂(x) = Σ_{k≥1} sin(kx)/k²`. -/
def Cl2 (x : ℝ) : ℝ := ∑' k : ℕ, Real.sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2

/-- `Σ_{k≥1} cos(kx)/k²`. -/
def Cc2 (x : ℝ) : ℝ := ∑' k : ℕ, Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2

lemma summable_inv_sq1 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
  exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)

lemma abs_trig_div_le {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) (k : ℕ) (x : ℝ) :
    ‖f (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2‖ ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
  exact div_le_div_of_nonneg_right (hf _) (by positivity)

lemma summable_sin_term (x : ℝ) :
    Summable fun k : ℕ ↦ Real.sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2 :=
  summable_inv_sq1.of_norm_bounded (abs_trig_div_le Real.abs_sin_le_one · x)

lemma summable_cos_term (x : ℝ) :
    Summable fun k : ℕ ↦ Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2 :=
  summable_inv_sq1.of_norm_bounded (abs_trig_div_le Real.abs_cos_le_one · x)

lemma continuous_Cl2 : Continuous Cl2 :=
  continuous_tsum (fun k ↦ by fun_prop) summable_inv_sq1
    (fun k x ↦ abs_trig_div_le Real.abs_sin_le_one k x)

lemma continuous_Cc2 : Continuous Cc2 :=
  continuous_tsum (fun k ↦ by fun_prop) summable_inv_sq1
    (fun k x ↦ abs_trig_div_le Real.abs_cos_le_one k x)

lemma Li2_exp (x : ℝ) : V210.Li2 (cexp (x * I)) = Cc2 x + Cl2 x * I := by
  have h : HasSum (fun k : ℕ ↦ cexp (x * I) ^ (k + 1) / ((k : ℂ) + 1) ^ 2) (Cc2 x + Cl2 x * I) := by
    rw [Complex.hasSum_iff]
    have hre : ∀ k : ℕ, (cexp (x * I) ^ (k + 1) / ((k : ℂ) + 1) ^ 2).re =
        Real.cos (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2 ∧
        (cexp (x * I) ^ (k + 1) / ((k : ℂ) + 1) ^ 2).im =
        Real.sin (((k : ℝ) + 1) * x) / ((k : ℝ) + 1) ^ 2 := by
      intro k
      rw [← Complex.exp_nat_mul,
        show ((k + 1 : ℕ) : ℂ) * (x * I) = ((((k : ℝ) + 1) * x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        show ((k : ℂ) + 1) ^ 2 = ((((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) by push_cast; ring]
      generalize Real.cos (((k : ℝ) + 1) * x) = c
      generalize Real.sin (((k : ℝ) + 1) * x) = d
      generalize (((k : ℝ) + 1) ^ 2) = q
      constructor
      · simp [Complex.div_re]; field_simp
      · simp [Complex.div_im]; field_simp
    refine ⟨?_, ?_⟩
    · simp only [(hre _).1, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
      simpa [Cc2] using (summable_cos_term x).hasSum
    · simp only [(hre _).2, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im]
      simpa [Cl2] using (summable_sin_term x).hasSum
  exact h.tsum_eq

lemma bernoulli2_eval (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_two]
  ring

/-- `Σ_{k≥1} cos(kx)/k² = π²/6 − x(2π − x)/4` for `0 ≤ x ≤ 2π`. -/
theorem Cc2_eq {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2 * π) : Cc2 x = π ^ 2 / 6 - x * (2 * π - x) / 4 := by
  have hx : x / (2 * π) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; exact h2⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  rw [bernoulli2_eval] at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_pow two_ne_zero,
    div_zero, zero_mul, sub_zero] at h
  rw [Cc2]
  convert h.tsum_eq using 1
  · refine tsum_congr fun k ↦ ?_
    push_cast
    rw [show 2 * π * ((k : ℝ) + 1) * (x / (2 * π)) = ((k : ℝ) + 1) * x by field_simp]
    ring
  · simp [Nat.factorial]; field_simp; ring

lemma norm_one_sub_exp (x : ℝ) : ‖1 - cexp (x * I)‖ = 2 * |Real.sin (x / 2)| := by
  have h := norm_one_sub_sq 1 (x / 2)
  rw [Complex.ofReal_one, one_mul, show (2 * (x / 2) : ℝ) = x by ring] at h
  refine le_antisymm ?_ ?_ <;> refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  · rw [h, mul_pow, sq_abs]; norm_num
  · rw [h, mul_pow, sq_abs]; norm_num

lemma exp_ne_one {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) : cexp (x * I) ≠ 1 := by
  intro h
  have := norm_one_sub_exp x
  rw [h, sub_self, norm_zero] at this
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [abs_of_pos hs] at this; linarith

lemma Cl2_eq_im {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) : Cl2 x = (Li2c (cexp (x * I))).im := by
  rw [Li2c_eq_Li2 (by rw [Complex.norm_exp_ofReal_mul_I]) (exp_ne_one h0 h2), Li2_exp]
  simp

/-- `Cl₂′(x) = −log(2 sin(x/2))` on `(0, 2π)`. -/
theorem hasDerivAt_Cl2 {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) :
    HasDerivAt Cl2 (-Real.log (2 * Real.sin (x / 2))) x := by
  set e := cexp (x * I)
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  have heU : e ∈ Uslit :=
    mem_Ud_of_norm_le (by rw [Complex.norm_exp_ofReal_mul_I]) (exp_ne_one h0 h2)
  have hin : HasDerivAt (fun w : ℂ ↦ cexp (w * I)) (cexp (x * I) * I) (x : ℂ) :=
    ((hasDerivAt_id (x : ℂ)).mul_const I).cexp.congr_deriv (by simp)
  have hc := ((hasDerivAt_Li2c heU).comp (x : ℂ) hin).comp_ofReal
  have him := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x hc
  have hev : (fun y ↦ Cl2 y) =ᶠ[𝓝 x] (Complex.imCLM ∘ fun y : ℝ ↦ Li2c (cexp (y * I))) := by
    filter_upwards [Ioo_mem_nhds h0 h2] with y hy
    exact Cl2_eq_im hy.1 hy.2
  refine (him.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Complex.imCLM_apply]
  rw [fL_eq he0, show -Complex.log (1 - e) / e * (e * I) = -Complex.log (1 - e) * I by
    field_simp]
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  simp only [neg_mul, neg_im, mul_im, I_re, mul_zero, I_im, mul_one, Complex.log_re]
  rw [norm_one_sub_exp, abs_of_pos hs, add_zero]

lemma Cl2_neg (x : ℝ) : Cl2 (-x) = -Cl2 x := by
  simp only [Cl2, mul_neg, Real.sin_neg, neg_div, tsum_neg]

lemma Cl2_periodic : Function.Periodic Cl2 (2 * π) := fun x ↦ by
  refine tsum_congr fun k ↦ ?_
  rw [show ((k : ℝ) + 1) * (x + 2 * π) = ((k : ℝ) + 1) * x + ((k + 1 : ℕ) : ℤ) * (2 * π) by
    push_cast; ring, Real.sin_add_int_mul_two_pi]

lemma Cl2_zero : Cl2 0 = 0 := by simp [Cl2]

lemma Cl2_pi : Cl2 π = 0 := by
  rw [Cl2]
  have : ∀ k : ℕ, Real.sin (((k : ℝ) + 1) * π) = 0 := fun k ↦ by
    rw [show ((k : ℝ) + 1) * π = ((k + 1 : ℕ) : ℤ) * π by push_cast; ring]
    exact Real.sin_int_mul_pi _
  simp [this]

lemma Cc2_neg (x : ℝ) : Cc2 (-x) = Cc2 x := by
  simp only [Cc2, mul_neg, Real.cos_neg]

lemma Cc2_le (x : ℝ) : Cc2 x ≤ π ^ 2 / 6 := by
  have h : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := hasSum_zeta_two
    rw [← hasSum_nat_add_iff' 1] at this
    simpa using this
  rw [← h.tsum_eq]
  exact (summable_cos_term x).tsum_le_tsum (fun k ↦
    div_le_div_of_nonneg_right (Real.cos_le_one _) (by positivity)) h.summable

/-! ### Bounds for `Cl₂` -/

lemma two_sin_half_pos {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) : 0 < 2 * Real.sin (x / 2) := by
  have := Real.sin_pos_of_pos_of_lt_pi (x := x / 2) (by linarith) (by linarith); linarith

lemma two_sin_half_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 3) : 2 * Real.sin (x / 2) ≤ 1 := by
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := x / 2) (y := π / 6)
    (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.sin_pi_div_six] at this; linarith

lemma one_le_two_sin_half {x : ℝ} (h1 : π / 3 ≤ x) (h2 : x ≤ π) : 1 ≤ 2 * Real.sin (x / 2) := by
  have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π / 6) (y := x / 2)
    (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.sin_pi_div_six] at this; linarith

lemma Cl2_monotoneOn : MonotoneOn Cl2 (Icc 0 (π / 3)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_Cl2.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Icc] at hx
  · exact (hasDerivAt_Cl2 hx.1 (by linarith [hx.2, Real.pi_pos])).differentiableAt
      |>.differentiableWithinAt
  · rw [(hasDerivAt_Cl2 hx.1 (by linarith [hx.2, Real.pi_pos])).deriv, neg_nonneg]
    exact Real.log_nonpos (two_sin_half_pos hx.1 (by linarith [hx.2, Real.pi_pos])).le
      (two_sin_half_le_one hx.1.le hx.2.le)

lemma Cl2_antitoneOn : AntitoneOn Cl2 (Icc (π / 3) π) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_Cl2.continuousOn
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) <;> rw [interior_Icc] at hx
  · exact (hasDerivAt_Cl2 (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos]))
      |>.differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_Cl2 (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_pos])).deriv,
      neg_nonpos]
    exact Real.log_nonneg (one_le_two_sin_half hx.1.le hx.2.le)

lemma Cl2_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π) : 0 ≤ Cl2 x ∧ Cl2 x ≤ Cl2 (π / 3) := by
  have hp := Real.pi_pos
  rcases le_total x (π / 3) with h | h
  · exact ⟨Cl2_zero ▸ Cl2_monotoneOn ⟨le_rfl, by linarith⟩ ⟨h0, h⟩ h0,
      Cl2_monotoneOn ⟨h0, h⟩ ⟨by linarith, le_rfl⟩ h⟩
  · exact ⟨Cl2_pi ▸ Cl2_antitoneOn ⟨h, h1⟩ ⟨by linarith, le_rfl⟩ h1,
      Cl2_antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, h1⟩ h⟩

lemma abs_Cl2_le (x : ℝ) : |Cl2 x| ≤ Cl2 (π / 3) := by
  have hp := Real.pi_pos
  set y := toIcoMod Real.two_pi_pos (-π) x
  have hy : y ∈ Ico (-π) (-π + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hxy : Cl2 x = Cl2 y := by
    rw [show y = x - toIcoDiv Real.two_pi_pos (-π) x • (2 * π) from rfl,
      Cl2_periodic.sub_zsmul_eq]
  rw [hxy]
  rcases le_total 0 y with h | h
  · obtain ⟨a, b⟩ := Cl2_Icc h (by linarith [hy.2])
    rw [abs_of_nonneg a]; exact b
  · obtain ⟨a, b⟩ := Cl2_Icc (x := -y) (by linarith) (by linarith [hy.1])
    rw [Cl2_neg] at a b
    rw [abs_of_nonpos (by linarith)]; linarith

lemma two_sin_half_bounds {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π) :
    2 * y / π ≤ 2 * Real.sin (y / 2) ∧ 2 * Real.sin (y / 2) ≤ y := by
  have hp := Real.pi_pos
  refine ⟨?_, ?_⟩
  · have := Real.mul_le_sin (x := y / 2) (by linarith) (by linarith)
    have e : 2 / π * (y / 2) = y / π := by field_simp
    rw [e] at this
    have e2 : 2 * y / π = 2 * (y / π) := by ring
    linarith
  · have := Real.sin_le (x := y / 2) (by linarith); linarith

lemma tendsto_mul_log_sin :
    ContinuousWithinAt (fun y ↦ y * Real.log (2 * Real.sin (y / 2))) (Icc 0 (π / 3)) 0 := by
  have hp := Real.pi_pos
  have hlow : ContinuousWithinAt (fun y ↦ y * Real.log y + y * Real.log (2 / π))
      (Icc 0 (π / 3)) 0 := (Real.continuous_mul_log.add (by fun_prop)).continuousWithinAt
  have hup : ContinuousWithinAt (fun y ↦ y * Real.log y) (Icc 0 (π / 3)) 0 :=
    Real.continuous_mul_log.continuousWithinAt
  rw [ContinuousWithinAt] at hlow hup ⊢
  simp only [zero_mul, Real.log_zero, mul_zero, add_zero] at hlow hup ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with y hy
  · rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp
    · obtain ⟨a, -⟩ := two_sin_half_bounds h (by linarith [hy.2])
      have := Real.log_le_log (by positivity) a
      rw [show 2 * y / π = y * (2 / π) by ring, Real.log_mul h.ne' (by positivity)] at this
      nlinarith
  · rcases eq_or_lt_of_le hy.1 with h | h
    · subst h; simp
    · obtain ⟨a, b⟩ := two_sin_half_bounds h (by linarith [hy.2])
      have := Real.log_le_log (lt_of_lt_of_le (by positivity) a) b
      nlinarith

/-- `y − y·log(2 sin(y/2)) − Cl₂(y)`. -/
def hCl (y : ℝ) : ℝ := y - y * Real.log (2 * Real.sin (y / 2)) - Cl2 y

lemma hasDerivAt_two_sin_half (x : ℝ) :
    HasDerivAt (fun y ↦ 2 * Real.sin (y / 2)) (Real.cos (x / 2)) x := by
  have := ((hasDerivAt_id x).div_const 2).sin.const_mul 2
  refine this.congr_deriv ?_; simp only [id]; ring

lemma hasDerivAt_hCl {x : ℝ} (h0 : 0 < x) (h2 : x < 2 * π) :
    HasDerivAt hCl (1 - x * (Real.cos (x / 2) / (2 * Real.sin (x / 2)))) x := by
  have hs := two_sin_half_pos h0 h2
  have h1 := (hasDerivAt_two_sin_half x).log hs.ne'
  have h3 := ((hasDerivAt_id x).sub ((hasDerivAt_id x).mul h1)).sub (hasDerivAt_Cl2 h0 h2)
  refine h3.congr_deriv ?_
  simp only [id]; ring

/-- `Cl₂(y) ≤ y(1 − log(2 sin(y/2)))` for `0 < y ≤ π/3`. -/
lemma Cl2_le_small {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π / 3) :
    Cl2 y ≤ y * (1 - Real.log (2 * Real.sin (y / 2))) := by
  have hp := Real.pi_pos
  have hmono : MonotoneOn hCl (Icc 0 (π / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with hx0 | hx0
      · subst hx0
        exact (continuousWithinAt_id.sub tendsto_mul_log_sin).sub
          continuous_Cl2.continuousWithinAt
      · exact (hasDerivAt_hCl hx0 (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_hCl hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_hCl hx.1 (by linarith [hx.2])).deriv]
      have hs := two_sin_half_pos hx.1 (by linarith [hx.2])
      have hu : x / 2 * Real.cos (x / 2) ≤ Real.sin (x / 2) := by
        have hc : 0 < Real.cos (x / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have ht := Real.lt_tan (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht
        linarith
      have : x * (Real.cos (x / 2) / (2 * Real.sin (x / 2))) ≤ 1 := by
        rw [mul_div_assoc', div_le_one hs]; linarith
      linarith
  have := hmono ⟨le_rfl, by linarith⟩ ⟨h0.le, h1⟩ h0.le
  simp only [hCl, zero_mul, Cl2_zero, sub_zero] at this
  linarith

end MockTheta.V189

namespace MockTheta.V210

/-! ### `V = Cl₂(π/3)` and the bounds `1 ≤ V ≤ 1.025` -/

/-- The terms `sin(kπ/3)/k²`, `k ≥ 1`. -/
def clT (k : ℕ) : ℝ := Real.sin (((k : ℝ) + 1) * π / 3) / ((k : ℝ) + 1) ^ 2

/-- `V = Cl₂(π/3) = Σ_{k≥1} sin(kπ/3)/k²`. -/
def Vcl : ℝ := ∑' k : ℕ, clT k

lemma summable_clT : Summable clT := by
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) ?_ fun k ↦ ?_
  · exact_mod_cast (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · rw [clT, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ 2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- `g(m) = 1/(6m+1)² + 1/(6m+2)² − 1/(6m+4)² − 1/(6m+5)²`. -/
def gB (m : ℕ) : ℝ := 1 / (6 * (m : ℝ) + 1) ^ 2 + 1 / (6 * (m : ℝ) + 2) ^ 2 -
  1 / (6 * (m : ℝ) + 4) ^ 2 - 1 / (6 * (m : ℝ) + 5) ^ 2

lemma clT_block (m : ℕ) : ∑ r ∈ Finset.range 6, clT (6 * m + r) = √3 / 2 * gB m := by
  have hs : ∀ r : ℕ, Real.sin ((((6 * m + r : ℕ) : ℝ) + 1) * π / 3) =
      Real.sin (((r : ℝ) + 1) * π / 3) := fun r ↦ by
    rw [show (((6 * m + r : ℕ) : ℝ) + 1) * π / 3 = ((r : ℝ) + 1) * π / 3 + m * (2 * π) by
      push_cast; ring, Real.sin_add_nat_mul_two_pi]
  simp only [clT, hs, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h1 : Real.sin (((0 : ℕ) + 1 : ℝ) * π / 3) = √3 / 2 := by
    rw [show (((0 : ℕ) : ℝ) + 1) * π / 3 = π / 3 by push_cast; ring, Real.sin_pi_div_three]
  have h2 : Real.sin ((((1 : ℕ) : ℝ) + 1) * π / 3) = √3 / 2 := by
    rw [show (((1 : ℕ) : ℝ) + 1) * π / 3 = π - π / 3 by push_cast; ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h3 : Real.sin ((((2 : ℕ) : ℝ) + 1) * π / 3) = 0 := by
    rw [show (((2 : ℕ) : ℝ) + 1) * π / 3 = π by push_cast; ring, Real.sin_pi]
  have h4 : Real.sin ((((3 : ℕ) : ℝ) + 1) * π / 3) = -(√3 / 2) := by
    rw [show (((3 : ℕ) : ℝ) + 1) * π / 3 = π / 3 + π by push_cast; ring, Real.sin_add_pi,
      Real.sin_pi_div_three]
  have h5 : Real.sin ((((4 : ℕ) : ℝ) + 1) * π / 3) = -(√3 / 2) := by
    rw [show (((4 : ℕ) : ℝ) + 1) * π / 3 = 2 * π - π / 3 by push_cast; ring, Real.sin_two_pi_sub,
      Real.sin_pi_div_three]
  have h6 : Real.sin ((((5 : ℕ) : ℝ) + 1) * π / 3) = 0 := by
    rw [show (((5 : ℕ) : ℝ) + 1) * π / 3 = 2 * π by push_cast; ring, Real.sin_two_pi]
  rw [h1, h2, h3, h4, h5, h6, gB]
  push_cast
  ring

lemma gB_nonneg (m : ℕ) : 0 ≤ gB m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have a : 1 / (6 * (m : ℝ) + 4) ^ 2 ≤ 1 / (6 * (m : ℝ) + 1) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have b : 1 / (6 * (m : ℝ) + 5) ^ 2 ≤ 1 / (6 * (m : ℝ) + 2) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [gB]; linarith

lemma diff_sq_le {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (k : ℝ) (hk : 0 ≤ k) :
    1 / (x + a) ^ 2 - 1 / (x + a + k) ^ 2 ≤ k * (2 * (x + a) + k) / x ^ 4 := by
  have h1 : 1 / (x + a) ^ 2 - 1 / (x + a + k) ^ 2 =
      k * (2 * (x + a) + k) / ((x + a) ^ 2 * (x + a + k) ^ 2) := by
    field_simp; ring
  rw [h1]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h2 : x ^ 2 ≤ (x + a) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  have h3 : x ^ 2 ≤ (x + a + k) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
  calc x ^ 4 = x ^ 2 * x ^ 2 := by ring
    _ ≤ (x + a) ^ 2 * (x + a + k) ^ 2 := mul_le_mul h2 h3 (by positivity) (by positivity)

lemma gB_le {m : ℕ} (hm : 1 ≤ m) : gB m ≤ 1 / (12 * (m : ℝ) ^ 3) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set x := 6 * (m : ℝ)
  have hx : 0 < x := by positivity
  have e1 := diff_sq_le hx (a := 1) (by norm_num) 3 (by norm_num)
  have e2 := diff_sq_le hx (a := 2) (by norm_num) 3 (by norm_num)
  have hg : gB m = (1 / (x + 1) ^ 2 - 1 / (x + 1 + 3) ^ 2) + (1 / (x + 2) ^ 2 -
      1 / (x + 2 + 3) ^ 2) := by
    rw [gB]; simp only [x]; ring_nf
  rw [hg]
  have hsum : 3 * (2 * (x + 1) + 3) / x ^ 4 + 3 * (2 * (x + 2) + 3) / x ^ 4 ≤
      1 / (12 * (m : ℝ) ^ 3) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [x]
    nlinarith [pow_pos (show (0 : ℝ) < m by linarith) 3, pow_pos (show (0 : ℝ) < m by linarith) 4]
  linarith

lemma Vcl_tendsto : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range M, √3 / 2 * gB m) atTop (𝓝 Vcl) := by
  have h := summable_clT.hasSum.tendsto_sum_nat
  have h6 : Tendsto (fun M : ℕ ↦ 6 * M) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  refine (h.comp h6).congr fun M ↦ ?_
  simp only [Function.comp_apply]
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 6 * (M + 1) = 6 * M + 6 by ring, Finset.sum_range_add, ih, Finset.sum_range_succ _ M,
      clT_block]

lemma Vcl_ge : 1 ≤ Vcl := by
  refine ge_of_tendsto Vcl_tendsto (eventually_atTop.2 ⟨2, fun M hM ↦ ?_⟩)
  have h2 : ∑ m ∈ Finset.range 2, √3 / 2 * gB m ≤ ∑ m ∈ Finset.range M, √3 / 2 * gB m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hM) fun m _ _ ↦
      mul_nonneg (by positivity) (gB_nonneg m)
  refine le_trans ?_ h2
  have hs3 : (1.732 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, gB]
  norm_num
  nlinarith

lemma Vcl_le : Vcl ≤ 1.025 := by
  have hq : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 3), gB m ≤
      gB 0 + gB 1 + gB 2 + 1 / 72 - 1 / (36 * ((k : ℝ) + 2)) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ]; norm_num
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by ring, Finset.sum_range_succ]
      have hg := gB_le (m := k + 3) (by omega)
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have ht : 1 / (12 * (((k + 3 : ℕ) : ℝ)) ^ 3) ≤
          1 / (36 * ((k : ℝ) + 2)) - 1 / (36 * (((k + 1 : ℕ) : ℝ) + 2)) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [pow_pos (show (0 : ℝ) < k + 3 by linarith) 2]
      linarith
  refine le_of_tendsto Vcl_tendsto (eventually_atTop.2 ⟨3, fun M hM ↦ ?_⟩)
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 3 := ⟨M - 3, by omega⟩
  rw [← Finset.mul_sum]
  have h := hq k
  have hk : 0 ≤ 1 / (36 * ((k : ℝ) + 2)) := by positivity
  have hs3 : √3 ≤ 1.73206 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hval : gB 0 + gB 1 + gB 2 + 1 / 72 ≤ 1.18282 := by simp only [gB]; norm_num
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (k + 3), gB m :=
    Finset.sum_nonneg fun m _ ↦ gB_nonneg m
  calc √3 / 2 * ∑ m ∈ Finset.range (k + 3), gB m ≤ 1.73206 / 2 * 1.18282 := by
        gcongr; linarith
    _ ≤ 1.025 := by norm_num

lemma gB_le_tele {m : ℕ} (hm : 1 ≤ m) :
    gB m ≤ 1 / (36 * (m : ℝ) ^ 2) - 1 / (36 * ((m : ℝ) + 1) ^ 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [gB, sub_nonneg.symm, show (((j + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 by push_cast; ring]
  have key : 0 ≤ (16 * (69984 * (j : ℝ) ^ 7 + 734832 * j ^ 6 + 3286332 * j ^ 5 + 8113770 * j ^ 4 +
      11942784 * j ^ 3 + 10479294 * j ^ 2 + 5075300 * j + 1046604)) /
      (36 * ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2) ^ 2 * (6 * ((j : ℝ) + 1) + 1) ^ 2 *
        (6 * ((j : ℝ) + 1) + 2) ^ 2 * (6 * ((j : ℝ) + 1) + 4) ^ 2 *
        (6 * ((j : ℝ) + 1) + 5) ^ 2) := by positivity
  convert key using 1
  field_simp
  ring

/-- The sharper bound `V ≤ 1.01496` (`V = 1.014942…`). -/
lemma Vcl_le' : Vcl ≤ 1.01496 := by
  have hq : ∀ k : ℕ, ∑ m ∈ Finset.range (k + 4), gB m ≤
      gB 0 + gB 1 + gB 2 + gB 3 + 1 / (36 * 4 ^ 2) - 1 / (36 * ((k : ℝ) + 4) ^ 2) := by
    intro k
    induction k with
    | zero => simp [Finset.sum_range_succ]
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by ring, Finset.sum_range_succ]
      have hg := gB_le_tele (m := k + 4) (by omega)
      push_cast at hg ⊢
      rw [show (k : ℝ) + 1 + 4 = k + 4 + 1 by ring]
      linarith
  refine le_of_tendsto Vcl_tendsto (eventually_atTop.2 ⟨4, fun M hM ↦ ?_⟩)
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 4 := ⟨M - 4, by omega⟩
  rw [← Finset.mul_sum]
  have h := hq k
  have hk : 0 ≤ 1 / (36 * ((k : ℝ) + 4) ^ 2) := by positivity
  have hs3 : √3 ≤ 1.7320509 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hval : gB 0 + gB 1 + gB 2 + gB 3 + 1 / (36 * 4 ^ 2) ≤ 1.171972 := by
    simp only [gB]; norm_num
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (k + 4), gB m :=
    Finset.sum_nonneg fun m _ ↦ gB_nonneg m
  calc √3 / 2 * ∑ m ∈ Finset.range (k + 4), gB m ≤ 1.7320509 / 2 * 1.171972 := by
        gcongr; linarith
    _ ≤ 1.01496 := by norm_num

/-- `V = Cl₂(π/3)`. -/
lemma Vcl_eq : Vcl = V189.Cl2 (π / 3) := by
  refine tsum_congr fun k ↦ ?_
  simp only [clT]; ring_nf

end MockTheta.V210
