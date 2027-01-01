module

public import QSeries.Analytic.ParamHolo
public import QSeries.Analytic.PrincipalSqrt
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-!
# Eichler integrals and period integrals of a theta vector of weight 3/2

Let `h : ℂ → ℂᵈ` be holomorphic on the upper half-plane `ℍ`, `ρ` a `d × d` matrix with `ρ² = 1`,
and suppose

* (a) `h(−1/w) = −(−iw)^{3/2}·ρ·h(w)` for `w ∈ ℍ`;
* (b) `|h(w)| ≤ C·e^{−δ·Im w}` for `Im w ≥ 1`, with some `δ > 0`.

For a constant `k` and principal roots put (all paths parametrised explicitly)

* `eichlerQ h k a u = k·∫_{a}^{a+i∞} h(w)(w + u)^{−1/2} dw` (vertical path from `a ∈ ℍ`),
* `eichlerN h k u ω = k·∫₀^{ω∞} h(w)(w + u)^{−1/2} dw` along the ray `ω·[0, ∞)`,
* `G(u) = eichlerQ h k (−u) u` for `Im u < 0`, `R(u) = eichlerQ h k (−ū) u` for `Im u > 0`,
* `c(u) = e^{πi/4}·u^{−1/2}`.

Results:

* `cone_bound`: in every cone `Im w ≥ σ|w|` (`0 < σ ≤ 1`), `|h(w)| ≤ M·e^{−ε|w|}` (from (a), (b)
  and continuity);
* `eichler_below`: for `Im u < 0`, `G(u) = c(u)·ρ·G(−1/u) + N(u)` with `N(u)` along the ray
  through `−u`; `eichler_below_unique`: for `ρ² = 1`, `G` is the only function on the lower
  half-plane with this law; `eichler_unique`: for `ρ² = 1` a solution of the homogeneous law
  (the case `k = 0`) vanishes; `eichlerC_mul_neg_inv`: `c(u)·c(−1/u) = −1` below the axis;
* `eichler_above_gen`: for `a, u ∈ ℍ`, `Q(a, u) = c(u)·ρ·Q(−1/a, −1/u) + N(u)` with `N(u)` along
  the imaginary axis; `eichler_above`: `R(u) = c(u)·ρ·R(−1/u) + N(u)`; `eichler_above_sub`: any
  other solution differs from `R` by a solution of the homogeneous law;
* `hasDerivAt_eichlerQ`: `∂_a eichlerQ h k a u = −k·(a + u)^{−1/2}·h(a)`;
  `hasDerivAt_eichlerQ_conj`: at `a = −ū` this is `−k·(2i·Im u)^{−1/2}·h(−ū)` (so
  `∂R/∂ū = k·(2i·Im u)^{−1/2}·h(−ū)`).

The proofs: at `u = −iy` (resp. at `a = iy`) all paths lie on the imaginary axis, and the
statement is the substitution `v = y/(1 + ys)` together with (a); the general case follows by the
identity theorem, the parametric integrals being holomorphic (`QSeries.Analytic.ParamHolo`, with
the bound `cone_bound`).
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric ComplexConjugate
open scoped Real

noncomputable section

namespace QSeries.Modular

section Bounds

variable {d : ℕ}

/-- A matrix acts boundedly on `ℂᵈ`. -/
theorem exists_mulVec_bound (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v, ‖ρ.mulVec v‖ ≤ K * ‖v‖ := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' ρ)
  exact ⟨‖L‖, norm_nonneg _, fun v ↦ by simpa [L] using L.le_opNorm v⟩

theorem norm_cpow_three_halves (z : ℂ) : ‖z ^ ((3 : ℂ) / 2)‖ = ‖z‖ ^ (3 / 2 : ℝ) := by
  rw [show (3 : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]

/-- `x^{3/2}·e^{−cx} ≤ 2/c²` for `x ≥ 1`. -/
theorem rpow_mul_exp_le {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) :
    x ^ (3 / 2 : ℝ) * Real.exp (-(c * x)) ≤ 2 / c ^ 2 := by
  have h1 : x ^ (3 / 2 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  rw [Real.rpow_two] at h1
  have hcx : 0 ≤ c * x := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hcx
  have e : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(c * x))
  have h3 : Real.exp (-(c * x)) * ((c * x) ^ 2 / 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hq hpos.le
    rw [e] at this
    nlinarith [mul_nonneg hpos.le hcx]
  have h4 : x ^ 2 * Real.exp (-(c * x)) ≤ 2 / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc x ^ (3 / 2 : ℝ) * Real.exp (-(c * x)) ≤ x ^ 2 * Real.exp (-(c * x)) :=
        mul_le_mul_of_nonneg_right h1 hpos.le
    _ ≤ _ := h4

/-- **The cone bound.** Under (a), (b) and continuity on `ℍ`: for `0 < σ ≤ 1` there are
`M ≥ 0`, `ε > 0` with `|h(w)| ≤ M·e^{−ε|w|}` whenever `Im w > 0` and `σ|w| ≤ Im w`. -/
theorem cone_bound {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hh : ContinuousOn h {w | 0 < w.im})
    (ha : ∀ w : ℂ, 0 < w.im → h (-1 / w) = -((-I * w) ^ ((3 : ℂ) / 2) • ρ.mulVec (h w)))
    (hb : ∃ C δ : ℝ, 0 < δ ∧ ∀ w : ℂ, 1 ≤ w.im → ‖h w‖ ≤ C * Real.exp (-δ * w.im))
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) :
    ∃ M ε : ℝ, 0 ≤ M ∧ 0 < ε ∧ ∀ w : ℂ, 0 < w.im → σ * ‖w‖ ≤ w.im →
      ‖h w‖ ≤ M * Real.exp (-ε * ‖w‖) := by
  obtain ⟨C, δ, hδ, hC⟩ := hb
  obtain ⟨K, hK0, hK⟩ := exists_mulVec_bound ρ
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  have hCb : ∀ w : ℂ, 1 ≤ w.im → ‖h w‖ ≤ C' * Real.exp (-δ * w.im) := fun w hw ↦
    (hC w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  set Kc : Set ℂ := {w : ℂ | σ ≤ ‖w‖ ∧ ‖w‖ ≤ 1 / σ ∧ σ * ‖w‖ ≤ w.im} with hKc_def
  have hKc : IsCompact Kc := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le (continuous_const.mul continuous_norm) continuous_im))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / σ)).subset fun w hw ↦ ?_
      simpa using hw.2.1
  have hKcH : Kc ⊆ {w | 0 < w.im} := fun w hw ↦ by
    have : 0 < σ * ‖w‖ := mul_pos hσ (lt_of_lt_of_le hσ hw.1)
    exact lt_of_lt_of_le this hw.2.2
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn (hh.mono hKcH)
  set ε := δ * σ with hε
  have hε0 : 0 < ε := mul_pos hδ hσ
  set B := max (max B₂ 0) (K * C' * (2 / ε ^ 2)) with hB
  have hB0 : 0 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨max C' (B * Real.exp (ε / σ)), ε, le_max_of_le_left hC'0, hε0, fun w hw hcone ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hw; exact lt_irrefl _ hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rcases le_or_gt (1 / σ) ‖w‖ with hA | hA
  · have h1 : 1 ≤ w.im := by
      have : σ * (1 / σ) ≤ σ * ‖w‖ := mul_le_mul_of_nonneg_left hA hσ.le
      rw [mul_one_div_cancel hσ.ne'] at this
      linarith
    have h2 : Real.exp (-δ * w.im) ≤ Real.exp (-ε * ‖w‖) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hcone hδ.le
      rw [hε]; nlinarith
    calc ‖h w‖ ≤ C' * Real.exp (-δ * w.im) := hCb w h1
      _ ≤ C' * Real.exp (-ε * ‖w‖) := mul_le_mul_of_nonneg_left h2 hC'0
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hwB : ‖h w‖ ≤ B := by
      rcases le_or_gt σ ‖w‖ with hC2 | hB'
      · exact (hB₂ w ⟨hC2, hA.le, hcone⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
      · set w' := -1 / w with hw'
        have hw'w : -1 / w' = w := by rw [hw']; field_simp
        have hnw' : ‖w'‖ = 1 / ‖w‖ := by rw [hw', norm_div, norm_neg, norm_one]
        have him' : w'.im = w.im / ‖w‖ ^ 2 := by
          rw [hw', div_eq_mul_inv, neg_one_mul, neg_im, inv_im, Complex.normSq_eq_norm_sq]
          ring
        have hx1 : 1 ≤ ‖w'‖ := by
          rw [hnw', le_div_iff₀ hn]; linarith
        have himx : σ * ‖w'‖ ≤ w'.im := by
          rw [him', hnw', le_div_iff₀ (by positivity)]
          have : σ * (1 / ‖w‖) * ‖w‖ ^ 2 = σ * ‖w‖ := by field_simp
          rw [this]; exact hcone
        have himw' : 1 ≤ w'.im := by
          have : 1 ≤ σ * ‖w'‖ := by rw [hnw', mul_one_div, le_div_iff₀ hn]; linarith
          linarith
        have hpos' : 0 < w'.im := by linarith
        have e := ha w' hpos'
        rw [hw'w] at e
        rw [e, norm_neg, norm_smul, norm_cpow_three_halves, norm_mul, norm_neg, norm_I, one_mul]
        have h3 : ‖h w'‖ ≤ C' * Real.exp (-(ε * ‖w'‖)) := by
          refine (hCb w' himw').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'0)
          have := mul_le_mul_of_nonneg_left himx hδ.le
          rw [hε]; nlinarith
        have h4 := rpow_mul_exp_le hε0 hx1
        calc ‖w'‖ ^ (3 / 2 : ℝ) * ‖ρ.mulVec (h w')‖
            ≤ ‖w'‖ ^ (3 / 2 : ℝ) * (K * (C' * Real.exp (-(ε * ‖w'‖)))) := by
              refine mul_le_mul_of_nonneg_left ((hK _).trans ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left h3 hK0
          _ = K * C' * (‖w'‖ ^ (3 / 2 : ℝ) * Real.exp (-(ε * ‖w'‖))) := by ring
          _ ≤ K * C' * (2 / ε ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ B := le_max_right _ _
    have h5 : 1 ≤ Real.exp (ε / σ) * Real.exp (-ε * ‖w‖) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : ε * ‖w‖ ≤ ε * (1 / σ) := mul_le_mul_of_nonneg_left hA.le hε0.le
      have e2 : ε * (1 / σ) = ε / σ := by ring
      linarith
    calc ‖h w‖ ≤ B := hwB
      _ ≤ B * (Real.exp (ε / σ) * Real.exp (-ε * ‖w‖)) := le_mul_of_one_le_right hB0 h5
      _ = B * Real.exp (ε / σ) * Real.exp (-ε * ‖w‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end Bounds

/-! ## Integrability on the half-line -/

theorem integrableOn_rpow_exp_Ioi {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * s)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := ε)
    (by norm_num) one_pos hε
  simpa [Real.rpow_one] using this

theorem intervalIntegrable_abs_sub_rpow :
    IntervalIntegrable (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ))) volume 0 2 := by
  have hr : (-1 : ℝ) < -(1 / 2) := by norm_num
  have k1 : IntervalIntegrable (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ))) volume 1 2 := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' hr (a := 1 - 1)
      (b := 2 - 1)).comp_sub_right 1
    simp only [sub_add_cancel] at h0
    refine h0.congr fun t ht ↦ ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
  have k2 : IntervalIntegrable (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' hr (a := 1 - 0)
      (b := 1 - 1)).comp_sub_left 1
    simp only [sub_sub_cancel] at h0
    refine h0.congr fun t ht ↦ ?_
    rw [uIoc_of_le (by norm_num)] at ht
    rw [abs_of_nonneg (by linarith [ht.2])]
  exact k2.trans k1

theorem integrableOn_abs_sub_rpow_exp {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * t)) (Ioi 0) := by
  have hm : Measurable (fun t : ℝ ↦ |1 - t| ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * t)) := by
    fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 2 by norm_num)]
  refine IntegrableOn.union ?_ ?_
  · have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0 : ℝ) ≤ 2 by norm_num)).1
      intervalIntegrable_abs_sub_rpow
    refine h1.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : Real.exp (-ε * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h0 : 0 ≤ |1 - t| ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith
  · refine (exp_neg_integrableOn_Ioi 2 hε).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : 1 ≤ |1 - t| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [show (2 : ℝ) < t from ht])]
      linarith [show (2 : ℝ) < t from ht]
    have h2 : |1 - t| ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have := Real.exp_pos (-ε * t)
    nlinarith

/-- A point with `Im w ≥ m > 0` and `|Re w| ≤ R` lies in the cone `Im w ≥ (m/(R + m))·|w|`. -/
theorem cone_of_box {w : ℂ} {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) (h1 : m ≤ w.im)
    (h2 : |w.re| ≤ R) : m / (R + m) * ‖w‖ ≤ w.im := by
  have hn := Complex.norm_le_abs_re_add_abs_im w
  rw [abs_of_pos (lt_of_lt_of_le hm h1)] at hn
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem cone_param_le {m R : ℝ} (hm : 0 < m) (hR : 0 ≤ R) : m / (R + m) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith

/-! ## Holomorphy of vector-valued parametric integrals -/

/-- A set integral over `S ⊆ ℝ` of `ℂᵈ`-valued holomorphic functions with a locally uniform
integrable bound is holomorphic. -/
theorem differentiableOn_setIntegral_pi {d : ℕ} {F : ℂ → ℝ → Fin d → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {S : Set ℝ} (hS : MeasurableSet S)
    (hmeas : ∀ z ∈ U, AEStronglyMeasurable (F z) (volume.restrict S))
    (hd : ∀ t ∈ S, DifferentiableOn ℂ (fun z ↦ F z t) U)
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ g : ℝ → ℝ, IntegrableOn g S ∧
      ∀ y ∈ ball z r, ∀ t ∈ S, ‖F y t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in S, F z t) U := by
  classical
  rw [differentiableOn_pi]
  intro j
  have hint : ∀ z ∈ U, IntegrableOn (F z) S := fun z hz ↦ by
    obtain ⟨r, hr, g, hg, hgb⟩ := hb z hz
    refine hg.mono' (hmeas z hz) ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    exact hgb z (mem_ball_self hr) t ht
  set Fj : ℂ → ℝ → ℂ := fun z t ↦ if t ∈ S then F z t j else 0 with hFj
  have heq : ∀ z ∈ U, (∫ t in S, F z t) j = ∫ t in S, Fj z t := fun z hz ↦ by
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j).integral_comp_comm
      (hint z hz)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    refine setIntegral_congr_fun hS fun t ht ↦ ?_
    simp [hFj, ht]
  refine DifferentiableOn.congr ?_ heq
  refine QSeries.Analytic.differentiableOn_integral_of_locally_bounded_complex hU
    (fun z hz ↦ ?_) (fun t ↦ ?_) (fun z hz ↦ ?_)
  · have h1 : AEStronglyMeasurable (fun t ↦ F z t j) (volume.restrict S) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ)
        j).continuous.comp_aestronglyMeasurable (hmeas z hz)
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    simp [hFj, ht]
  · by_cases ht : t ∈ S
    · simp only [hFj, ht, ite_true]
      exact differentiableOn_pi.1 (hd t ht) j
    · simp only [hFj, ht, ite_false]
      exact differentiableOn_const _
  · obtain ⟨r, hr, g, hg, hgb⟩ := hb z hz
    refine ⟨r, hr, S.indicator g, (hg.integrable_indicator hS).restrict, fun y hy t ↦ ?_⟩
    by_cases ht : t ∈ S
    · simp only [hFj, ht, ite_true, indicator_of_mem ht]
      exact (norm_le_pi_norm (F y t) j).trans (hgb y hy t ht)
    · simp [hFj, ht]

/-! ## The integrals -/

section Eichler

variable {d : ℕ}

/-- The hypotheses (a), (b) on `h` (with holomorphy on `ℍ`) for the matrix `ρ`. -/
structure EichlerHyp (h : ℂ → Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop where
  holo : DifferentiableOn ℂ h {w | 0 < w.im}
  law : ∀ w : ℂ, 0 < w.im → h (-1 / w) = -((-I * w) ^ ((3 : ℂ) / 2) • ρ.mulVec (h w))
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ w : ℂ, 1 ≤ w.im → ‖h w‖ ≤ C * Real.exp (-δ * w.im)

/-- `eichlerQ h k a u = k·∫_{a}^{a+i∞} h(w)(w + u)^{−1/2} dw` on the vertical path
`w = a + is`, `s > 0` (principal root). -/
def eichlerQ (h : ℂ → Fin d → ℂ) (k a u : ℂ) : Fin d → ℂ :=
  k • ∫ s in Ioi (0 : ℝ), (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * s)

/-- `eichlerN h k u ω = k·∫₀^{ω∞} h(w)(w + u)^{−1/2} dw` on the ray `w = ωt`, `t > 0`
(principal root). -/
def eichlerN (h : ℂ → Fin d → ℂ) (k u ω : ℂ) : Fin d → ℂ :=
  k • ∫ t in Ioi (0 : ℝ), (ω * (ω * t + u) ^ (-(1 / 2 : ℂ))) • h (ω * t)

/-- `c(u) = e^{πi/4}·u^{−1/2}` (principal root). -/
def eichlerC (u : ℂ) : ℂ := cexp (π * I / 4) * u ^ (-(1 / 2 : ℂ))

theorem norm_cpow_neg_half (z : ℂ) : ‖z ^ (-(1 / 2 : ℂ))‖ = ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]

theorem isOpen_upper : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im

theorem isOpen_lower : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const

theorem mem_slitPlane_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr h)

theorem abs_im_sub_le {y a : ℂ} {r : ℝ} (hy : y ∈ ball a r) : |y.im - a.im| < r := by
  rw [mem_ball, dist_eq] at hy
  rw [← sub_im]; exact (abs_im_le_norm _).trans_lt hy

theorem abs_re_sub_le {y a : ℂ} {r : ℝ} (hy : y ∈ ball a r) : |y.re - a.re| < r := by
  rw [mem_ball, dist_eq] at hy
  rw [← sub_re]; exact (abs_re_le_norm _).trans_lt hy

theorem im_add_I_mul (a : ℂ) (s : ℝ) : (a + I * s).im = a.im + s := by simp

theorem re_add_I_mul (a : ℂ) (s : ℝ) : (a + I * s).re = a.re := by simp

variable {h : ℂ → Fin d → ℂ} {ρ : Matrix (Fin d) (Fin d) ℂ}

theorem continuousOn_vert (hyp : EichlerHyp h ρ) {a u : ℂ} (ha : 0 ≤ a.im)
    (hau : 0 ≤ (a + u).im) :
    ContinuousOn (fun s : ℝ ↦ (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * s))
      (Ioi 0) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ (a + I * s + u) ^ (-(1 / 2 : ℂ))) (Ioi 0) :=
    ContinuousOn.cpow_const (by fun_prop) fun s hs ↦ mem_slitPlane_of_im_ne (by
      rw [show a + I * s + u = (a + u) + I * s by ring, im_add_I_mul]
      have : (0 : ℝ) < s := hs
      linarith)
  have h2 : ContinuousOn (fun s : ℝ ↦ h (a + I * s)) (Ioi 0) :=
    hyp.holo.continuousOn.comp (by fun_prop) fun s hs ↦ by
      change 0 < (a + I * s).im
      rw [im_add_I_mul]; have : (0 : ℝ) < s := hs; linarith
  exact (continuousOn_const.mul h1).smul h2

/-- `a ↦ eichlerQ h k a u` is holomorphic on `ℍ` for `u ∈ ℍ`. -/
theorem differentiableOn_eichlerQ (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableOn ℂ (fun a ↦ eichlerQ h k a u) {a | 0 < a.im} := by
  refine DifferentiableOn.const_smul ?_ k
  refine differentiableOn_setIntegral_pi isOpen_upper measurableSet_Ioi
    (fun a ha ↦ ?_) (fun s hs ↦ ?_) (fun a ha ↦ ?_)
  · have ha' : 0 < a.im := ha
    refine (continuousOn_vert hyp ha'.le ?_).aestronglyMeasurable measurableSet_Ioi
    rw [add_im]; linarith
  · intro a ha
    have ha' : 0 < a.im := ha
    have hs' : (0 : ℝ) < s := hs
    have hw : 0 < (a + I * s).im := by rw [im_add_I_mul]; linarith
    have hw2 : (a + I * s + u).im ≠ 0 := by rw [add_im, im_add_I_mul]; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have hc : DifferentiableAt ℂ (fun z : ℂ ↦ (z + I * s + u) ^ (-(1 / 2 : ℂ))) a :=
      DifferentiableAt.cpow_const (by fun_prop) (mem_slitPlane_of_im_ne hw2)
    have hh2 : DifferentiableAt ℂ (fun z : ℂ ↦ h (z + I * s)) a :=
      (hyp.holo.differentiableAt (isOpen_upper.mem_nhds hw)).comp a (by fun_prop)
    exact (hc.const_mul I).smul hh2
  · have ha' : 0 < a.im := ha
    set m := a.im / 2 with hm
    set R := |a.re| + m with hR
    have hm0 : 0 < m := by positivity
    have hR0 : 0 ≤ R := by positivity
    obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
      (div_pos hm0 (by positivity : 0 < R + m)) (cone_param_le hm0 hR0)
    refine ⟨m, hm0, fun s ↦ u.im ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-ε * s)),
      ((exp_neg_integrableOn_Ioi 0 hε).const_mul M).const_mul _, fun y hy s hs ↦ ?_⟩
    have hs' : (0 : ℝ) < s := hs
    have h1 := abs_im_sub_le hy
    have h2 := abs_re_sub_le hy
    rw [abs_lt] at h1
    have hm1 : m ≤ (y + I * s).im := by rw [im_add_I_mul]; linarith
    have hR1 : |(y + I * s).re| ≤ R := by
      rw [re_add_I_mul]; have := abs_sub_abs_le_abs_sub y.re a.re; rw [hR]; linarith
    have hpos : 0 < (y + I * s).im := lt_of_lt_of_le hm0 hm1
    have hhb := hMb _ hpos (cone_of_box hm0 hR0 hm1 hR1)
    have hexp : Real.exp (-ε * ‖y + I * s‖) ≤ Real.exp (-ε * s) := by
      refine Real.exp_le_exp.2 ?_
      have : s ≤ ‖y + I * s‖ := by
        have := abs_im_le_norm (y + I * s); rw [im_add_I_mul] at this
        have : y.im + s ≤ |y.im + s| := le_abs_self _
        linarith
      nlinarith
    have hroot : ‖(y + I * s + u) ^ (-(1 / 2 : ℂ))‖ ≤ u.im ^ (-(1 / 2 : ℝ)) := by
      rw [norm_cpow_neg_half]
      refine Real.rpow_le_rpow_of_nonpos hu ?_ (by norm_num)
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, im_add_I_mul]
      refine le_trans ?_ (le_abs_self _)
      linarith
    rw [norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_mul hroot (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _)
      (by positivity)

/-- `u ↦ G(u) = eichlerQ h k (−u) u` is holomorphic on the lower half-plane. -/
theorem differentiableOn_eichlerG (hyp : EichlerHyp h ρ) (k : ℂ) :
    DifferentiableOn ℂ (fun u ↦ eichlerQ h k (-u) u) {u | u.im < 0} := by
  refine DifferentiableOn.const_smul ?_ k
  refine differentiableOn_setIntegral_pi isOpen_lower measurableSet_Ioi
    (fun u hu ↦ ?_) (fun s hs ↦ ?_) (fun u hu ↦ ?_)
  · have hu' : u.im < 0 := hu
    refine (continuousOn_vert hyp (by simp; linarith) (by simp)).aestronglyMeasurable
      measurableSet_Ioi
  · intro u hu
    have hu' : u.im < 0 := hu
    have hs' : (0 : ℝ) < s := hs
    have hw : 0 < (-u + I * s).im := by rw [im_add_I_mul]; simp; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    have e : (fun u : ℂ ↦ (I * (-u + I * s + u) ^ (-(1 / 2 : ℂ))) • h (-u + I * s)) =
        fun u ↦ (I * (I * s) ^ (-(1 / 2 : ℂ))) • h (-u + I * s) := by
      funext u; congr 3; ring
    rw [e]
    have hh2 : DifferentiableAt ℂ (fun z : ℂ ↦ h (-z + I * s)) u :=
      (hyp.holo.differentiableAt (isOpen_upper.mem_nhds hw)).comp u (by fun_prop)
    exact hh2.const_smul (I * (I * (s : ℂ)) ^ (-(1 / 2 : ℂ)))
  · have hu' : u.im < 0 := hu
    set m := -u.im / 2 with hm
    set R := |u.re| + m with hR
    have hm0 : 0 < m := by rw [hm]; linarith
    have hR0 : 0 ≤ R := by positivity
    obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
      (div_pos hm0 (by positivity : 0 < R + m)) (cone_param_le hm0 hR0)
    refine ⟨m, hm0, fun s ↦ M * (s ^ (-(1 / 2 : ℝ)) * Real.exp (-ε * s)),
      (integrableOn_rpow_exp_Ioi hε).const_mul M, fun y hy s hs ↦ ?_⟩
    have hs' : (0 : ℝ) < s := hs
    have h1 := abs_im_sub_le hy
    have h2 := abs_re_sub_le hy
    rw [abs_lt] at h1
    have hwim : (-y + I * s).im = -y.im + s := by rw [im_add_I_mul]; simp
    have hwre : (-y + I * s).re = -y.re := by rw [re_add_I_mul]; simp
    have hm1 : m ≤ (-y + I * s).im := by rw [hwim]; linarith
    have hR1 : |(-y + I * s).re| ≤ R := by
      rw [hwre, abs_neg]; have := abs_sub_abs_le_abs_sub y.re u.re; rw [hR]; linarith
    have hpos : 0 < (-y + I * s).im := lt_of_lt_of_le hm0 hm1
    have hhb := hMb _ hpos (cone_of_box hm0 hR0 hm1 hR1)
    have hexp : Real.exp (-ε * ‖-y + I * s‖) ≤ Real.exp (-ε * s) := by
      refine Real.exp_le_exp.2 ?_
      have : s ≤ ‖-y + I * s‖ := by
        have := abs_im_le_norm (-y + I * s); rw [hwim] at this
        have : -y.im + s ≤ |-y.im + s| := le_abs_self _
        linarith
      nlinarith
    have hroot : ‖(-y + I * s + y) ^ (-(1 / 2 : ℂ))‖ = s ^ (-(1 / 2 : ℝ)) := by
      rw [show -y + I * s + y = I * s by ring, norm_cpow_neg_half, norm_mul, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs']
    rw [norm_smul, norm_mul, norm_I, one_mul, hroot]
    calc s ^ (-(1 / 2 : ℝ)) * ‖h (-y + I * s)‖
        ≤ s ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-ε * s)) :=
          mul_le_mul_of_nonneg_left (hhb.trans (mul_le_mul_of_nonneg_left hexp hM))
            (by positivity)
      _ = _ := by ring

/-- The locally uniform bound for the integrand of `eichlerN h k u (−u)`. -/
theorem bound_rayN (hyp : EichlerHyp h ρ) {u : ℂ} (hu : u.im < 0) :
    ∃ r > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ y ∈ ball u r, ∀ t ∈ Ioi (0 : ℝ),
      ‖(-y * (-y * (t : ℂ) + y) ^ (-(1 / 2 : ℂ))) • h (-y * (t : ℂ))‖ ≤ g t := by
  have hu' : u.im < 0 := hu
  set m := -u.im / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set R := ‖u‖ + m with hR
  have hR0 : 0 < R := by positivity
  have hmR : m ≤ R := by rw [hR]; linarith [norm_nonneg u]
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    (div_pos hm0 hR0) ((div_le_one hR0).2 hmR)
  refine ⟨m, hm0, fun t ↦ R * m ^ (-(1 / 2 : ℝ)) * M *
    (|1 - t| ^ (-(1 / 2 : ℝ)) * Real.exp (-(ε * m) * t)),
    (integrableOn_abs_sub_rpow_exp (mul_pos hε hm0)).const_mul _, fun y hy t ht ↦ ?_⟩
  have ht' : (0 : ℝ) < t := ht
  have h1 := abs_im_sub_le hy
  rw [abs_lt] at h1
  have hyim : m ≤ -y.im := by rw [hm]; linarith
  have hyn : ‖y‖ ≤ R := by
    have := norm_sub_norm_le y u
    rw [mem_ball, dist_eq] at hy; rw [hR]; linarith
  have hym : m ≤ ‖y‖ := hyim.trans ((neg_le_abs _).trans (abs_im_le_norm y))
  have hwim : (-y * t).im = -y.im * t := by simp
  have hwn : ‖-y * t‖ = ‖y‖ * t := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
  have hpos : 0 < (-y * t).im := by rw [hwim]; nlinarith
  have hcone : m / R * ‖-y * t‖ ≤ (-y * t).im := by
    rw [hwn, hwim, div_mul_eq_mul_div, div_le_iff₀ hR0]
    have e1 := mul_le_mul_of_nonneg_left hyn (mul_pos hm0 ht').le
    have e2 := mul_le_mul_of_nonneg_right hyim (mul_pos hR0 ht').le
    nlinarith
  have hhb := hMb _ hpos hcone
  have hexp : Real.exp (-ε * ‖-y * t‖) ≤ Real.exp (-(ε * m) * t) := by
    refine Real.exp_le_exp.2 ?_
    rw [hwn]
    have := mul_le_mul_of_nonneg_left hym (mul_pos hε ht').le
    nlinarith
  have hroot : ‖(-y * t + y) ^ (-(1 / 2 : ℂ))‖ ≤
      m ^ (-(1 / 2 : ℝ)) * |1 - t| ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half, show -y * t + y = y * ((1 - t : ℝ) : ℂ) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hm0 hym (by norm_num))
      (by positivity)
  rw [norm_smul, norm_mul, norm_neg]
  calc ‖y‖ * ‖(-y * t + y) ^ (-(1 / 2 : ℂ))‖ * ‖h (-y * t)‖
      ≤ R * (m ^ (-(1 / 2 : ℝ)) * |1 - t| ^ (-(1 / 2 : ℝ))) *
          (M * Real.exp (-(ε * m) * t)) :=
        mul_le_mul (mul_le_mul hyn hroot (norm_nonneg _) hR0.le)
          (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `u ↦ N(u) = eichlerN h k u (−u)` (the ray through `−u`) is holomorphic on the lower
half-plane. -/
theorem differentiableOn_eichlerN (hyp : EichlerHyp h ρ) (k : ℂ) :
    DifferentiableOn ℂ (fun u ↦ eichlerN h k u (-u)) {u | u.im < 0} := by
  refine DifferentiableOn.const_smul ?_ k
  refine differentiableOn_setIntegral_pi isOpen_lower measurableSet_Ioi
    (fun u hu ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_)
  · have hu' : u.im < 0 := hu
    have h1 : Measurable (fun t : ℝ ↦ -u * (-u * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) :=
      measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ -u * (t : ℂ) + u).pow_const _)
    have h2 : ContinuousOn (fun t : ℝ ↦ h (-u * t)) (Ioi 0) :=
      hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
        have : (0 : ℝ) < t := ht
        change 0 < (-u * t).im
        simp; nlinarith
    exact h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)
  · intro u hu
    have hu' : u.im < 0 := hu
    have ht' : (0 : ℝ) < t := ht
    refine DifferentiableAt.differentiableWithinAt ?_
    have hw : 0 < (-u * t).im := by simp; nlinarith
    have hh' : DifferentiableAt ℂ (fun u : ℂ ↦ h (-u * t)) u :=
      (hyp.holo.differentiableAt (isOpen_upper.mem_nhds hw)).comp u (by fun_prop)
    by_cases h1 : t = 1
    · subst h1
      have e : (fun u : ℂ ↦ (-u * ((-u * ((1 : ℝ) : ℂ) + u) ^ (-(1 / 2 : ℂ)))) •
          h (-u * ((1 : ℝ) : ℂ))) = fun _ ↦ 0 := by
        funext u
        rw [show -u * ((1 : ℝ) : ℂ) + u = 0 by push_cast; ring,
          Complex.zero_cpow (by norm_num)]
        simp
      rw [e]; exact differentiableAt_const _
    · have hb : (-u * t + u).im ≠ 0 := by
        have : (-u * t + u).im = u.im * (1 - t) := by simp; ring
        rw [this]
        exact mul_ne_zero hu'.ne (sub_ne_zero.2 (Ne.symm h1))
      have hc : DifferentiableAt ℂ (fun z : ℂ ↦ (-z * t + z) ^ (-(1 / 2 : ℂ))) u :=
        DifferentiableAt.cpow_const (by fun_prop) (mem_slitPlane_of_im_ne hb)
      exact ((differentiableAt_id.neg).mul hc).smul hh'
  · exact bound_rayN hyp hu

/-! ## Principal roots -/

/-- `z^{−1/2} = 1/√z` (principal). -/
theorem cpow_neg_half_eq (z : ℂ) : z ^ (-(1 / 2 : ℂ)) = (Complex.sqrt z)⁻¹ := by
  rw [Complex.sqrt, show -(1 / 2 : ℂ) = -(2⁻¹ : ℂ) by norm_num, cpow_neg]

theorem cpow_half_eq (z : ℂ) : z ^ (1 / 2 : ℂ) = Complex.sqrt z := by
  rw [Complex.sqrt, one_div]

theorem exp_pi_quarter_sq : cexp (π * I / 4) ^ 2 = I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π * I / 4) = π / 2 * I by push_cast; ring,
    Complex.exp_mul_I]
  simp

theorem exp_neg_pi_quarter_sq : cexp (-(π * I / 4)) ^ 2 = -I := by
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * -(π * I / 4) = (-(π / 2) : ℝ) * I by
    push_cast; ring, Complex.exp_mul_I]
  rw [← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

theorem exp_pi_quarter_re : (cexp (π * I / 4)).re = √2 / 2 := by
  rw [show π * I / 4 = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Real.cos_pi_div_four]

theorem exp_neg_pi_quarter_re : (cexp (-(π * I / 4))).re = √2 / 2 := by
  rw [show -(π * I / 4) = ((-(π / 4)) : ℝ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg, Real.cos_pi_div_four]

theorem exp_neg_pi_quarter_im : (cexp (-(π * I / 4))).im = -(√2 / 2) := by
  rw [show -(π * I / 4) = ((-(π / 4)) : ℝ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg, Real.sin_pi_div_four]

theorem exp_pi_quarter_mul_neg : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
  rw [← Complex.exp_add]; simp

theorem sqrt_ofReal {r : ℝ} (hr : 0 < r) : Complex.sqrt (r : ℂ) = ((√r : ℝ) : ℂ) :=
  QSeries.Analytic.sqrt_eq_of_sq_of_re_pos (by
    rw [← ofReal_pow, Real.sq_sqrt hr.le]) (by simp [Real.sqrt_pos.2 hr])

theorem sqrt_I_mul {r : ℝ} (hr : 0 < r) :
    Complex.sqrt (I * r) = cexp (π * I / 4) * ((√r : ℝ) : ℂ) :=
  QSeries.Analytic.sqrt_eq_of_sq_of_re_pos (by
    rw [mul_pow, exp_pi_quarter_sq, ← ofReal_pow, Real.sq_sqrt hr.le]) (by
    rw [re_mul_ofReal, exp_pi_quarter_re]
    have := Real.sqrt_pos.2 hr; have : (0 : ℝ) < √2 := by positivity
    positivity)

theorem sqrt_neg_I_mul {r : ℝ} (hr : 0 < r) :
    Complex.sqrt (-I * r) = cexp (-(π * I / 4)) * ((√r : ℝ) : ℂ) :=
  QSeries.Analytic.sqrt_eq_of_sq_of_re_pos (by
    rw [mul_pow, exp_neg_pi_quarter_sq, ← ofReal_pow, Real.sq_sqrt hr.le]) (by
    rw [re_mul_ofReal, exp_neg_pi_quarter_re]
    have := Real.sqrt_pos.2 hr; have : (0 : ℝ) < √2 := by positivity
    positivity)

theorem sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : Complex.sqrt z ≠ 0 := by
  intro h
  have := QSeries.Analytic.sqrt_sq_self z
  rw [h] at this; simp at this; exact hz this.symm

theorem slitPlane_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ slitPlane :=
  mem_slitPlane_of_im_ne hz.ne'

/-- **The root identity (★)** above the axis: for `v > 0` and `Im u > 0`,
`√v·(iv + u)^{−1/2} = e^{πi/4}·u^{−1/2}·(i/v − 1/u)^{−1/2}`. -/
theorem root_star_above {v : ℝ} (hv : 0 < v) {u : ℂ} (hu : 0 < u.im) :
    ((√v : ℝ) : ℂ) * (I * v + u) ^ (-(1 / 2 : ℂ)) =
      cexp (π * I / 4) * u ^ (-(1 / 2 : ℂ)) * (I / v - 1 / u) ^ (-(1 / 2 : ℂ)) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu; exact lt_irrefl _ hu
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  set Y := I / v - 1 / u with hY
  have hYim : 0 < Y.im := by
    have : (-1 / u).im = u.im / ‖u‖ ^ 2 := by
      rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, Complex.normSq_eq_norm_sq]; ring
    have h2 : (I / (v : ℂ)).im = 1 / v := by
      rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, im_ofReal_mul]; simp
    rw [hY, sub_eq_add_neg, add_im, h2, ← neg_div, this]
    have := norm_pos_iff.2 hu0
    positivity
  set X := I * v + u with hX
  have hXim : 0 < X.im := by rw [hX, add_im]; simp; linarith
  set p := Complex.sqrt u
  set q := Complex.sqrt Y
  have hp1 := QSeries.Analytic.re_sqrt_pos (slitPlane_of_im_pos hu)
  have hp2 := QSeries.Analytic.im_sqrt_pos hu
  have hq1 := QSeries.Analytic.re_sqrt_pos (slitPlane_of_im_pos hYim)
  have hq2 := QSeries.Analytic.im_sqrt_pos hYim
  have hpq : (p * q) ^ 2 = u * Y := by
    rw [mul_pow, QSeries.Analytic.sqrt_sq_self, QSeries.Analytic.sqrt_sq_self]
  have huY : u * Y = I * u / v - 1 := by rw [hY]; field_simp
  have hre : ((p * q) ^ 2).re = -(u.im / v) - 1 := by
    rw [hpq, huY, sub_re, one_re, div_eq_mul_inv, ← ofReal_inv, re_mul_ofReal]
    simp; ring
  set Z1 := (p * q).re
  set Z2 := (p * q).im
  have hZ2 : 0 < Z2 := by simp only [Z2, mul_im]; positivity
  have hZsq : Z1 ^ 2 - Z2 ^ 2 = ((p * q) ^ 2).re := by simp only [Z1, Z2, sq, mul_re]
  have hZ : 0 < Z1 + Z2 := by
    have h1 : Z1 ^ 2 < Z2 ^ 2 := by
      have : 0 < u.im / v := by positivity
      linarith
    nlinarith [sq_nonneg (Z1 + Z2), sq_nonneg (Z1 - Z2)]
  set sv := ((√v : ℝ) : ℂ)
  have hsv : sv ^ 2 = v := by rw [← ofReal_pow, Real.sq_sqrt hv.le]
  have hsX : Complex.sqrt X = cexp (-(π * I / 4)) * sv * (p * q) := by
    refine QSeries.Analytic.sqrt_eq_of_sq_of_re_pos ?_ ?_
    · rw [mul_pow, mul_pow, exp_neg_pi_quarter_sq, hsv, hpq, huY, hX]; field_simp
      linear_combination (-u) * I_sq
    · rw [mul_comm (cexp _) sv, mul_assoc, re_ofReal_mul, mul_re, exp_neg_pi_quarter_re,
        exp_neg_pi_quarter_im]
      have := Real.sqrt_pos.2 hv; have : (0 : ℝ) < √2 := by positivity
      have : 0 < √2 / 2 * Z1 - -(√2 / 2) * Z2 := by nlinarith
      positivity
  have hsv0 : sv ≠ 0 := by simp [sv, (Real.sqrt_pos.2 hv).ne']
  have hp0 : p ≠ 0 := sqrt_ne_zero hu0
  have hq0 : q ≠ 0 := sqrt_ne_zero (fun h0 ↦ by rw [h0, zero_im] at hYim; exact lt_irrefl _ hYim)
  rw [cpow_neg_half_eq, cpow_neg_half_eq, cpow_neg_half_eq, hsX]
  have hinv : (cexp (-(π * I / 4)))⁻¹ = cexp (π * I / 4) :=
    (eq_inv_of_mul_eq_one_left exp_pi_quarter_mul_neg).symm
  have he0 : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  rw [← hinv]
  field_simp
  exact (div_self (mul_ne_zero hp0 hq0)).symm

/-- **The root identity (★)** at `u = −iy`: for `0 < v < y`,
`√v·(iv − iy)^{−1/2} = e^{πi/4}·(−iy)^{−1/2}·(i/v − 1/(−iy))^{−1/2}`. -/
theorem root_star_below {v y : ℝ} (hv : 0 < v) (hvy : v < y) :
    ((√v : ℝ) : ℂ) * (I * v + -I * y) ^ (-(1 / 2 : ℂ)) =
      cexp (π * I / 4) * (-I * y) ^ (-(1 / 2 : ℂ)) *
        (I / v - 1 / (-I * y)) ^ (-(1 / 2 : ℂ)) := by
  have hy : 0 < y := hv.trans hvy
  have e1 : I * v + -I * y = -I * ((y - v : ℝ) : ℂ) := by push_cast; ring
  have e2 : I / v - 1 / (-I * y) = I * ((1 / v - 1 / y : ℝ) : ℂ) := by
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    push_cast; field_simp
    linear_combination (v : ℂ) * I_sq
  have hw : 0 < 1 / v - 1 / y := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt hv hvy
  rw [e1, e2, cpow_neg_half_eq, cpow_neg_half_eq, cpow_neg_half_eq, sqrt_neg_I_mul (by linarith),
    sqrt_neg_I_mul hy, sqrt_I_mul hw]
  have he := exp_pi_quarter_mul_neg
  have he0 : cexp (-(π * I / 4)) ≠ 0 := Complex.exp_ne_zero _
  have he1 : cexp (π * I / 4) ≠ 0 := Complex.exp_ne_zero _
  have hs1 : ((√(y - v) : ℝ) : ℂ) ≠ 0 := by simp [(Real.sqrt_pos.2 (by linarith : 0 < y - v)).ne']
  have hs2 : ((√y : ℝ) : ℂ) ≠ 0 := by simp [(Real.sqrt_pos.2 hy).ne']
  have hs3 : ((√(1 / v - 1 / y) : ℝ) : ℂ) ≠ 0 := by
    have := Real.sqrt_pos.2 hw; exact_mod_cast this.ne'
  have hr : √(y - v) = √v * √y * √(1 / v - 1 / y) := by
    rw [← Real.sqrt_mul hv.le, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  have hinv : (cexp (-(π * I / 4)))⁻¹ = cexp (π * I / 4) :=
    (eq_inv_of_mul_eq_one_left exp_pi_quarter_mul_neg).symm
  have hsv : ((√v : ℝ) : ℂ) ≠ 0 := by simp [(Real.sqrt_pos.2 hv).ne']
  rw [← hinv, hr]; push_cast
  field_simp

/-! ## Integrability on the paths -/

theorem integrableOn_vert (hyp : EichlerHyp h ρ) {a u : ℂ} (ha : 0 < a.im)
    (hau : 0 ≤ (a + u).im) :
    IntegrableOn (fun s : ℝ ↦ (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * s))
      (Ioi 0) := by
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    (div_pos ha (by positivity : 0 < |a.re| + a.im)) (cone_param_le ha (abs_nonneg _))
  refine ((integrableOn_rpow_exp_Ioi hε).const_mul M).mono'
    ((continuousOn_vert hyp ha.le hau).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  have hm1 : a.im ≤ (a + I * s).im := by rw [im_add_I_mul]; linarith
  have hR1 : |(a + I * s).re| ≤ |a.re| := by rw [re_add_I_mul]
  have hpos : 0 < (a + I * s).im := lt_of_lt_of_le ha hm1
  have hhb := hMb _ hpos (cone_of_box ha (abs_nonneg _) hm1 hR1)
  have hexp : Real.exp (-ε * ‖a + I * s‖) ≤ Real.exp (-ε * s) := by
    refine Real.exp_le_exp.2 ?_
    have : s ≤ ‖a + I * s‖ := by
      have := abs_im_le_norm (a + I * s); rw [im_add_I_mul] at this
      have : a.im + s ≤ |a.im + s| := le_abs_self _
      linarith
    nlinarith
  have hroot : ‖(a + I * s + u) ^ (-(1 / 2 : ℂ))‖ ≤ s ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half]
    refine Real.rpow_le_rpow_of_nonpos hs' ?_ (by norm_num)
    refine le_trans ?_ (abs_im_le_norm _)
    rw [show a + I * s + u = (a + u) + I * s by ring, im_add_I_mul]
    refine le_trans ?_ (le_abs_self _)
    linarith
  rw [norm_smul, norm_mul, norm_I, one_mul]
  calc ‖(a + I * s + u) ^ (-(1 / 2 : ℂ))‖ * ‖h (a + I * s)‖
      ≤ s ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-ε * s)) :=
        mul_le_mul hroot (hhb.trans (mul_le_mul_of_nonneg_left hexp hM)) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

theorem integrableOn_rayI (hyp : EichlerHyp h ρ) {y : ℝ} (hy : 0 < y) {u : ℂ}
    (hu : 0 < u.im) :
    IntegrableOn (fun t : ℝ ↦ (I * y * (I * y * t + u) ^ (-(1 / 2 : ℂ))) • h (I * y * t))
      (Ioi 0) := by
  obtain ⟨M, ε, hM, hε, hMb⟩ := cone_bound hyp.holo.continuousOn hyp.law hyp.decay
    one_pos le_rfl
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (I * y * (I * y * t + u) ^ (-(1 / 2 : ℂ))) • h (I * y * t)) (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (I * y * t + u) ^ (-(1 / 2 : ℂ))) (Ioi 0) :=
      ContinuousOn.cpow_const (by fun_prop) fun t ht ↦ mem_slitPlane_of_im_ne (by
        have : (0 : ℝ) < t := ht
        simp; nlinarith)
    have h2 : ContinuousOn (fun t : ℝ ↦ h (I * y * t)) (Ioi 0) :=
      hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
        have : (0 : ℝ) < t := ht
        change 0 < (I * y * t).im
        simp; nlinarith
    exact (continuousOn_const.mul h1).smul h2
  refine ((exp_neg_integrableOn_Ioi 0 (mul_pos hε hy)).const_mul
    (y * u.im ^ (-(1 / 2 : ℝ)) * M)).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  have hwim : (I * y * t : ℂ).im = y * t := by simp
  have hwn : ‖(I * y * t : ℂ)‖ = y * t := by
    rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy, abs_of_pos ht']
  have hhb := hMb _ (by rw [hwim]; positivity) (by rw [hwim, hwn, one_mul])
  rw [hwn] at hhb
  have hroot : ‖(I * y * t + u) ^ (-(1 / 2 : ℂ))‖ ≤ u.im ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_neg_half]
    refine Real.rpow_le_rpow_of_nonpos hu ?_ (by norm_num)
    refine le_trans ?_ (abs_im_le_norm _)
    rw [add_im, hwim]
    refine le_trans ?_ (le_abs_self _)
    nlinarith
  rw [norm_smul, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy]
  calc y * ‖(I * y * t + u) ^ (-(1 / 2 : ℂ))‖ * ‖h (I * y * t)‖
      ≤ y * u.im ^ (-(1 / 2 : ℝ)) * (M * Real.exp (-ε * (y * t))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hroot hy.le) hhb (norm_nonneg _) (by positivity)
    _ = _ := by ring_nf

/-! ## Substitutions -/

theorem integral_Ioi_one_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi 1, F t = ∫ s in Ioi 0, (1 / y) • F (1 + s / y) := by
  have himg : (fun s : ℝ ↦ 1 + s / y) '' Ioi 0 = Ioi 1 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; have := div_pos hs hy; linarith
    · intro ht; exact ⟨(t - 1) * y, by nlinarith, by field_simp; ring⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun _ ↦ 1 / y)]
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    simp only [abs_of_pos (one_div_pos.2 hy)]
  · intro s _
    refine HasDerivAt.hasDerivWithinAt ?_
    have := ((hasDerivAt_id s).div_const y).const_add 1
    simpa using this
  · intro s _ s' _ hss
    simp only at hss
    field_simp at hss
    linarith

theorem integral_Ioo_moebius {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioo 0 1, F t = ∫ s in Ioi 0, (y / (1 + y * s) ^ 2) • F (1 + y * s)⁻¹ := by
  have himg : (fun s : ℝ ↦ (1 + y * s)⁻¹) '' Ioi 0 = Ioo 0 1 := by
    ext t
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have : 1 < 1 + y * s := by nlinarith
      exact ⟨by positivity, inv_lt_one_of_one_lt₀ this⟩
    · rintro ⟨h0, h1⟩
      refine ⟨(1 / t - 1) / y, div_pos (by rw [sub_pos, lt_div_iff₀ h0]; linarith) hy, ?_⟩
      field_simp; ring
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun s ↦ -(y / (1 + y * s) ^ 2))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs' : (0 : ℝ) < s := hs
    simp only [abs_neg, abs_of_pos (show 0 < y / (1 + y * s) ^ 2 by positivity)]
  · intro s hs
    have hs' : (0 : ℝ) < s := hs
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + y * s) y s := by
      simpa using ((hasDerivAt_id s).const_mul y).const_add 1
    have := h1.inv (by positivity)
    convert this using 1
    ring
  · intro s hs s' hs' hss
    have h1 : 0 < 1 + y * s := by have : (0 : ℝ) < s := hs; positivity
    have h2 : 0 < 1 + y * s' := by have : (0 : ℝ) < s' := hs'; positivity
    simp only at hss
    have := inv_injective hss
    have : y * s = y * s' := by linarith
    exact mul_left_cancel₀ hy.ne' this

/-! ## The two pieces of the path at `iy` -/

theorem ofReal_cpow_three_halves {r : ℝ} (hr : 0 < r) :
    (r : ℂ) ^ ((3 : ℂ) / 2) = r * ((√r : ℝ) : ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [show (3 : ℂ) / 2 = 1 + 1 / 2 by norm_num, cpow_add _ _ hr0, cpow_one, cpow_half_eq,
    sqrt_ofReal hr]

theorem integral_mulVec {S : Set ℝ} {f : ℝ → Fin d → ℂ} (hf : IntegrableOn f S) :
    ∫ s in S, ρ.mulVec (f s) = ρ.mulVec (∫ s in S, f s) := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' ρ)
  have := L.integral_comp_comm hf
  simpa [L] using this

theorem neg_one_div_I_mul (y : ℝ) (hy : 0 < y) : -1 / (I * y) = I * ((1 / y : ℝ) : ℂ) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- The piece `0 < t < 1` after the substitution `t = 1/(1 + ys)`, pointwise. -/
theorem piece_lower (hyp : EichlerHyp h ρ) {y s : ℝ} (hy : 0 < y) (hs : 0 < s) {u : ℂ}
    (hstar : ((√(y / (1 + y * s)) : ℝ) : ℂ) * (I * ((y / (1 + y * s) : ℝ) : ℂ) + u) ^
      (-(1 / 2 : ℂ)) = cexp (π * I / 4) * u ^ (-(1 / 2 : ℂ)) *
        (I / ((y / (1 + y * s) : ℝ) : ℂ) - 1 / u) ^ (-(1 / 2 : ℂ))) :
    (y / (1 + y * s) ^ 2) • ((I * y * (I * y * (((1 + y * s)⁻¹ : ℝ) : ℂ) + u) ^ (-(1 / 2 : ℂ))) •
      h (I * y * (((1 + y * s)⁻¹ : ℝ) : ℂ))) =
      -(eichlerC u • ρ.mulVec ((I * (-1 / (I * y) + I * s + -1 / u) ^ (-(1 / 2 : ℂ))) •
        h (-1 / (I * y) + I * s))) := by
  have h1s : 0 < 1 + y * s := by positivity
  set v : ℝ := y / (1 + y * s) with hv
  have hv0 : 0 < v := by positivity
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h1s0 : ((1 + y * s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1s.ne'
  have e1 : (I * y * (((1 + y * s)⁻¹ : ℝ) : ℂ)) = I * v := by
    rw [hv]; push_cast; field_simp
  set w := -1 / (I * y) + I * s with hw
  have ew : w = I * ((1 / v : ℝ) : ℂ) := by
    rw [hw, neg_one_div_I_mul y hy, hv]
    push_cast; field_simp
  have e2 : -1 / (I * y) + I * s + -1 / u = I / (v : ℂ) - 1 / u := by
    rw [← hw, ew]
    have hv0' : (v : ℂ) ≠ 0 := by exact_mod_cast hv0.ne'
    push_cast; field_simp; ring
  have hwim : 0 < w.im := by rw [ew]; simpa using (by positivity : (0:ℝ) < 1 / v)
  have e3 : -1 / w = I * v := by
    rw [ew, neg_one_div_I_mul _ (by positivity)]
    congr 1; push_cast; field_simp
  have e4 : -I * w = ((1 / v : ℝ) : ℂ) := by
    rw [ew]; linear_combination (-((1 / v : ℝ) : ℂ)) * I_sq
  have hlaw := hyp.law w hwim
  rw [e3, e4, ofReal_cpow_three_halves (by positivity)] at hlaw
  rw [e1, hlaw, e2]
  have hreal : y / (1 + y * s) ^ 2 * y * (1 / v * √(1 / v)) = √v := by
    have hsq : √(1 / v) = 1 / √v := by rw [Real.sqrt_div' _ hv0.le, Real.sqrt_one]
    have hsv : 0 < √v := Real.sqrt_pos.2 hv0
    rw [hsq]
    have : y / (1 + y * s) ^ 2 * y = v ^ 2 := by rw [hv]; field_simp
    rw [this]
    field_simp
    rw [Real.sq_sqrt hv0.le]
  have hc : (((y / (1 + y * s) ^ 2 * y * (1 / v * √(1 / v)) : ℝ) : ℂ)) = ((√v : ℝ) : ℂ) := by
    rw [hreal]
  rw [eichlerC]
  simp only [smul_neg, Matrix.mulVec_smul, smul_smul]
  rw [← neg_smul, ← neg_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  push_cast at hc hstar ⊢
  linear_combination (-I * (I * (v : ℂ) + u) ^ (-(1 / 2 : ℂ))) * hc + (-I) * hstar

/-- The piece `t > 1` after the substitution `t = 1 + s/y`, pointwise. -/
theorem piece_upper {y s : ℝ} (hy : 0 < y) (u : ℂ) :
    (1 / y) • ((I * y * (I * y * ((1 + s / y : ℝ) : ℂ) + u) ^ (-(1 / 2 : ℂ))) •
      h (I * y * ((1 + s / y : ℝ) : ℂ))) =
      (I * (I * y + I * s + u) ^ (-(1 / 2 : ℂ))) • h (I * y + I * s) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have e : I * y * ((1 + s / y : ℝ) : ℂ) = I * y + I * s := by push_cast; field_simp
  rw [e, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  push_cast
  field_simp
  exact mul_div_cancel_left₀ _ hy0

/-! ## The laws on the imaginary axis -/

theorem integrableOn_rayN (hyp : EichlerHyp h ρ) {u : ℂ} (hu : u.im < 0) :
    IntegrableOn (fun t : ℝ ↦ (-u * (-u * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) • h (-u * (t : ℂ)))
      (Ioi 0) := by
  obtain ⟨r, hr, g, hg, hgb⟩ := bound_rayN hyp hu
  have h1 : Measurable (fun t : ℝ ↦ -u * (-u * (t : ℂ) + u) ^ (-(1 / 2 : ℂ))) :=
    measurable_const.mul ((by fun_prop : Measurable fun t : ℝ ↦ -u * (t : ℂ) + u).pow_const _)
  have h2 : ContinuousOn (fun t : ℝ ↦ h (-u * t)) (Ioi 0) :=
    hyp.holo.continuousOn.comp (by fun_prop) fun t ht ↦ by
      have : (0 : ℝ) < t := ht
      change 0 < (-u * t).im
      simp; nlinarith
  refine hg.mono' (h1.aestronglyMeasurable.smul (h2.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hgb u (mem_ball_self hr) t ht

theorem im_neg_one_div (u : ℂ) : (-1 / u).im = u.im / ‖u‖ ^ 2 := by
  rw [div_eq_mul_inv, neg_one_mul, neg_im, inv_im, Complex.normSq_eq_norm_sq]; ring

theorem im_neg_one_div_pos {u : ℂ} (hu : 0 < u.im) : 0 < (-1 / u).im := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu; exact lt_irrefl _ hu
  rw [im_neg_one_div]; have := norm_pos_iff.2 hu0; positivity

theorem im_neg_one_div_neg {u : ℂ} (hu : u.im < 0) : (-1 / u).im < 0 := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu; exact lt_irrefl _ hu
  rw [im_neg_one_div]; have := norm_pos_iff.2 hu0
  exact div_neg_of_neg_of_pos hu (by positivity)

/-- The path `iy·[0, ∞)` split at `iy`: the upper part is `eichlerQ h k (iy) u`, the lower part
is `−c(u)·ρ·eichlerQ h k (−1/(iy)) (−1/u)` by (a) and the root identity `hstar`. -/
theorem axis_split (hyp : EichlerHyp h ρ) (k : ℂ) {y : ℝ} (hy : 0 < y) {u : ℂ}
    (hint : IntegrableOn
      (fun t : ℝ ↦ (I * y * (I * y * t + u) ^ (-(1 / 2 : ℂ))) • h (I * y * t)) (Ioi 0))
    (hintQ : IntegrableOn (fun s : ℝ ↦ (I * (-1 / (I * y) + I * s + -1 / u) ^ (-(1 / 2 : ℂ))) •
      h (-1 / (I * y) + I * s)) (Ioi 0))
    (hstar : ∀ s : ℝ, 0 < s → ((√(y / (1 + y * s)) : ℝ) : ℂ) *
      (I * ((y / (1 + y * s) : ℝ) : ℂ) + u) ^ (-(1 / 2 : ℂ)) =
        cexp (π * I / 4) * u ^ (-(1 / 2 : ℂ)) *
          (I / ((y / (1 + y * s) : ℝ) : ℂ) - 1 / u) ^ (-(1 / 2 : ℂ))) :
    eichlerN h k u (I * y) =
      eichlerQ h k (I * y) u - eichlerC u • ρ.mulVec (eichlerQ h k (-1 / (I * y)) (-1 / u)) := by
  unfold eichlerN eichlerQ
  set F : ℝ → Fin d → ℂ :=
    fun t ↦ (I * y * (I * y * t + u) ^ (-(1 / 2 : ℂ))) • h (I * y * t) with hF
  have hsplit : ∫ t in Ioi 0, F t = (∫ t in Ioo 0 1, F t) + ∫ t in Ioi 1, F t := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one)), integral_Ioc_eq_integral_Ioo]
  rw [hsplit, integral_Ioo_moebius F hy, integral_Ioi_one_shift F hy]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs ↦ piece_lower hyp hy hs (hstar s hs)),
    setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ piece_upper (h := h) hy u)]
  rw [integral_neg, integral_smul, integral_mulVec hintQ, Matrix.mulVec_smul,
    smul_comm (eichlerC u) k, smul_add, smul_neg]
  abel

/-- The ray integral does not depend on the point `iy` of the positive imaginary axis. -/
theorem ray_scale (k u : ℂ) {y : ℝ} (hy : 0 < y) : eichlerN h k u (I * y) = eichlerN h k u I := by
  unfold eichlerN
  congr 1
  set g : ℝ → Fin d → ℂ := fun t ↦ (I * (I * t + u) ^ (-(1 / 2 : ℂ))) • h (I * t) with hg
  have e : ∀ t : ℝ, (I * y * (I * y * t + u) ^ (-(1 / 2 : ℂ))) • h (I * y * t) =
      y • g (y * t) := by
    intro t
    have e1 : I * (y : ℂ) * (t : ℂ) = I * ((y * t : ℝ) : ℂ) := by push_cast; ring
    rw [hg]; simp only
    rw [e1, ← Complex.coe_smul, smul_smul]
    congr 1; ring
  simp_rw [e]
  rw [integral_smul, integral_comp_mul_left_Ioi g 0 hy, mul_zero, smul_smul,
    mul_inv_cancel₀ hy.ne', one_smul]

theorem axis_below (hyp : EichlerHyp h ρ) (k : ℂ) {y : ℝ} (hy : 0 < y) :
    eichlerN h k (-I * y) (-(-I * y)) = eichlerQ h k (-(-I * y)) (-I * y) -
      eichlerC (-I * y) • ρ.mulVec (eichlerQ h k (-(-1 / (-I * y))) (-1 / (-I * y))) := by
  have e1 : -(-I * (y : ℂ)) = I * y := by ring
  have e2 : -(-1 / (-I * (y : ℂ))) = -1 / (I * y) := by ring
  have hint := integrableOn_rayN hyp (u := -I * y) (by simpa using hy)
  rw [e1] at hint
  rw [e1, e2]
  refine axis_split hyp k hy hint ?_ ?_
  · refine integrableOn_vert hyp ?_ ?_
    · rw [neg_one_div_I_mul y hy]; simpa using hy
    · rw [show -1 / (I * y) + -1 / (-I * y) = 0 by ring]; simp
  · intro s hs
    exact root_star_below (by positivity)
      (div_lt_self hy (lt_add_of_pos_right 1 (mul_pos hy hs)))

theorem axis_above (hyp : EichlerHyp h ρ) (k : ℂ) {y : ℝ} (hy : 0 < y) {u : ℂ}
    (hu : 0 < u.im) :
    eichlerN h k u (I * y) =
      eichlerQ h k (I * y) u - eichlerC u • ρ.mulVec (eichlerQ h k (-1 / (I * y)) (-1 / u)) := by
  refine axis_split hyp k hy (integrableOn_rayI hyp hy hu) ?_ ?_
  · refine integrableOn_vert hyp ?_ ?_
    · rw [neg_one_div_I_mul y hy]; simpa using hy
    · rw [add_im]
      have := im_neg_one_div_pos hu
      have : 0 < (-1 / (I * y)).im := by rw [neg_one_div_I_mul y hy]; simpa using hy
      linarith
  · intro s hs
    exact root_star_above (by positivity) hu

/-! ## The identity theorem -/

theorem eqOn_zero_of_seq {Φ : ℂ → Fin d → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hd : DifferentiableOn ℂ Φ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {f : ℕ → ℂ}
    (hf : Tendsto f atTop (𝓝 z₀)) (hne : ∀ n, f n ≠ z₀) (h0 : ∀ n, Φ (f n) = 0) :
    EqOn Φ 0 U := by
  refine (hd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀ ?_
  have ht : Tendsto f atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hf, Eventually.of_forall hne⟩
  exact ht.frequently (Eventually.of_forall h0).frequently

theorem tendsto_axis (σ : ℂ) :
    Tendsto (fun n : ℕ ↦ σ * (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 σ) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := ((continuous_ofReal.tendsto _).comp h1).const_mul σ
  convert h2 using 2 <;> simp

theorem axis_ne {σ : ℂ} (hσ : σ ≠ 0) (n : ℕ) :
    σ * (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ σ := by
  intro he
  have : σ * ((((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) - 1) = 0 := by rw [mul_sub, he]; ring
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hσ h1
  · have h2 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by push_cast at h1 ⊢; linear_combination h1
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact this.ne' (by exact_mod_cast h2)

theorem axis_pos (n : ℕ) : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity

theorem isPreconnected_upper : IsPreconnected {w : ℂ | 0 < w.im} :=
  (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected

theorem isPreconnected_lower : IsPreconnected {w : ℂ | w.im < 0} :=
  (convex_halfSpace_lt Complex.imLm.isLinear 0).isPreconnected

theorem differentiableOn_mulVec {F : ℂ → Fin d → ℂ} {U : Set ℂ} (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun u ↦ ρ.mulVec (F u)) U := by
  let L := LinearMap.toContinuousLinearMap (Matrix.toLin' ρ)
  have e : (fun u ↦ ρ.mulVec (F u)) = fun u ↦ L (F u) := by funext u; simp [L]
  rw [e]; exact L.differentiable.comp_differentiableOn hF

theorem differentiableOn_eichlerC {U : Set ℂ} (hU : ∀ u ∈ U, u.im ≠ 0) :
    DifferentiableOn ℂ eichlerC U := fun u hu ↦
  ((DifferentiableAt.cpow_const differentiableAt_id (mem_slitPlane_of_im_ne (hU u hu))).const_mul
    _).differentiableWithinAt

/-! ## Proposition P7 -/

/-- **Below the axis** (existence): for `Im u < 0`, `G(u) = c(u)·ρ·G(−1/u) + N(u)`, where
`G(u) = eichlerQ h k (−u) u` and `N(u)` is the period integral along the ray through `−u`. -/
theorem eichler_below (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hu : u.im < 0) :
    eichlerQ h k (-u) u =
      eichlerC u • ρ.mulVec (eichlerQ h k (-(-1 / u)) (-1 / u)) + eichlerN h k u (-u) := by
  set Φ : ℂ → Fin d → ℂ := fun u ↦ eichlerQ h k (-u) u -
    eichlerC u • ρ.mulVec (eichlerQ h k (-(-1 / u)) (-1 / u)) - eichlerN h k u (-u) with hΦ
  have hmaps : MapsTo (fun u : ℂ ↦ -1 / u) {u | u.im < 0} {u | u.im < 0} :=
    fun u hu ↦ im_neg_one_div_neg hu
  have hd : DifferentiableOn ℂ Φ {u | u.im < 0} := by
    refine ((differentiableOn_eichlerG hyp k).sub ?_).sub (differentiableOn_eichlerN hyp k)
    refine (differentiableOn_eichlerC fun u hu ↦ (show u.im < 0 from hu).ne).smul
      (differentiableOn_mulVec ?_)
    refine (differentiableOn_eichlerG hyp k).comp ?_ hmaps
    intro u hu
    have hu0 : u ≠ 0 := fun h0 ↦ by
      have : u.im < 0 := hu; rw [h0, zero_im] at this; exact lt_irrefl _ this
    exact (DifferentiableAt.div (differentiableAt_const _) differentiableAt_id hu0)
      |>.differentiableWithinAt
  have hz : EqOn Φ 0 {u | u.im < 0} := by
    refine eqOn_zero_of_seq isOpen_lower isPreconnected_lower hd (z₀ := -I) (by simp)
      (tendsto_axis (-I)) (axis_ne (by simp)) fun n ↦ ?_
    simp only [hΦ]
    rw [axis_below hyp k (axis_pos n)]
    abel
  have h0 : eichlerQ h k (-u) u - eichlerC u • ρ.mulVec (eichlerQ h k (-(-1 / u)) (-1 / u)) -
      eichlerN h k u (-u) = 0 := hz hu
  rw [← sub_eq_zero, ← h0]; abel

theorem im_sqrt_neg {X : ℂ} (hX : X.im < 0) : (Complex.sqrt X).im < 0 := by
  have h := QSeries.Analytic.sqrt_sq_self X
  have hre := QSeries.Analytic.re_sqrt_pos (mem_slitPlane_of_im_ne hX.ne)
  have e : X.im = 2 * (Complex.sqrt X).re * (Complex.sqrt X).im := by
    conv_lhs => rw [← h]
    simp only [sq, mul_im]; ring
  by_contra hc
  push Not at hc
  have : 0 ≤ 2 * (Complex.sqrt X).re * (Complex.sqrt X).im := by positivity
  linarith

/-- `c(u)·c(−1/u) = −1` below the axis. -/
theorem eichlerC_mul_neg_inv {u : ℂ} (hu : u.im < 0) : eichlerC u * eichlerC (-1 / u) = -1 := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu; exact lt_irrefl _ hu
  have hv := im_neg_one_div_neg hu
  unfold eichlerC
  rw [cpow_neg_half_eq, cpow_neg_half_eq]
  set p := Complex.sqrt u
  set q := Complex.sqrt (-1 / u)
  have hp1 := QSeries.Analytic.re_sqrt_pos (mem_slitPlane_of_im_ne hu.ne)
  have hq1 := QSeries.Analytic.re_sqrt_pos (mem_slitPlane_of_im_ne hv.ne)
  have hp2 := im_sqrt_neg hu
  have hq2 := im_sqrt_neg hv
  have hsq : (p * q) ^ 2 = -1 := by
    rw [mul_pow, QSeries.Analytic.sqrt_sq_self, QSeries.Analytic.sqrt_sq_self]; field_simp
  have him : (p * q).im < 0 := by
    rw [mul_im]
    have : p.re * q.im < 0 := mul_neg_of_pos_of_neg hp1 hq2
    have : p.im * q.re < 0 := mul_neg_of_neg_of_pos hp2 hq1
    linarith
  have hpq : p * q = -I := by
    have : (p * q - I) * (p * q + I) = 0 := by
      linear_combination hsq - I_sq
    rcases mul_eq_zero.1 this with h1 | h1
    · exfalso; rw [sub_eq_zero.1 h1] at him; simp at him; linarith
    · exact eq_neg_of_add_eq_zero_left h1
  calc cexp (π * I / 4) * p⁻¹ * (cexp (π * I / 4) * q⁻¹) = cexp (π * I / 4) ^ 2 * (p * q)⁻¹ := by
        rw [mul_inv]; ring
    _ = -1 := by rw [exp_pi_quarter_sq, hpq, inv_neg, Complex.inv_I, neg_neg, I_mul_I]

/-- **Uniqueness below the axis**: if `ρ² = 1`, a solution of the homogeneous law
`D(u) = c(u)·ρ·D(−1/u)` on the lower half-plane vanishes. -/
theorem eichler_unique (hρ : ρ * ρ = 1) {D : ℂ → Fin d → ℂ}
    (hD : ∀ u : ℂ, u.im < 0 → D u = eichlerC u • ρ.mulVec (D (-1 / u))) {u : ℂ}
    (hu : u.im < 0) : D u = 0 := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, zero_im] at hu; exact lt_irrefl _ hu
  have h1 := hD u hu
  have h2 := hD (-1 / u) (im_neg_one_div_neg hu)
  rw [show -1 / (-1 / u) = u by field_simp] at h2
  rw [h2, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hρ, Matrix.one_mulVec, smul_smul,
    eichlerC_mul_neg_inv hu, neg_one_smul] at h1
  funext j
  have := congrFun h1 j
  simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
  linear_combination (1 / 2 : ℂ) * this

/-- **Below the axis** (uniqueness): if `ρ² = 1`, `G` is the only function on the lower
half-plane with `H(u) = c(u)·ρ·H(−1/u) + N(u)`. -/
theorem eichler_below_unique (hyp : EichlerHyp h ρ) (hρ : ρ * ρ = 1) (k : ℂ)
    {H : ℂ → Fin d → ℂ}
    (hH : ∀ u : ℂ, u.im < 0 → H u = eichlerC u • ρ.mulVec (H (-1 / u)) + eichlerN h k u (-u))
    {u : ℂ} (hu : u.im < 0) : H u = eichlerQ h k (-u) u := by
  have := eichler_unique hρ (D := fun u ↦ H u - eichlerQ h k (-u) u) (fun v hv ↦ by
    rw [hH v hv, eichler_below hyp k hv, Matrix.mulVec_sub, smul_sub]
    abel) hu
  exact sub_eq_zero.1 this

/-- **Above the axis**: for `a, u ∈ ℍ`,
`Q(a, u) = c(u)·ρ·Q(−1/a, −1/u) + N(u)` with `N(u)` along the imaginary axis. -/
theorem eichler_above_gen (hyp : EichlerHyp h ρ) (k : ℂ) {a u : ℂ} (ha : 0 < a.im)
    (hu : 0 < u.im) :
    eichlerQ h k a u = eichlerC u • ρ.mulVec (eichlerQ h k (-1 / a) (-1 / u)) +
      eichlerN h k u I := by
  set Φ : ℂ → Fin d → ℂ := fun a ↦ eichlerQ h k a u -
    eichlerC u • ρ.mulVec (eichlerQ h k (-1 / a) (-1 / u)) - eichlerN h k u I with hΦ
  have hmaps : MapsTo (fun a : ℂ ↦ -1 / a) {a | 0 < a.im} {a | 0 < a.im} :=
    fun a ha ↦ im_neg_one_div_pos ha
  have hd : DifferentiableOn ℂ Φ {a | 0 < a.im} := by
    refine ((differentiableOn_eichlerQ hyp k hu).sub ?_).sub (differentiableOn_const _)
    refine (differentiableOn_mulVec ?_).const_smul (eichlerC u)
    refine (differentiableOn_eichlerQ hyp k (im_neg_one_div_pos hu)).comp ?_ hmaps
    intro a ha
    have ha0 : a ≠ 0 := fun h0 ↦ by
      have : 0 < a.im := ha; rw [h0, zero_im] at this; exact lt_irrefl _ this
    exact (DifferentiableAt.div (differentiableAt_const _) differentiableAt_id ha0)
      |>.differentiableWithinAt
  have hz : EqOn Φ 0 {a | 0 < a.im} := by
    refine eqOn_zero_of_seq isOpen_upper isPreconnected_upper hd (z₀ := I) (by simp)
      (tendsto_axis I) (axis_ne I_ne_zero) fun n ↦ ?_
    simp only [hΦ]
    rw [← ray_scale k u (axis_pos n), axis_above hyp k (axis_pos n) hu]
    abel
  have h0 : eichlerQ h k a u - eichlerC u • ρ.mulVec (eichlerQ h k (-1 / a) (-1 / u)) -
      eichlerN h k u I = 0 := hz ha
  rw [← sub_eq_zero, ← h0]; abel

/-- **Above the axis**: for `Im u > 0`, `R(u) = c(u)·ρ·R(−1/u) + N(u)`, where
`R(u) = eichlerQ h k (−ū) u` and `N(u)` is the period integral along the imaginary axis. -/
theorem eichler_above (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hu : 0 < u.im) :
    eichlerQ h k (-conj u) u =
      eichlerC u • ρ.mulVec (eichlerQ h k (-conj (-1 / u)) (-1 / u)) + eichlerN h k u I := by
  have e : -conj (-1 / u) = -1 / -conj u := by
    rw [map_div₀, map_neg, map_one]; ring
  rw [e]
  exact eichler_above_gen hyp k (by simpa using hu) hu

/-- If `H(u) = c(u)·ρ·H(−1/u) + N(u)` above the axis, then `H − R` satisfies the homogeneous
law. -/
theorem eichler_above_sub (hyp : EichlerHyp h ρ) (k : ℂ) {H : ℂ → Fin d → ℂ} {u : ℂ}
    (hu : 0 < u.im)
    (hH : H u = eichlerC u • ρ.mulVec (H (-1 / u)) + eichlerN h k u I) :
    H u - eichlerQ h k (-conj u) u = eichlerC u • ρ.mulVec
      (H (-1 / u) - eichlerQ h k (-conj (-1 / u)) (-1 / u)) := by
  rw [hH, eichler_above hyp k hu, Matrix.mulVec_sub, smul_sub]
  abel

/-! ## The derivative in the lower limit -/

theorem integral_Ioi_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E) (t : ℝ) : ∫ s in Ioi t, F s = ∫ s in Ioi 0, F (s + t) := by
  have himg : (fun s : ℝ ↦ s + t) '' Ioi 0 = Ioi t := by
    ext x
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; linarith
    · intro hx; exact ⟨x - t, by linarith, by ring⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (f' := fun _ ↦ 1)]
  · simp
  · intro s _
    exact ((hasDerivAt_id s).add_const t).hasDerivWithinAt
  · intro s _ s' _ hss
    simp only at hss
    linarith

theorem continuousOn_vert_ext (hyp : EichlerHyp h ρ) {a u : ℂ} (hau : a.im ≤ (a + u).im) :
    ContinuousOn (fun s : ℝ ↦ (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * s))
      (Ioi (-a.im)) := by
  have h1 : ContinuousOn (fun s : ℝ ↦ (a + I * s + u) ^ (-(1 / 2 : ℂ))) (Ioi (-a.im)) :=
    ContinuousOn.cpow_const (by fun_prop) fun s hs ↦ mem_slitPlane_of_im_ne (by
      rw [show a + I * s + u = (a + u) + I * s by ring, im_add_I_mul]
      have : -a.im < s := hs
      linarith)
  have h2 : ContinuousOn (fun s : ℝ ↦ h (a + I * s)) (Ioi (-a.im)) :=
    hyp.holo.continuousOn.comp (by fun_prop) fun s hs ↦ by
      change 0 < (a + I * s).im
      rw [im_add_I_mul]; have : -a.im < s := hs; linarith
  exact (continuousOn_const.mul h1).smul h2

/-- **The derivative in the lower limit**: for `a, u ∈ ℍ`,
`∂_a eichlerQ h k a u = −k·(a + u)^{−1/2}·h(a)`. -/
theorem hasDerivAt_eichlerQ (hyp : EichlerHyp h ρ) (k : ℂ) {a u : ℂ} (ha : 0 < a.im)
    (hu : 0 < u.im) :
    HasDerivAt (fun a ↦ eichlerQ h k a u) (-(k • ((a + u) ^ (-(1 / 2 : ℂ)) • h a))) a := by
  set f : ℝ → Fin d → ℂ := fun s ↦ (I * (a + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * s)
    with hf
  have hau : a.im ≤ (a + u).im := by rw [add_im]; linarith
  have hcont := continuousOn_vert_ext hyp hau
  have hf0 : IntegrableOn f (Ioi 0) := integrableOn_vert hyp ha (by rw [add_im]; linarith)
  have hft : ∀ t : ℝ, -a.im < t → IntegrableOn f (Ioi t) := by
    intro t ht
    rcases le_total 0 t with h0 | h0
    · exact hf0.mono_set (Ioi_subset_Ioi h0)
    · rw [← Ioc_union_Ioi_eq_Ioi h0]
      refine IntegrableOn.union ?_ hf0
      refine ((hcont.mono fun s hs ↦ ?_).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      exact lt_of_lt_of_le ht hs.1
  have hshift : ∀ t : ℝ, -a.im < t →
      eichlerQ h k (a + I * t) u = k • ((∫ s in Ioi 0, f s) - ∫ s in (0 : ℝ)..t, f s) := by
    intro t ht
    unfold eichlerQ
    congr 1
    have e : ∀ s : ℝ, (I * (a + I * t + I * s + u) ^ (-(1 / 2 : ℂ))) • h (a + I * t + I * s) =
        f (s + t) := by
      intro s
      rw [hf]; simp only
      rw [show a + I * t + I * s = a + I * ((s + t : ℝ) : ℂ) by push_cast; ring]
    simp_rw [e]
    rw [← integral_Ioi_shift f t, ← intervalIntegral.integral_Ioi_sub_Ioi' hf0 (hft t ht)]
    abel
  have hnhds : Ioi (-a.im) ∈ 𝓝 (0 : ℝ) := Ioi_mem_nhds (by linarith)
  have hg : HasDerivAt (fun t : ℝ ↦ eichlerQ h k (a + I * t) u) (-(k • f 0)) 0 := by
    have hF : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, f s) (f 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl
        (hcont.stronglyMeasurableAtFilter isOpen_Ioi 0 (by simpa using ha))
        (hcont.continuousAt hnhds)
    have := (hF.const_sub (∫ s in Ioi 0, f s)).const_smul k
    rw [smul_neg] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    exact hshift t ht
  have hQ : HasDerivAt (fun a ↦ eichlerQ h k a u)
      (deriv (fun a ↦ eichlerQ h k a u) a) (a + I * ((0 : ℝ) : ℂ)) := by
    rw [ofReal_zero, mul_zero, add_zero]
    exact ((differentiableOn_eichlerQ hyp k hu).differentiableAt
      (isOpen_upper.mem_nhds ha)).hasDerivAt
  have hφ : HasDerivAt (fun t : ℝ ↦ a + I * (t : ℂ)) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul I).const_add a
    simpa using this
  have hcomp := hQ.scomp (x := (0 : ℝ)) hφ
  have huniq := hcomp.unique hg
  have e0 : f 0 = (I * (a + u) ^ (-(1 / 2 : ℂ))) • h a := by
    rw [hf]; simp
  have hD : deriv (fun a ↦ eichlerQ h k a u) a =
      (-I) • (I • deriv (fun a ↦ eichlerQ h k a u) a) := by
    rw [smul_smul, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_smul]
  convert hQ using 1
  · rw [hD, huniq, e0]
    ext j
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    linear_combination (-(k * (a + u) ^ (-(1 / 2 : ℂ)) * h a j)) * I_sq
  · simp

/-- At the lower limit `a = −ū` of `R(u)`: `∂_a eichlerQ h k a u = −k·(2i·Im u)^{−1/2}·h(−ū)`,
so `∂R/∂ū = k·(2i·Im u)^{−1/2}·h(−ū)`. -/
theorem hasDerivAt_eichlerQ_conj (hyp : EichlerHyp h ρ) (k : ℂ) {u : ℂ} (hu : 0 < u.im) :
    HasDerivAt (fun a ↦ eichlerQ h k a u)
      (-(k • ((2 * I * u.im) ^ (-(1 / 2 : ℂ)) • h (-conj u)))) (-conj u) := by
  have e : -conj u + u = 2 * I * u.im := by
    apply Complex.ext <;> simp; ring
  have := hasDerivAt_eichlerQ hyp k (a := -conj u) (by simpa using hu) hu
  rwa [e] at this

end Eichler






end QSeries.Modular
