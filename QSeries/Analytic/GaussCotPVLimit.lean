module

public import QSeries.Analytic.GaussCotPV
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Tactic

/-!
# The principal value of a Gaussian against `1 + i cot(u/2)`

For `Re β > 0`, `c ∈ ℝ`, `H(u) = e^{−βu² + icu}` and `K(u) = 1 + i·cot(u/2)`:

    lim_{ε→0+} ∫_{E_ε} H(u)K(u) du = 2π·Σ_{n∈ℤ} σ_n a_n,    σ_n = 1 (n ≤ 0), −1 (n ≥ 1),

`a_n = (4πβ)^{−1/2}e^{−(n−c)²/(4β)}`, where `E_ε = {u : |u − 2πk| ≥ ε for all k ∈ ℤ}`
(`cotPVSet`) removes the `ε`-neighbourhoods of the poles (`tendsto_integral_gaussShift_cotK`).

Proof: cut `ℝ` into the periods `(2πk − π, 2πk + π]`, translate, and sum the Gaussians first
(Poisson, `hasSum_gaussShift`); fold `v ↦ −v`, where the Fourier modes give the trigonometric
polynomials `cotQ n` (`cexp_mul_cotK_add`) with `∫₀^π cotQ n = 2πσ_n`; the part `[0, ε]` is
`O(ε)`.
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory Set
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-! ### The set `E_ε` -/

/-- `E_ε = {u : |u − 2πk| ≥ ε for all k ∈ ℤ}`. -/
def cotPVSet (ε : ℝ) : Set ℝ := {u | ∀ k : ℤ, ε ≤ |u - 2 * π * k|}

lemma isClosed_cotPVSet (ε : ℝ) : IsClosed (cotPVSet ε) := by
  have : cotPVSet ε = ⋂ k : ℤ, {u : ℝ | ε ≤ |u - 2 * π * k|} := by ext u; simp [cotPVSet]
  rw [this]
  exact isClosed_iInter fun k ↦ isClosed_le continuous_const (by fun_prop)

lemma measurableSet_cotPVSet (ε : ℝ) : MeasurableSet (cotPVSet ε) :=
  (isClosed_cotPVSet ε).measurableSet

lemma mem_cotPVSet_add (ε u : ℝ) (k : ℤ) : u + 2 * π * k ∈ cotPVSet ε ↔ u ∈ cotPVSet ε := by
  constructor
  · intro h j; have := h (j + k); push_cast at this; convert this using 2; ring
  · intro h j; have := h (j - k); push_cast at this; convert this using 2; ring

lemma mem_cotPVSet_neg (ε u : ℝ) : -u ∈ cotPVSet ε ↔ u ∈ cotPVSet ε := by
  constructor
  · intro h j; have := h (-j); push_cast at this; rw [← abs_neg]; convert this using 2; ring
  · intro h j; have := h (-j); push_cast at this; rw [← abs_neg]; convert this using 2; ring

lemma mem_cotPVSet_iff {ε v : ℝ} (hε : ε ≤ π) (hv0 : 0 ≤ v) (hvπ : v ≤ π) :
    v ∈ cotPVSet ε ↔ ε ≤ v := by
  have hπ := Real.pi_pos
  constructor
  · intro h; simpa [abs_of_nonneg hv0] using h 0
  · intro h k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by lia)
      rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · simpa [abs_of_nonneg hv0] using h
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonpos (by nlinarith)]; nlinarith

/-! ### Bounds -/

lemma cotK_add (u : ℝ) (k : ℤ) : cotK (u + 2 * π * k) = cotK u := by
  rw [cotK, cotK, show (u + 2 * π * k) / 2 = u / 2 + k * π by ring, Real.cos_add_int_mul_pi,
    Real.sin_add_int_mul_pi, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))]

lemma measurable_cotK : Measurable cotK := by
  unfold cotK; fun_prop

lemma norm_cotK_le {ε u : ℝ} (hε : 0 < ε) (hu : u ∈ cotPVSet ε) : ‖cotK u‖ ≤ 1 + π / ε := by
  have hπ := Real.pi_pos
  obtain ⟨hl, hr⟩ := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) u
  set n := toIocDiv Real.two_pi_pos (-π) u
  have hw : u - n • (2 * π) = u - 2 * π * n := by rw [zsmul_eq_mul]; ring
  rw [hw] at hl hr
  set w := u - 2 * π * n with hw_def
  have hwε : ε ≤ |w| := hu n
  have hsin : Real.sin (u / 2) = (-1) ^ n * Real.sin (w / 2) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; rw [hw_def]; ring
  have hs : ε / π ≤ |Real.sin (w / 2)| := by
    rcases le_or_gt 0 w with h0 | h0
    · have := Real.mul_le_sin (x := w / 2) (by linarith) (by linarith)
      rw [abs_of_nonneg h0] at hwε
      rw [abs_of_nonneg (by have : 0 ≤ 2 / π * (w / 2) := by positivity
                            linarith)]
      calc ε / π ≤ 2 / π * (w / 2) := by rw [div_le_iff₀ hπ]; field_simp; linarith
        _ ≤ _ := this
    · have := Real.mul_le_sin (x := -w / 2) (by linarith) (by linarith)
      rw [abs_of_neg h0] at hwε
      rw [show -w / 2 = -(w / 2) by ring, Real.sin_neg] at this
      rw [abs_of_neg (by have : 0 < -(w / 2) := by linarith
                         have : 0 < 2 / π * -(w / 2) := by positivity
                         linarith)]
      calc ε / π ≤ 2 / π * -(w / 2) := by rw [div_le_iff₀ hπ]; field_simp; linarith
        _ ≤ _ := by linarith
  have hsu : ε / π ≤ |Real.sin (u / 2)| := by
    rw [hsin, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]; exact hs
  have hpos : 0 < |Real.sin (u / 2)| := lt_of_lt_of_le (div_pos hε hπ) hsu
  rw [cotK]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_div]
  have h1 : |Real.cos (u / 2)| / |Real.sin (u / 2)| ≤ 1 / (ε / π) :=
    div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (div_pos hε hπ) hsu
  rw [one_div_div] at h1
  linarith

lemma norm_gaussShift (β : ℂ) (c u : ℝ) : ‖gaussShift β c u‖ = Real.exp (-β.re * u ^ 2) := by
  rw [gaussShift, Complex.norm_exp]
  congr 1
  simp [sq]

lemma continuous_gaussShift (β : ℂ) (c : ℝ) : Continuous (gaussShift β c) := by
  unfold gaussShift; fun_prop

lemma sq_add_two_pi_mul_ge {v : ℝ} (hv : |v| ≤ π) (k : ℤ) :
    π ^ 2 * ((k : ℝ) ^ 2 - 1) ≤ (v + 2 * π * k) ^ 2 := by
  have hπ := Real.pi_pos
  rw [abs_le] at hv
  have hx : v ^ 2 ≤ π ^ 2 := by nlinarith
  nlinarith [sq_nonneg (3 * π * k + 2 * v)]

/-! ### The theta function `Φ` and its Fourier series -/

/-- `Φ(v) = Σ_n a_n e^{inv}`. -/
def gaussPhi (β : ℂ) (c v : ℝ) : ℂ := ∑' n : ℤ, gaussCoef β c n * cexp (I * n * v)

/-- `S(v) = Σ_n a_n Q_n(v)`. -/
def gaussS (β : ℂ) (c v : ℝ) : ℂ := ∑' n : ℤ, gaussCoef β c n * (cotQ n v : ℂ)

/-- `M = Σ_n ‖a_n‖(2 + 4|n|)`. -/
def gaussM (β : ℂ) (c : ℝ) : ℝ := ∑' n : ℤ, ‖gaussCoef β c n‖ * (2 + 4 * |(n : ℝ)|)

lemma norm_gaussCoef_le (β : ℂ) (c : ℝ) (n : ℤ) :
    ‖gaussCoef β c n‖ ≤ ‖gaussCoef β c n‖ * (2 + 4 * |(n : ℝ)|) := by
  have := abs_nonneg (n : ℝ)
  nlinarith [norm_nonneg (gaussCoef β c n)]

lemma summable_gaussCoef {β : ℂ} (hβ : 0 < β.re) (c : ℝ) :
    Summable (fun n : ℤ ↦ ‖gaussCoef β c n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_gaussCoef_le β c)
    (summable_gaussCoef_mul hβ c)

lemma norm_gaussCoef_exp (β : ℂ) (c v : ℝ) (n : ℤ) :
    ‖gaussCoef β c n * cexp (I * n * v)‖ = ‖gaussCoef β c n‖ := by
  rw [norm_mul, show I * n * v = ((n * v : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
    mul_one]

lemma norm_gaussCoef_Q_le (β : ℂ) (c v : ℝ) (n : ℤ) :
    ‖gaussCoef β c n * (cotQ n v : ℂ)‖ ≤ ‖gaussCoef β c n‖ * (2 + 4 * |(n : ℝ)|) := by
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_cotQ_le n v) (norm_nonneg _)

lemma summable_gaussCoef_exp {β : ℂ} (hβ : 0 < β.re) (c v : ℝ) :
    Summable (fun n : ℤ ↦ gaussCoef β c n * cexp (I * n * v)) :=
  Summable.of_norm ((summable_gaussCoef hβ c).congr fun n ↦ (norm_gaussCoef_exp β c v n).symm)

lemma summable_gaussCoef_Q {β : ℂ} (hβ : 0 < β.re) (c v : ℝ) :
    Summable (fun n : ℤ ↦ gaussCoef β c n * (cotQ n v : ℂ)) :=
  Summable.of_norm_bounded (summable_gaussCoef_mul hβ c) (norm_gaussCoef_Q_le β c v)

lemma continuous_gaussPhi {β : ℂ} (hβ : 0 < β.re) (c : ℝ) : Continuous (gaussPhi β c) :=
  continuous_tsum (fun n ↦ by fun_prop) (summable_gaussCoef hβ c)
    (fun n v ↦ (norm_gaussCoef_exp β c v n).le)

lemma continuous_gaussS {β : ℂ} (hβ : 0 < β.re) (c : ℝ) : Continuous (gaussS β c) :=
  continuous_tsum (fun n ↦ (continuous_const.mul
    (continuous_ofReal.comp (continuous_cotQ n)))) (summable_gaussCoef_mul hβ c)
    (fun n v ↦ norm_gaussCoef_Q_le β c v n)

lemma norm_gaussPhi_le {β : ℂ} (hβ : 0 < β.re) (c v : ℝ) : ‖gaussPhi β c v‖ ≤ gaussM β c := by
  refine (norm_tsum_le_tsum_norm (summable_gaussCoef_exp hβ c v).norm).trans ?_
  simp_rw [norm_gaussCoef_exp]
  exact (summable_gaussCoef hβ c).tsum_le_tsum (norm_gaussCoef_le β c) (summable_gaussCoef_mul hβ c)

lemma norm_gaussS_le {β : ℂ} (hβ : 0 < β.re) (c v : ℝ) : ‖gaussS β c v‖ ≤ gaussM β c :=
  (norm_tsum_le_tsum_norm (summable_gaussCoef_Q hβ c v).norm).trans
    ((summable_gaussCoef_Q hβ c v).norm.tsum_le_tsum (norm_gaussCoef_Q_le β c v)
      (summable_gaussCoef_mul hβ c))

lemma gaussPhi_fold {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {v : ℝ} (hv : Real.sin (v / 2) ≠ 0) :
    cotK v * gaussPhi β c v + cotK (-v) * gaussPhi β c (-v) = gaussS β c v := by
  rw [gaussPhi, gaussPhi, gaussS, ← tsum_mul_left, ← tsum_mul_left,
    ← (summable_gaussCoef_exp hβ c v).mul_left _ |>.tsum_add
      ((summable_gaussCoef_exp hβ c (-v)).mul_left _)]
  congr 1; ext n
  rw [← cexp_mul_cotK_add n hv]
  push_cast; ring

/-- `∫₀^π S = 2π·Σ_n σ_n a_n`. -/
theorem integral_gaussS {β : ℂ} (hβ : 0 < β.re) (c : ℝ) :
    ∫ v in (0 : ℝ)..π, gaussS β c v =
      ∑' n : ℤ, gaussCoef β c n * ((if n ≤ 0 then 2 * π else -(2 * π) : ℝ) : ℂ) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun n v ↦ gaussCoef β c n * (cotQ n v : ℂ)) (f := gaussS β c) (μ := volume)
    (a := 0) (b := π) (fun n _ ↦ ‖gaussCoef β c n‖ * (2 + 4 * |(n : ℝ)|))
    (fun n ↦ (continuous_const.mul
      (continuous_ofReal.comp (continuous_cotQ n))).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun v _ ↦ norm_gaussCoef_Q_le β c v n)
    (ae_of_all _ fun v _ ↦ summable_gaussCoef_mul hβ c) intervalIntegrable_const
    (ae_of_all _ fun v _ ↦ (summable_gaussCoef_Q hβ c v).hasSum)
  refine (h.tsum_eq.symm.trans ?_)
  congr 1; ext n
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_cotQ]

/-! ### Periodisation -/

/-- The integrand on `E_ε`. -/
def cotPVF (β : ℂ) (c ε : ℝ) : ℝ → ℂ :=
  (cotPVSet ε).indicator (fun u ↦ gaussShift β c u * cotK u)

/-- The integrand after folding into one period. -/
def cotPVG (β : ℂ) (c ε : ℝ) (v : ℝ) : ℂ :=
  (cotPVSet ε).indicator (fun v ↦ cotK v * gaussPhi β c v) v

lemma measurable_cotPVF (β : ℂ) (c ε : ℝ) : Measurable (cotPVF β c ε) :=
  (((continuous_gaussShift β c).measurable).mul measurable_cotK).indicator
    (measurableSet_cotPVSet ε)

lemma integrable_cotPVF {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (cotPVF β c ε) := by
  classical
  refine ((integrable_exp_neg_mul_sq hβ).const_mul (1 + π / ε)).mono'
    (measurable_cotPVF β c ε).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [cotPVF, indicator_apply]
  split_ifs with hu
  · rw [norm_mul, norm_gaussShift, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_cotK_le hε hu) (Real.exp_pos _).le
  · simp only [norm_zero]; have := Real.pi_pos; positivity

lemma cotPVF_shift (β : ℂ) (c ε v : ℝ) (k : ℤ) :
    cotPVF β c ε (v + 2 * π * k) =
      (cotPVSet ε).indicator (fun v ↦ cotK v) v * gaussShift β c (v + 2 * π * k) := by
  classical
  rw [cotPVF, indicator_apply, indicator_apply, mem_cotPVSet_add]
  split_ifs
  · rw [cotK_add]; ring
  · simp

lemma integral_cotPVF_eq_cotPVG {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ u in cotPVSet ε, gaussShift β c u * cotK u = ∫ v in (-π)..π, cotPVG β c ε v := by
  classical
  have hπ := Real.pi_pos
  set s : ℤ → Set ℝ := fun k ↦ Ioc (-π + k • (2 * π)) (-π + (k + 1) • (2 * π))
  have h1 := hasSum_integral_iUnion (μ := volume) (f := cotPVF β c ε) (s := s)
    (fun k ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul (-π) (2 * π))
    (integrable_cotPVF hβ c hε).integrableOn
  rw [show (⋃ k, s k) = Set.univ from iUnion_Ioc_add_zsmul Real.two_pi_pos (-π),
    Measure.restrict_univ, cotPVF, integral_indicator (measurableSet_cotPVSet ε), ← cotPVF] at h1
  have h2 : ∀ k : ℤ, ∫ u in s k, cotPVF β c ε u = ∫ v in (-π)..π,
      (cotPVSet ε).indicator (fun v ↦ cotK v) v * gaussShift β c (v + 2 * π * k) := by
    intro k
    have hle : -π + k • (2 * π) ≤ -π + (k + 1) • (2 * π) := by
      rw [add_zsmul, one_zsmul]; linarith
    rw [← intervalIntegral.integral_of_le hle]
    simp_rw [← cotPVF_shift]
    rw [intervalIntegral.integral_comp_add_right]
    congr 1 <;> simp [zsmul_eq_mul] <;> ring
  simp_rw [h2] at h1
  -- the sum over `k` inside the integral
  set r := β.re * π ^ 2
  have hr : 0 < r := by positivity
  have hsum : Summable (fun k : ℤ ↦ Real.exp (-r * (k : ℝ) ^ 2)) := by
    have := HurwitzKernelBounds.summable_f_int 0 0 (show 0 < r / π by positivity)
    refine this.congr fun k ↦ ?_
    simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul, add_zero]
    congr 1; field_simp
  set C := (1 + π / ε) * Real.exp r
  have h3 := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun (k : ℤ) v ↦ (cotPVSet ε).indicator (fun v ↦ cotK v) v *
      gaussShift β c (v + 2 * π * k)) (f := cotPVG β c ε) (a := -π) (b := π)
    (fun k _ ↦ C * Real.exp (-r * (k : ℝ) ^ 2))
    (fun k ↦ ((measurable_cotK.indicator (measurableSet_cotPVSet ε)).mul
      ((continuous_gaussShift β c).comp (by fun_prop)).measurable).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun v hv ↦ ?_) (ae_of_all _ fun v _ ↦ hsum.mul_left C)
    intervalIntegrable_const (ae_of_all _ fun v _ ↦ ?_)
  · exact h1.unique h3
  · rw [uIoc_of_le (by linarith)] at hv
    have hva : |v| ≤ π := abs_le.2 ⟨hv.1.le, hv.2⟩
    rw [indicator_apply]
    split_ifs with hm
    · rw [norm_mul, norm_gaussShift]
      have hb : Real.exp (-β.re * (v + 2 * π * k) ^ 2) ≤
          Real.exp r * Real.exp (-r * (k : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have := sq_add_two_pi_mul_ge hva k
        have : β.re * (π ^ 2 * ((k : ℝ) ^ 2 - 1)) ≤ β.re * (v + 2 * π * k) ^ 2 :=
          mul_le_mul_of_nonneg_left this hβ.le
        nlinarith
      calc ‖cotK v‖ * Real.exp (-β.re * (v + 2 * π * k) ^ 2)
          ≤ (1 + π / ε) * (Real.exp r * Real.exp (-r * (k : ℝ) ^ 2)) :=
            mul_le_mul (norm_cotK_le hε hm) hb (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · simp only [zero_mul, norm_zero]; positivity
  · have := (hasSum_gaussShift hβ c v).mul_left ((cotPVSet ε).indicator (fun v ↦ cotK v) v)
    convert this using 1
    rw [cotPVG, indicator_apply, indicator_apply]
    split_ifs <;> simp [gaussPhi]

/-! ### Folding and the limit -/

lemma cotPVG_fold {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε v : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π)
    (hv0 : 0 ≤ v) (hvπ : v ≤ π) :
    cotPVG β c ε v + cotPVG β c ε (-v) = if ε ≤ v then gaussS β c v else 0 := by
  classical
  rw [cotPVG, cotPVG, indicator_apply, indicator_apply, mem_cotPVSet_neg,
    mem_cotPVSet_iff hεπ hv0 hvπ]
  split_ifs with h
  · have hsin : Real.sin (v / 2) ≠ 0 := by
      have : 0 < Real.sin (v / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [Real.pi_pos])
      exact this.ne'
    exact gaussPhi_fold hβ c hsin
  · simp

lemma measurable_cotPVG {β : ℂ} (hβ : 0 < β.re) (c ε : ℝ) : Measurable (cotPVG β c ε) :=
  (measurable_cotK.mul (continuous_gaussPhi hβ c).measurable).indicator (measurableSet_cotPVSet ε)

lemma norm_cotPVG_le {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ‖cotPVG β c ε v‖ ≤ (1 + π / ε) * gaussM β c := by
  classical
  rw [cotPVG, indicator_apply]
  split_ifs with h
  · rw [norm_mul]
    exact mul_le_mul (norm_cotK_le hε h) (norm_gaussPhi_le hβ c v) (norm_nonneg _)
      (by have := Real.pi_pos; positivity)
  · rw [norm_zero]
    have := (norm_nonneg _).trans (norm_gaussPhi_le hβ c 0)
    have := Real.pi_pos
    positivity

lemma intervalIntegrable_cotPVG {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    IntervalIntegrable (cotPVG β c ε) volume a b :=
  (intervalIntegrable_const (c := (1 + π / ε) * gaussM β c)).mono_fun'
    (measurable_cotPVG hβ c ε).aestronglyMeasurable (ae_of_all _ fun v ↦ norm_cotPVG_le hβ c hε v)

lemma intervalIntegrable_cotPVG_neg {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε)
    (a b : ℝ) : IntervalIntegrable (fun v ↦ cotPVG β c ε (-v)) volume a b :=
  (intervalIntegrable_const (c := (1 + π / ε) * gaussM β c)).mono_fun'
    ((measurable_cotPVG hβ c ε).comp measurable_neg).aestronglyMeasurable
    (ae_of_all _ fun v ↦ norm_cotPVG_le hβ c hε (-v))

lemma integral_cotPVG_eq {β : ℂ} (hβ : 0 < β.re) (c : ℝ) {ε : ℝ} (hε : 0 < ε) (hεπ : ε ≤ π) :
    ∫ v in (-π)..π, cotPVG β c ε v =
      ∫ v in (0 : ℝ)..π, (if ε ≤ v then gaussS β c v else 0) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (intervalIntegrable_cotPVG hβ c hε _ _) (intervalIntegrable_cotPVG hβ c hε _ _)]
  have hneg : ∫ v in (-π)..0, cotPVG β c ε v = ∫ v in (0 : ℝ)..π, cotPVG β c ε (-v) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  rw [hneg, add_comm, ← intervalIntegral.integral_add (intervalIntegrable_cotPVG hβ c hε _ _)
    (intervalIntegrable_cotPVG_neg hβ c hε _ _)]
  · refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le Real.pi_pos.le] at hv
    exact cotPVG_fold hβ c hε hεπ hv.1 hv.2

/-- **The principal value**: for `Re β > 0`, `c ∈ ℝ`,
`lim_{ε→0+} ∫_{E_ε} e^{−βu²+icu}(1 + i cot(u/2)) du = 2π·Σ_n σ_n a_n`. -/
theorem tendsto_integral_gaussShift_cotK {β : ℂ} (hβ : 0 < β.re) (c : ℝ) :
    Tendsto (fun ε ↦ ∫ u in cotPVSet ε, gaussShift β c u * cotK u) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, gaussCoef β c n * ((if n ≤ 0 then 2 * π else -(2 * π) : ℝ) : ℂ))) := by
  have hπ := Real.pi_pos
  rw [← integral_gaussS hβ c]
  set M := gaussM β c
  have hM : 0 ≤ M := (norm_nonneg _).trans (norm_gaussS_le hβ c 0)
  have hS : ∀ a b : ℝ, IntervalIntegrable (gaussS β c) volume a b := fun a b ↦
    (continuous_gaussS hβ c).intervalIntegrable a b
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min π (δ / (2 * M + 1)), lt_min hπ (by positivity), fun ε hε hεd ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hεd
  have hεπ : ε ≤ π := (lt_of_lt_of_le hεd (min_le_left _ _)).le
  have hεδ : ε < δ / (2 * M + 1) := lt_of_lt_of_le hεd (min_le_right _ _)
  rw [integral_cotPVF_eq_cotPVG hβ c hε, integral_cotPVG_eq hβ c hε hεπ, dist_eq_norm]
  set h : ℝ → ℂ := fun v ↦ if ε ≤ v then gaussS β c v else 0
  have hh : ∀ a b : ℝ, IntervalIntegrable h volume a b := by
    intro a b
    refine (intervalIntegrable_const (c := M)).mono_fun' ?_ (ae_of_all _ fun v ↦ ?_)
    · exact (Measurable.ite measurableSet_Ici (continuous_gaussS hβ c).measurable
        measurable_const).aestronglyMeasurable
    · simp only [h]; split_ifs
      · exact norm_gaussS_le hβ c v
      · rw [norm_zero]; exact hM
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := ε) (hh _ _) (hh _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (b := ε) (hS 0 ε) (hS ε π)]
  have heq : ∫ v in ε..π, h v = ∫ v in ε..π, gaussS β c v := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hεπ] at hv
    simp only [h, hv.1, ite_true]
  rw [heq, add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub (hh _ _) (hS _ _)]
  have hb : ‖∫ v in (0 : ℝ)..ε, (h v - gaussS β c v)‖ ≤ 2 * M * |ε - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v _ ↦ ?_
    refine (norm_sub_le _ _).trans ?_
    have : ‖h v‖ ≤ M := by
      simp only [h]; split_ifs
      · exact norm_gaussS_le hβ c v
      · rw [norm_zero]; exact hM
    linarith [norm_gaussS_le hβ c v]
  rw [sub_zero, abs_of_pos hε] at hb
  refine lt_of_le_of_lt hb ?_
  rw [lt_div_iff₀ (by positivity)] at hεδ
  nlinarith

end QSeries.Analytic
