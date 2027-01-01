module

public import QSeries.Analytic.LineStripExp
import Mathlib.Tactic

/-!
# The logistic integral `∫ e^{μs}/(1 + e^s) ds = π/sin πμ` along a tilted line

Let `e ∈ ℂ` with `Re e > 0` and let `μ ∈ ℂ` with `Re(μe) > 0` and `Re((μ − 1)e) < 0`. Along the
line `ℝe` through `0`:

* `integral_logistic_line`: `r ↦ e^{μre}/(1 + e^{re})·e` is integrable and
  `∫ e^{μre}/(1 + e^{re})·e dr = π/sin πμ`.

For `e = 1` and real `0 < μ < 1` this is the classical integral; for tilted `e` it holds for
complex `μ` with `Re μ` up to `> 1` (e.g. `e = e^{−iπ/4}`, `μ = 1 + a − iγ`). The proof moves the
line by `2πi` (`integral_line_sub_strip_exp`): the integrand gets the factor `e^{2πiμ}`, and the
strip contains the one pole `s = iπ` with residue `−e^{iπμ}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-- The logistic kernel `e^{μs}/(1 + e^s)`. -/
def logisticKer (μ s : ℂ) : ℂ := cexp (μ * s) / (1 + cexp s)

lemma logisticKer_add_two_pi_I (μ s : ℂ) :
    logisticKer μ (s + 2 * π * I) = cexp (2 * π * I * μ) * logisticKer μ s := by
  unfold logisticKer
  rw [Complex.exp_add s, Complex.exp_two_pi_mul_I, mul_one, mul_add, Complex.exp_add]
  ring_nf

lemma logistic_exp_eq_neg_one {s : ℂ} (h : 1 + cexp s = 0) : cexp (s - π * I) = 1 := by
  rw [Complex.exp_sub, Complex.exp_pi_mul_I, show cexp s = -1 by linear_combination h]
  norm_num

/-- On the strip `ℝe + [0, 2π]i` (`Re e > 0`) the only zero of `1 + e^s` is `s = iπ`. -/
lemma logistic_zero_strip {e : ℂ} (he : 0 < e.re) {r t : ℝ} (ht : t ∈ Icc 0 (2 * π))
    (h : 1 + cexp (r * e + t * I) = 0) : r = 0 ∧ t = π := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 (logistic_exp_eq_neg_one h)
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp at hre him
  have hr : r = 0 := by
    rcases hre with h | h
    · exact h
    · linarith
  subst hr
  simp at him
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * (2 * π) ≤ π := by nlinarith [ht.2]
    have h2 : -π ≤ (k : ℝ) * (2 * π) := by nlinarith [ht.1]
    have h3 : (k : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < k := by nlinarith
    have : k < 1 := by exact_mod_cast h3
    have : -1 < k := by exact_mod_cast h4
    omega
  subst hk0
  refine ⟨rfl, ?_⟩
  simp at him; linarith

lemma logistic_norm_exp_mul (μ e : ℂ) (r t : ℝ) :
    ‖cexp (μ * (r * e + t * I))‖ = Real.exp (r * (μ * e).re - t * μ.im) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring

/-- The bound of the logistic kernel on the strip `ℝe + [0, 2π]i`. -/
lemma logistic_bound {e μ : ℂ} (he : 0 < e.re) (h1 : 0 < (μ * e).re)
    (h2 : ((μ - 1) * e).re < 0) :
    ∃ C κ R₀ : ℝ, 0 < κ ∧ ∀ r : ℝ, R₀ ≤ |r| → ∀ t ∈ Icc 0 (2 * π),
      ‖logisticKer μ ((0 : ℂ) + r * e + t * I)‖ ≤ C * Real.exp (-(κ * |r|)) := by
  set M := Real.exp (2 * π * |μ.im|)
  set κ := min (μ * e).re (-((μ - 1) * e).re)
  have hκ : 0 < κ := lt_min h1 (by linarith)
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨2 * M, κ, Real.log 2 / e.re, hκ, fun r hr t ht ↦ ?_⟩
  rw [zero_add]
  have hM : Real.exp (-(t * μ.im)) ≤ M := by
    apply Real.exp_le_exp.2
    have : |t * μ.im| ≤ 2 * π * |μ.im| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    linarith [neg_abs_le (t * μ.im)]
  have hes : ‖cexp (r * e + t * I)‖ = Real.exp (r * e.re) := by
    rw [Complex.norm_exp]; simp
  have hrl : Real.log 2 ≤ |r| * e.re := by
    rwa [div_le_iff₀ he] at hr
  unfold logisticKer
  rw [norm_div, logistic_norm_exp_mul, show r * (μ * e).re - t * μ.im =
    r * (μ * e).re + -(t * μ.im) by ring, Real.exp_add]
  rcases le_or_gt 0 r with h0 | h0
  · rw [abs_of_nonneg h0] at hrl ⊢
    have hE : 2 ≤ Real.exp (r * e.re) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.2 hrl
    have hden : Real.exp (r * e.re) / 2 ≤ ‖1 + cexp (r * e + t * I)‖ := by
      have := norm_sub_norm_le (cexp (r * e + t * I)) (-1)
      rw [hes, sub_neg_eq_add, add_comm] at this
      simp at this; linarith
    have hpos : 0 < Real.exp (r * e.re) / 2 := by positivity
    rw [div_le_iff₀ (hpos.trans_le hden)]
    have hk : (μ * e).re = ((μ - 1) * e).re + e.re := by simp [sub_mul]
    have hκ2 : κ ≤ -((μ - 1) * e).re := min_le_right _ _
    calc Real.exp (r * (μ * e).re) * Real.exp (-(t * μ.im))
        ≤ Real.exp (r * (μ * e).re) * M := by gcongr
      _ = 2 * M * Real.exp (r * ((μ - 1) * e).re) * (Real.exp (r * e.re) / 2) := by
          rw [hk, mul_add, Real.exp_add]; ring
      _ ≤ 2 * M * Real.exp (-(κ * r)) * ‖1 + cexp (r * e + t * I)‖ := by
          gcongr
          nlinarith
  · rw [abs_of_neg h0] at hrl ⊢
    have hE : Real.exp (r * e.re) ≤ 1 / 2 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
      apply Real.exp_le_exp.2
      rw [one_div, Real.log_inv]; linarith
    have hden : 1 / 2 ≤ ‖1 + cexp (r * e + t * I)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-cexp (r * e + t * I))
      rw [norm_neg, hes, sub_neg_eq_add] at this
      simp at this; linarith
    rw [div_le_iff₀ (by linarith)]
    have hκ1 : κ ≤ (μ * e).re := min_le_left _ _
    calc Real.exp (r * (μ * e).re) * Real.exp (-(t * μ.im))
        ≤ Real.exp (r * (μ * e).re) * M := by gcongr
      _ ≤ Real.exp (-(κ * -r)) * M := by
          gcongr
          nlinarith
      _ = 2 * M * Real.exp (-(κ * -r)) * (1 / 2) := by ring
      _ ≤ 2 * M * Real.exp (-(κ * -r)) * ‖1 + cexp (r * e + t * I)‖ := by gcongr

lemma logistic_not_int {e μ : ℂ} (he : 0 < e.re) (h1 : 0 < (μ * e).re)
    (h2 : ((μ - 1) * e).re < 0) : Complex.sin (π * μ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hμ : μ = k := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    apply mul_left_cancel₀ hpi; rw [hk]; ring
  subst hμ
  have a1 : 0 < (k : ℝ) * e.re := by simpa using h1
  have a2 : ((k : ℝ) - 1) * e.re < 0 := by simpa [sub_mul] using h2
  have b1 : (0 : ℝ) < k := pos_of_mul_pos_left a1 he.le
  have b2 : (k : ℝ) - 1 < 0 := by nlinarith
  have : (0 : ℤ) < k := by exact_mod_cast b1
  have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  omega

/-- **The logistic integral along a tilted line**: for `Re e > 0`, `Re(μe) > 0` and
`Re((μ − 1)e) < 0`, `r ↦ e^{μre}/(1 + e^{re})·e` is integrable with integral `π/sin πμ`. -/
theorem integral_logistic_line {e μ : ℂ} (he : 0 < e.re) (h1 : 0 < (μ * e).re)
    (h2 : ((μ - 1) * e).re < 0) :
    Integrable (fun r : ℝ ↦ logisticKer μ (r * e) * e) ∧
      ∫ r : ℝ, logisticKer μ (r * e) * e = π / Complex.sin (π * μ) := by
  have hpi := Real.pi_pos
  have hwe : 0 < (I / e).im := by
    have he0 : e ≠ 0 := fun h ↦ by simp [h] at he
    rw [Complex.div_im]; simp
    exact div_pos he (Complex.normSq_pos.2 he0)
  obtain ⟨C, κ, R₀, hκ, hb⟩ := logistic_bound he h1 h2
  have hpole : (0 : ℂ) + ((0 : ℝ) : ℂ) * e + ((π : ℝ) : ℂ) * I = π * I := by simp
  -- the derivative of `1 + e^s` at `iπ`
  have hD : HasDerivAt (fun s ↦ 1 + cexp s) (-1) (π * I) := by
    have := (Complex.hasDerivAt_exp (π * I)).const_add 1
    rwa [Complex.exp_pi_mul_I] at this
  have hD0 : 1 + cexp (π * I) = 0 := by simp [Complex.exp_pi_mul_I]
  have hne : ∀ᶠ s in 𝓝[≠] (π * I), 1 + cexp s ≠ 0 := by
    filter_upwards [hD.eventually_ne (by norm_num)] with s hs
    simpa only [hD0] using hs
  have hres : Tendsto (fun s ↦ (s - π * I) * logisticKer μ s) (𝓝[≠] (π * I))
      (𝓝 (-cexp (π * I * μ))) := by
    have hsl := hD.tendsto_slope
    have hsl2 : Tendsto (fun s ↦ (1 + cexp s) / (s - π * I)) (𝓝[≠] (π * I)) (𝓝 (-1)) := by
      refine hsl.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [slope_def_field]; simp only [hD0, sub_zero]
    have hinv := hsl2.inv₀ (by norm_num)
    have hexp : Tendsto (fun s ↦ cexp (μ * s)) (𝓝[≠] (π * I)) (𝓝 (cexp (μ * (π * I)))) :=
      ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _).mono_left
        nhdsWithin_le_nhds
    have := hexp.mul hinv
    rw [show cexp (μ * (π * I)) * (-1)⁻¹ = -cexp (π * I * μ) by ring_nf] at this
    refine this.congr' ?_
    filter_upwards [hne, self_mem_nhdsWithin] with s hs hs2
    have hs3 : s - π * I ≠ 0 := sub_ne_zero.2 hs2
    unfold logisticKer
    field_simp
  obtain ⟨i0, -, hsub⟩ := integral_line_sub_strip_exp (f := logisticKer μ) (g := 0) (e := e)
    (w := I) (c := -cexp (π * I * μ)) (T := 2 * π) (rp := 0) (tp := π) (C := C) (κ := κ)
    (R₀ := R₀) hwe hpi (by linarith) hκ
    (fun r t ht hn ↦ by
      have h1e : 1 + cexp ((0 : ℂ) + r * e + t * I) ≠ 0 := by
        intro h0
        rw [zero_add] at h0
        obtain ⟨rfl, rfl⟩ := logistic_zero_strip he ht h0
        exact hn rfl
      unfold logisticKer
      exact ((Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
        _).div ((differentiable_const _).add Complex.differentiable_exp _) h1e)
    (by
      rw [hpole]
      filter_upwards [hne] with s hs
      unfold logisticKer
      exact ((Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id))
        _).div ((differentiable_const _).add Complex.differentiable_exp _) hs)
    (by rw [hpole]; exact hres) hb
  simp only [zero_add] at i0 hsub
  have hshift : ∫ r : ℝ, logisticKer μ (((2 * π : ℝ) : ℂ) * I + r * e) * e =
      cexp (2 * π * I * μ) * ∫ r : ℝ, logisticKer μ (r * e) * e := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    rw [show ((2 * π : ℝ) : ℂ) * I + r * e = r * e + 2 * π * I by push_cast; ring,
      logisticKer_add_two_pi_I]
    ring
  rw [hshift] at hsub
  refine ⟨i0, ?_⟩
  set A := ∫ r : ℝ, logisticKer μ (r * e) * e
  have hs := logistic_not_int he h1 h2
  have hsin : Complex.sin (π * μ) * (2 * I) = cexp (π * I * μ) - cexp (-(π * I * μ)) := by
    rw [Complex.sin]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hE : cexp (2 * π * I * μ) = cexp (π * I * μ) * cexp (π * I * μ) := by
    rw [← Complex.exp_add]; ring_nf
  have hEi : cexp (π * I * μ) * cexp (-(π * I * μ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hA : A * (cexp (π * I * μ) - cexp (-(π * I * μ))) = 2 * π * I := by
    have h3 : A - cexp (2 * π * I * μ) * A = 2 * π * I * -cexp (π * I * μ) := hsub
    rw [hE] at h3
    linear_combination (-cexp (-(π * I * μ))) * h3 + (2 * π * I - A * cexp (π * I * μ)) * hEi
  rw [eq_div_iff hs]
  have hI : (2 : ℂ) * I ≠ 0 := by simp
  apply mul_right_cancel₀ hI
  rw [mul_assoc, hsin, hA]; ring

end QSeries.Analytic
