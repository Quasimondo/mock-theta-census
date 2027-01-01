module

public import QSeries.Analytic.BlochWigner
public import QSeries.Analytic.EulerMaclaurinOffset
public import QSeries.Analytic.QPochhammerInf
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# `(ae^{−cτ}; e^{−τ})_∞` by Euler–Maclaurin

For complex `τ` in a sector `Re τ ≥ κ|τ|`, `|a| ≤ 1`, `a ≠ 1`, `c ∈ [0, 1]` and a gap
`|1 − ae^{−yτ}| ≥ δ` for all `y ≥ 0`:

  `(ae^{−cτ}; e^{−τ})_∞ = exp(−Li₂(a)/τ + (½ − c)·log(1 − a) + E)`,
  `|E| ≤ |τ|/(12δ) + |τ|/(12κδ²)`   (`qPochhammerInf_em`).

Proof: `tendsto_eulerMaclaurin_sum` with `K = 2` for `f(y) = log(1 − ae^{−yτ})`, whose integral
over `[0, ∞)` is `−Li₂(a)/τ` (antiderivative `Li₂(ae^{−yτ})/τ`), `f′(0) = aτ/(1 − a)` and
`|f″(y)| ≤ |τ|²e^{−y·Re τ}/δ²`. Also: the series `li2` is continuous on the closed unit disc and
`d/dz Li₂(z) = Σ zⁿ/(n + 1)` with `z·Σ zⁿ/(n + 1) = −log(1 − z)` inside (`hasDerivAt_li2`,
`mul_li2D`), and `|Li₂(z)| ≤ 2|z|` on the closed disc (`norm_li2_le`).
-/

@[expose] public section

open Complex Set Filter Topology Finset MeasureTheory
open scoped Real

noncomputable section

namespace QSeries.Analytic

/-! ### The series `li2` -/

lemma qem_summable_inv_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa using this

lemma qem_tsum_inv_sq_le : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 := by
  have h := hasSum_zeta_two
  have e : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
    have := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at this
    rw [← this.tsum_eq]; congr 1; funext n; push_cast; ring_nf
  rw [e]; nlinarith [Real.pi_lt_d2, Real.pi_pos]

lemma qem_norm_term_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ (n + 1) / ((n : ℂ) + 1) ^ 2‖ ≤ ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) := by
  have h1 : ‖((n : ℂ) + 1) ^ 2‖ = ((n : ℝ) + 1) ^ 2 := by
    rw [norm_pow]; congr 1
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]; push_cast
    ring
  rw [norm_div, norm_pow, h1, pow_succ']
  have : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [mul_div_assoc, mul_one_div, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  gcongr
  calc ‖z‖ * ‖z‖ ^ n ≤ ‖z‖ * 1 := by gcongr
    _ = _ := mul_one _

lemma summable_li2 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ z ^ (n + 1) / ((n : ℂ) + 1) ^ 2 :=
  Summable.of_norm_bounded (qem_summable_inv_sq.mul_left ‖z‖) (qem_norm_term_le hz)

/-- `|Li₂(z)| ≤ 2|z|` on the closed unit disc. -/
theorem norm_li2_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖li2 z‖ ≤ 2 * ‖z‖ := by
  rw [li2]
  calc _ ≤ ∑' n : ℕ, ‖z‖ * (1 / ((n : ℝ) + 1) ^ 2) :=
        tsum_of_norm_bounded ((qem_summable_inv_sq.mul_left ‖z‖).hasSum) (qem_norm_term_le hz)
    _ = ‖z‖ * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := tsum_mul_left
    _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left qem_tsum_inv_sq_le (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- `li2` is continuous on the closed unit disc. -/
theorem continuousOn_li2 : ContinuousOn li2 (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun n ↦ (continuous_pow (n + 1)).continuousOn.div_const _)
    (qem_summable_inv_sq) fun n z hz ↦ ?_
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  exact (qem_norm_term_le hz' n).trans (by
    have := one_div_nonneg.2 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)
    nlinarith)

lemma li2_zero : li2 0 = 0 := by simp [li2]

/-- `D(z) = Σ zⁿ/(n + 1)`, the derivative of `Li₂`. -/
def li2D (z : ℂ) : ℂ := ∑' n : ℕ, z ^ n / ((n : ℂ) + 1)

lemma qem_natp1_ne (n : ℕ) : ((n : ℂ) + 1) ≠ 0 := by
  rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl]; exact_mod_cast n.succ_ne_zero

/-- `z·D(z) = −log(1 − z)` for `|z| < 1`. -/
theorem mul_li2D {z : ℂ} (hz : ‖z‖ < 1) : z * li2D z = -Complex.log (1 - z) := by
  have h := Complex.hasSum_taylorSeries_neg_log hz
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h'
  rw [← h'.tsum_eq, li2D, ← tsum_mul_left]
  congr 1; funext n
  push_cast
  rw [pow_succ']; ring

/-- `Li₂′(z) = D(z)` for `|z| < 1`. -/
theorem hasDerivAt_li2 {z : ℂ} (hz : ‖z‖ < 1) : HasDerivAt li2 (li2D z) z := by
  set r := (1 + ‖z‖) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hzr : ‖z‖ < r := by simp only [r]; linarith
  have hd : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun w : ℂ ↦ w ^ (n + 1) / ((n : ℂ) + 1) ^ 2) (y ^ n / ((n : ℂ) + 1)) y := by
    intro n y _
    refine ((hasDerivAt_pow (n + 1) y).div_const _).congr_deriv ?_
    have := qem_natp1_ne n
    push_cast; field_simp
  have hb : ∀ (n : ℕ) (y : ℂ), y ∈ Metric.ball (0 : ℂ) r → ‖y ^ n / ((n : ℂ) + 1)‖ ≤ r ^ n := by
    intro n y hy
    rw [mem_ball_zero_iff] at hy
    rw [norm_div, norm_pow]
    have h1 : 1 ≤ ‖(n : ℂ) + 1‖ := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos n
    calc ‖y‖ ^ n / ‖(n : ℂ) + 1‖ ≤ ‖y‖ ^ n / 1 := by gcongr
      _ ≤ r ^ n := by rw [div_one]; gcongr
  have := hasDerivAt_tsum_of_isPreconnected (summable_geometric_of_lt_one hr0 hr1)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hd hb
    (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hzr)) (by
      simp)
    (mem_ball_zero_iff.2 hzr)
  exact this

/-! ### Euler–Maclaurin for `log(1 − ae^{−yτ})` -/

section EM

variable {τ a : ℂ}

/-- `g(y) = ae^{−yτ}`. -/
def qemG (a τ : ℂ) (y : ℝ) : ℂ := a * cexp (-((y : ℂ) * τ))

lemma qemG_norm (a τ : ℂ) (y : ℝ) : ‖qemG a τ y‖ = ‖a‖ * Real.exp (-(y * τ.re)) := by
  rw [qemG, norm_mul, Complex.norm_exp]; congr 2; simp

lemma qemG_hasDerivAt (a τ : ℂ) (y : ℝ) :
    HasDerivAt (qemG a τ) (-τ * qemG a τ y) y := by
  have h : HasDerivAt (fun x : ℂ ↦ a * cexp (-(x * τ))) (a * (cexp (-((y : ℂ) * τ)) * (-τ)))
      (y : ℂ) := by
    have := (((hasDerivAt_id (y : ℂ)).mul_const τ).neg).cexp
    simpa using this.const_mul a
  have := h.comp_ofReal
  refine this.congr_deriv ?_
  rw [qemG]; ring

lemma qemG_re_lt (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) {y : ℝ} (hy : 0 ≤ y) :
    (qemG a τ y).re < 1 := by
  rcases hy.lt_or_eq with hy | rfl
  · have h1 : ‖qemG a τ y‖ < 1 := by
      rw [qemG_norm]
      have : Real.exp (-(y * τ.re)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      calc ‖a‖ * Real.exp (-(y * τ.re)) ≤ 1 * Real.exp (-(y * τ.re)) := by gcongr
        _ < 1 := by linarith
    exact (Complex.re_le_norm _).trans_lt h1
  · simp only [qemG, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    by_contra hc
    push Not at hc
    have hre1 : a.re ≤ 1 := (Complex.re_le_norm a).trans ha
    have hre : a.re = 1 := le_antisymm hre1 hc
    have hn := Complex.sq_norm a
    rw [Complex.normSq_apply] at hn
    have : a.im = 0 := by nlinarith [norm_nonneg a]
    exact ha1 (Complex.ext (by simp [hre]) (by simp [this]))

lemma qemG_slit (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) {y : ℝ} (hy : 0 ≤ y) :
    1 - qemG a τ y ∈ slitPlane := by
  left; simp only [sub_re, one_re]; linarith [qemG_re_lt hre ha ha1 hy]

lemma qemG_ne (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) {y : ℝ} (hy : 0 ≤ y) :
    1 - qemG a τ y ≠ 0 := slitPlane_ne_zero (qemG_slit hre ha ha1 hy)

/-- The derivatives `f, f′, f″` of `f(y) = log(1 − ae^{−yτ})`. -/
def qemD (a τ : ℂ) : ℕ → ℝ → ℂ
  | 0 => fun y ↦ Complex.log (1 - qemG a τ y)
  | 1 => fun y ↦ τ * qemG a τ y / (1 - qemG a τ y)
  | 2 => fun y ↦ -(τ ^ 2 * qemG a τ y / (1 - qemG a τ y) ^ 2)
  | _ => fun _ ↦ 0

lemma qemD_hasDerivAt (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) :
    ∀ k < 2, ∀ y : ℝ, 0 ≤ y → HasDerivAt (qemD a τ k) (qemD a τ (k + 1) y) y := by
  intro k hk y hy
  have hg := qemG_hasDerivAt a τ y
  have hne := qemG_ne hre ha ha1 hy
  interval_cases k
  · have h1 : HasDerivAt (fun y ↦ 1 - qemG a τ y) (-(-τ * qemG a τ y)) y := hg.const_sub 1
    have := h1.clog_real (qemG_slit hre ha ha1 hy)
    refine this.congr_deriv ?_
    simp only [qemD]; ring
  · have h1 : HasDerivAt (fun y ↦ 1 - qemG a τ y) (-(-τ * qemG a τ y)) y := hg.const_sub 1
    have h2 : HasDerivAt (fun y ↦ τ * qemG a τ y) (τ * (-τ * qemG a τ y)) y := hg.const_mul τ
    have := h2.div h1 hne
    refine this.congr_deriv ?_
    simp only [qemD]
    field_simp
    ring

lemma qemD_two_cont (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) :
    ContinuousOn (qemD a τ 2) (Ici 0) := by
  intro y hy
  have hc : Continuous (qemG a τ) := by unfold qemG; fun_prop
  have hne := qemG_ne hre ha ha1 (y := y) hy
  simp only [qemD]
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun y ↦ (1 - qemG a τ y) ^ 2) y :=
    (continuous_const.sub hc).pow 2 |>.continuousAt
  exact ((continuous_const.mul hc).continuousAt.div h1 (pow_ne_zero 2 hne)).neg

lemma qemG_tendsto (hre : 0 < τ.re) :
    Tendsto (fun N : ℕ ↦ qemG a τ N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [qemG_norm]
  have : Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) * τ.re))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hre)
  simpa using this.const_mul ‖a‖

/-- `∫₀^N log(1 − ae^{−yτ}) dy → −Li₂(a)/τ`. -/
lemma qem_integral (hre : 0 < τ.re) (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∫ y in (0 : ℝ)..N, qemD a τ 0 y) atTop (𝓝 (-(li2 a / τ))) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hre
  have hc : Continuous (qemG a τ) := by unfold qemG; fun_prop
  have hle : ∀ y : ℝ, 0 ≤ y → ‖qemG a τ y‖ ≤ 1 := fun y hy ↦ by
    rw [qemG_norm]
    calc ‖a‖ * Real.exp (-(y * τ.re)) ≤ 1 * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by nlinarith)
      _ = 1 := one_mul 1
  have hlt : ∀ y : ℝ, 0 < y → ‖qemG a τ y‖ < 1 := fun y hy ↦ by
    rw [qemG_norm]
    have : Real.exp (-(y * τ.re)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    calc ‖a‖ * Real.exp (-(y * τ.re)) ≤ 1 * Real.exp (-(y * τ.re)) := by gcongr
      _ < 1 := by linarith
  set G : ℝ → ℂ := fun y ↦ li2 (qemG a τ y) / τ
  have hG : ∀ N : ℕ, ∫ y in (0 : ℝ)..N, qemD a τ 0 y = G N - G 0 := by
    intro N
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (Nat.cast_nonneg N) ?_ ?_ ?_
    · refine (continuousOn_li2.comp hc.continuousOn fun y hy ↦ ?_).div_const τ
      simpa using hle y hy.1
    · intro y hy
      have hy0 : 0 < y := hy.1
      have h1 := (hasDerivAt_li2 (hlt y hy0)).comp y (qemG_hasDerivAt a τ y)
      have h2 := h1.div_const τ
      refine h2.congr_deriv ?_
      simp only [qemD]
      rw [← neg_neg (Complex.log _), ← mul_li2D (hlt y hy0)]
      field_simp
    · refine (ContinuousOn.intervalIntegrable fun y hy ↦ ?_)
      rw [Set.uIcc_of_le (Nat.cast_nonneg N)] at hy
      have h0 : (0 : ℝ) ≤ y := hy.1
      have h1 : ContinuousAt (fun y ↦ 1 - qemG a τ y) y := (continuous_const.sub hc).continuousAt
      exact (h1.clog (qemG_slit hre ha ha1 h0)).continuousWithinAt
  simp_rw [hG]
  have hG0 : G 0 = li2 a / τ := by simp [G, qemG]
  rw [hG0, show -(li2 a / τ) = 0 / τ - li2 a / τ by ring]
  refine Tendsto.sub_const ?_ _
  refine Tendsto.div_const ?_ τ
  have hcont : ContinuousAt li2 0 := by
    have : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.closedBall_mem_nhds 0 one_pos
    exact continuousOn_li2.continuousAt this
  have := hcont.tendsto.comp (qemG_tendsto (a := a) hre)
  rwa [li2_zero] at this

/-- **`(ae^{−cτ}; e^{−τ})_∞` by Euler–Maclaurin.** For `Re τ ≥ κ|τ|`, `|a| ≤ 1`, `a ≠ 1`,
`0 ≤ c ≤ 1` and `|1 − ae^{−yτ}| ≥ δ` for all `y ≥ 0`:
`(ae^{−cτ}; e^{−τ})_∞ = exp(−Li₂(a)/τ + (½ − c)log(1 − a) + E)` with
`|E| ≤ |τ|/(12δ) + |τ|/(12κδ²)`. -/
theorem qPochhammerInf_em {c κ δ : ℝ} (hκ : 0 < κ) (hτ : κ * ‖τ‖ ≤ τ.re) (hτ0 : τ ≠ 0)
    (ha : ‖a‖ ≤ 1) (ha1 : a ≠ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 - a * cexp (-((y : ℂ) * τ))‖) :
    ∃ E : ℂ, ‖E‖ ≤ ‖τ‖ / (12 * δ) + ‖τ‖ / (12 * κ * δ ^ 2) ∧
      qPochhammerInf (a * cexp (-((c : ℂ) * τ))) (cexp (-τ)) =
        cexp (-(li2 a / τ) + (1 / 2 - c) * Complex.log (1 - a) + E) := by
  have hτn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hre : 0 < τ.re := lt_of_lt_of_le (by positivity) hτ
  have hgap' : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 - qemG a τ y‖ := hgap
  -- Euler–Maclaurin
  have hM : ∀ v ∈ Icc (0 : ℝ) 1, |bernoulliFun 2 v| ≤ 1 / 6 := by
    intro v hv
    rw [bernoulliFun_two, abs_le]
    constructor <;> nlinarith [hv.1, hv.2]
  have hA : ∀ y : ℝ, 0 ≤ y → ‖qemD a τ 2 y‖ ≤ ‖τ‖ ^ 2 / δ ^ 2 * Real.exp (-(τ.re * y)) := by
    intro y hy
    simp only [qemD, norm_neg, norm_div, norm_mul, norm_pow]
    have h1 : ‖qemG a τ y‖ ≤ Real.exp (-(τ.re * y)) := by
      rw [qemG_norm]
      calc ‖a‖ * Real.exp (-(y * τ.re)) ≤ 1 * Real.exp (-(y * τ.re)) := by gcongr
        _ = _ := by rw [one_mul, mul_comm]
    have h2 : δ ^ 2 ≤ ‖1 - qemG a τ y‖ ^ 2 := by gcongr; exact hgap' y hy
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h2)]
    calc ‖τ‖ ^ 2 * ‖qemG a τ y‖ ≤ ‖τ‖ ^ 2 * Real.exp (-(τ.re * y)) := by gcongr
      _ = ‖τ‖ ^ 2 / δ ^ 2 * Real.exp (-(τ.re * y)) * δ ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have hlim : ∀ k < 2, Tendsto (fun N : ℕ ↦ qemD a τ k N) atTop (𝓝 0) := by
    intro k hk
    have hg := qemG_tendsto (a := a) hre
    interval_cases k
    · simp only [qemD]
      have h1 : Tendsto (fun N : ℕ ↦ 1 - qemG a τ N) atTop (𝓝 1) := by
        simpa using hg.const_sub 1
      have h2 : ContinuousAt Complex.log 1 := continuousAt_clog (by simp)
      have h3 := h2.tendsto.comp h1
      rw [Complex.log_one] at h3
      exact h3
    · simp only [qemD]
      have h1 : Tendsto (fun N : ℕ ↦ 1 - qemG a τ N) atTop (𝓝 1) := by
        simpa using hg.const_sub 1
      have h3 := (hg.const_mul τ).div h1 one_ne_zero
      rw [mul_zero, zero_div] at h3
      exact h3
  obtain ⟨ρ, hρ, hT⟩ := tendsto_eulerMaclaurin_sum (D := qemD a τ) (K := 2) (by norm_num)
    (a := c) ⟨hc0, hc1⟩ hre (qemD_hasDerivAt hre ha ha1) (qemD_two_cont hre ha ha1) hM hA hlim
    (qem_integral hre ha ha1)
  -- the error term
  set E : ℂ := -(((bernoulliFun 2 c / (2 : ℕ).factorial : ℝ) : ℂ) * qemD a τ 1 0) + ρ
  refine ⟨E, ?_, ?_⟩
  · have hb : |bernoulliFun 2 c / (2 : ℕ).factorial| ≤ 1 / 12 := by
      rw [abs_div, Nat.factorial_two, Nat.cast_ofNat, abs_two]
      have := hM c ⟨hc0, hc1⟩; linarith
    have hD1 : ‖qemD a τ 1 0‖ ≤ ‖τ‖ / δ := by
      simp only [qemD, norm_div, norm_mul]
      have h1 : ‖qemG a τ 0‖ ≤ 1 := by rw [qemG_norm]; simpa using ha
      rw [div_le_div_iff₀ (lt_of_lt_of_le hδ (hgap' 0 le_rfl)) hδ]
      calc ‖τ‖ * ‖qemG a τ 0‖ * δ ≤ ‖τ‖ * 1 * ‖1 - qemG a τ 0‖ := by
            gcongr; exact hgap' 0 le_rfl
        _ = _ := by ring
    have hρ' : ‖ρ‖ ≤ ‖τ‖ / (12 * κ * δ ^ 2) := by
      refine hρ.trans ?_
      rw [Nat.factorial_two, Nat.cast_ofNat]
      rw [show 1 / 6 / 2 * (‖τ‖ ^ 2 / δ ^ 2 / τ.re) = ‖τ‖ ^ 2 / (12 * δ ^ 2 * τ.re) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : ‖τ‖ ^ 2 * (12 * κ * δ ^ 2) ≤ ‖τ‖ * (12 * δ ^ 2 * τ.re) := by
        have := mul_le_mul_of_nonneg_left hτ (by positivity : (0 : ℝ) ≤ 12 * δ ^ 2 * ‖τ‖)
        nlinarith
      exact this
    calc ‖E‖ ≤ ‖((bernoulliFun 2 c / (2 : ℕ).factorial : ℝ) : ℂ) * qemD a τ 1 0‖ + ‖ρ‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ 1 / 12 * (‖τ‖ / δ) + ‖τ‖ / (12 * κ * δ ^ 2) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          gcongr
      _ = _ := by ring
  · -- the product
    have hq : ‖cexp (-τ)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using hre
    have hP := tendsto_qPochhammer_qPochhammerInf (a * cexp (-((c : ℂ) * τ))) hq
    have hfac : ∀ i : ℕ, 1 - a * cexp (-((c : ℂ) * τ)) * cexp (-τ) ^ i =
        cexp (qemD a τ 0 (i + c)) := by
      intro i
      have hy : (0 : ℝ) ≤ i + c := by positivity
      simp only [qemD]
      rw [Complex.exp_log (qemG_ne hre ha ha1 hy), qemG, ← Complex.exp_nat_mul, mul_assoc,
        ← Complex.exp_add]
      congr 3; push_cast; ring
    have hS : ∀ N : ℕ, qPochhammer (a * cexp (-((c : ℂ) * τ))) (cexp (-τ)) N =
        cexp (∑ n ∈ range N, qemD a τ 0 (n + c)) := by
      intro N
      rw [qPochhammer, Complex.exp_sum]
      exact prod_congr rfl fun i _ ↦ hfac i
    have hE := (Complex.continuous_exp.tendsto _).comp hT
    refine tendsto_nhds_unique hP ((hE.congr fun N ↦ (hS N).symm)) |>.trans ?_
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, E, bernoulliFun_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    simp only [qemD, qemG, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
    push_cast
    ring

end EM

/-! ### The distribution relation -/

/-- **Distribution relation**: for a primitive `k`-th root of unity `η` and `|y| ≤ 1`,
`Σ_{b<k} Li₂(ηᵇy) = Li₂(y^k)/k`. -/
theorem sum_li2_root_mul {η : ℂ} {k : ℕ} (hη : IsPrimitiveRoot η k) (hk : 0 < k) {y : ℂ}
    (hy : ‖y‖ ≤ 1) : ∑ b ∈ range k, li2 (η ^ b * y) = li2 (y ^ k) / k := by
  have hη1 : ‖η‖ = 1 := hη.norm'_eq_one hk.ne'
  have hb : ∀ b : ℕ, ‖η ^ b * y‖ ≤ 1 := fun b ↦ by
    rw [norm_mul, norm_pow, hη1, one_pow, one_mul]; exact hy
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set f : ℕ → ℂ := fun n ↦ (∑ b ∈ range k, (η ^ (n + 1)) ^ b) * (y ^ (n + 1) / ((n : ℂ) + 1) ^ 2)
  have hsw : ∑ b ∈ range k, li2 (η ^ b * y) = ∑' n, f n := by
    simp only [li2, f]
    rw [← Summable.tsum_finsetSum (fun b _ ↦ summable_li2 (hb b))]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n + 1) b]; ring
  have hgeo : ∀ n : ℕ, ∑ b ∈ range k, (η ^ (n + 1)) ^ b = if k ∣ n + 1 then (k : ℂ) else 0 := by
    intro n
    split_ifs with h
    · obtain ⟨m, hm⟩ := h
      rw [hm, pow_mul, hη.pow_eq_one, one_pow]; simp
    · have h1 : η ^ (n + 1) ≠ 1 := fun h1 ↦ h ((hη.pow_eq_one_iff_dvd _).1 h1)
      rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow, sub_self,
        zero_div]
  -- reindex over the multiples `n + 1 = k(m + 1)`
  set g : ℕ → ℕ := fun m ↦ k * (m + 1) - 1
  have hg : Function.Injective g := by
    intro a b hab; simp only [g] at hab
    have h1 : 1 ≤ k * (a + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : 1 ≤ k * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have : k * (a + 1) = k * (b + 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hk this; omega
  have hsupp : Function.support f ⊆ Set.range g := by
    intro n hn
    simp only [Function.mem_support, f, hgeo] at hn
    split_ifs at hn with h
    · obtain ⟨m, hm⟩ := h
      have hm0 : m ≠ 0 := by rintro rfl; omega
      refine ⟨m - 1, ?_⟩
      simp only [g]
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm0)]; omega
    · simp at hn
  rw [hsw, ← hg.tsum_eq hsupp, li2, ← tsum_div_const]
  refine tsum_congr fun m ↦ ?_
  have hgm : g m + 1 = k * (m + 1) := by
    simp only [g]; have : 1 ≤ k * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity); omega
  simp only [f, hgeo, hgm, dvd_mul_right, ite_true]
  have hc : ((g m : ℕ) : ℂ) + 1 = (k : ℂ) * ((m : ℂ) + 1) := by exact_mod_cast hgm
  rw [hc, ← pow_mul]
  have : ((m : ℂ) + 1) ≠ 0 := qem_natp1_ne m
  field_simp

/-- `Li₂(1) = π²/6`. -/
theorem li2_one : li2 1 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have h2 := Complex.ofRealCLM.hasSum h
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast] at h2
  rw [li2]
  simp only [one_pow]
  rw [h2.tsum_eq]
  push_cast; ring

end QSeries.Analytic
