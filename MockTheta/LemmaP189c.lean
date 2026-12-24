module

public import MockTheta.LemmaP184
public import MockTheta.LemmaP185
public import MockTheta.LemmaP187c
public import MockTheta.LemmaP188
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
# v189: Lemma P189 (c), `g₁(τ) = e^{π²/(20τ)}((2/√5)^{1/2} + O(t))` for `|σ| ≤ 1`

Lemma P184 is first proved again on the line `ℝ + iL`, `L = log φ` (each term of the series is a
Gaussian integral on a shifted line, so no contour shift is needed). On that line `|w| = 1/φ`
for `w = e^{iũ}`, and Lemma P185 (b) writes the integrand as
`e^{π²/(20τ)}·A(v, τ)·e^{Ψ(v)/τ}` with `Ψ(v) = Φ₁(v + iL) − π²/20` and
`A = a₁·e^{R}`, `|A − a₁| ≤ K|τ|`. Lemma P187 (c) gives `Re(Ψ(v)/τ) ≤ −0.07v²/|τ|` on
`|v| ≤ 1` and `≤ −v²/(75|τ|)` everywhere; Lemma P188 on `[−1, 1]` gives the main term, and the
rest of the line is `O(|τ|^{3/2})`. The constant is
`(2πτ)^{−1/2}(2πτ/β)^{1/2}a₁(0) = (φ/(1 + φ/2))^{1/2} = (2/√5)^{1/2}`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.V189

lemma gauss_line {τ : ℂ} (hτ : 0 < τ.re) (n : ℕ) (L : ℝ) :
    (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, cexp (-(1 / (2 * τ)) * v ^ 2 + (I * ((n : ℂ) + 1 / 2) - I * L / τ) * v +
        ((L : ℂ) ^ 2 / (2 * τ) - ((n : ℂ) + 1 / 2) * L)) =
      cexp (-τ * ((n : ℂ) * (n + 1) / 2)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  rw [integral_cexp_quadratic hb]
  have h2 : (π : ℂ) / -(-(1 / (2 * τ))) = 2 * π * τ := by field_simp
  have hx : (2 * π * τ : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  rw [h2, mul_right_comm, ← mul_assoc, ← cpow_add _ _ hx]
  norm_num
  rw [← Complex.exp_add]
  congr 1
  field_simp
  ring_nf
  rw [I_sq]; ring


/-- Lemma P184 on the line `ℝ + iL`, `L > 0`: `g_c(τ) = (2πτ)^{−1/2}e^{τ/8}·∫_ℝ`
`e^{iũ/2}·e^{−ũ²/(2τ)}/(c·e^{iũ}; Q)_∞ dv`, `ũ = v + iL`. Proved like P184, with the
Gaussian integral on the line, so no contour shift is needed. It needs of `c` only
`‖c‖·e^{−L} < 1`. -/
theorem gc_eq_integral_line' {c τ : ℂ} {L : ℝ} (hc : ‖c‖ * Real.exp (-L) < 1) (hτ : 0 < τ.re) :
    gc c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * cexp (-2 * τ) ^ k))⁻¹ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set Q := cexp (-2 * τ)
  set z := c * Real.exp (-L)
  have hQ : ‖Q‖ < 1 := norm_Q_lt hτ
  have hz : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hc
  set B := Real.exp (‖Q‖ / (1 - ‖Q‖) ^ 2)
  have hw : ∀ v : ℝ, c * cexp (I * (v + L * I)) = z * cexp (I * v) := fun v ↦ by
    simp only [z]
    rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ∀ v : ℝ, ‖z * cexp (I * v)‖ = ‖z‖ := fun v ↦ by
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hin : ∀ v : ℝ, (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * Q ^ k))⁻¹ =
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n := fun v ↦ by
    have hz' : ‖z * cexp (I * v)‖ < 1 := by rw [hwn]; exact hz
    have hp := MockTheta.V210.hasProd_q hz' hQ
    simp_rw [hw v]
    rw [hp.tprod_eq]
    exact (hasSum_euler hQ hz' hp).tsum_eq.symm
  simp_rw [hin]
  set a : ℕ → ℂ := fun n ↦ c ^ n / pochQ Q n
  set F : ℕ → ℝ → ℂ := fun n v ↦ a n * cexp (-(1 / (2 * τ)) * v ^ 2 +
    (I * ((n : ℂ) + 1 / 2) - I * L / τ) * v + ((L : ℂ) ^ 2 / (2 * τ) - ((n : ℂ) + 1 / 2) * L))
  have hF : ∀ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
      ∑' n : ℕ, (z * cexp (I * v)) ^ n / pochQ Q n = ∑' n, F n v := fun v ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F, a, z]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    rw [show ∀ x y w p : ℂ, cexp x * cexp y * (c ^ n * cexp w * cexp p / pochQ Q n) =
        c ^ n / pochQ Q n * cexp (x + y + w + p) from fun x y w p ↦ by
          simp only [Complex.exp_add]; ring]
    congr 2
    field_simp
    ring_nf
    rw [I_sq]; push_cast; ring
  simp_rw [hF]
  have hb : (-(1 / (2 * τ))).re < 0 := by
    have := MockTheta.V210.inv_re_pos hτ
    rw [neg_re, show 1 / (2 * τ) = (1 / 2 : ℂ) * (1 / τ) by field_simp, mul_re]
    simp only [div_ofNat_re, one_re, div_ofNat_im, one_im, zero_div, zero_mul, sub_zero]
    linarith
  have hFi : ∀ n, Integrable (F n) := fun n ↦
    (integrable_cexp_quadratic' hb _ _).const_mul (a n)
  set G : ℝ → ℂ := fun v ↦ cexp (-(1 / (2 * τ)) * v ^ 2 + (-(I * L / τ)) * v +
    (L : ℂ) ^ 2 / (2 * τ))
  have hGi : Integrable G := integrable_cexp_quadratic' hb _ _
  have hnF : ∀ n v, ‖F n v‖ = ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) * ‖G v‖ := fun n v ↦ by
    have e : F n v = a n * cexp (I * ((n : ℂ) + 1 / 2) * v - ((n : ℂ) + 1 / 2) * L) * G v := by
      simp only [F, G, mul_assoc, ← Complex.exp_add]; congr 2; ring
    rw [e, norm_mul, norm_mul, Complex.norm_exp]
    congr 3
    simp
  have ha : ∀ n, ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) ≤
      B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := fun n ↦ by
    simp only [a]; rw [div_eq_mul_inv, norm_mul, norm_pow]
    have h1 : Real.exp (-((n + 1 / 2) * L)) = Real.exp (-L / 2) * Real.exp (-L) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [h1]
    calc ‖c‖ ^ n * ‖(pochQ Q n)⁻¹‖ * (Real.exp (-L / 2) * Real.exp (-L) ^ n)
        ≤ ‖c‖ ^ n * B * (Real.exp (-L / 2) * Real.exp (-L) ^ n) := by
          gcongr; exact norm_inv_pochQ_le hQ n
      _ = B * Real.exp (-L / 2) * (‖c‖ * Real.exp (-L)) ^ n := by rw [mul_pow]; ring
  have hsa : Summable fun n ↦ ‖a n‖ * Real.exp (-((n + 1 / 2) * L)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) ha
      ((summable_geometric_of_lt_one (by positivity) hc).mul_left _)
  have hsum : Summable fun n ↦ ∫ v, ‖F n v‖ := by
    simp_rw [hnF, integral_const_mul]
    exact hsa.mul_right _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum, gc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [F]
  rw [integral_const_mul, mul_left_comm, gauss_line hτ n L]
  simp only [a]
  ring

/-- `gc_eq_integral_line'` for `‖c‖ ≤ 1` and `L > 0`. -/
theorem gc_eq_integral_line {c τ : ℂ} {L : ℝ} (hc : ‖c‖ ≤ 1) (hτ : 0 < τ.re) (hL : 0 < L) :
    gc c τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      ∫ v : ℝ, cexp (I * (v + L * I) / 2) * cexp (-(v + L * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + L * I)) * cexp (-2 * τ) ^ k))⁻¹ :=
  gc_eq_integral_line' (calc ‖c‖ * Real.exp (-L) ≤ 1 * Real.exp (-L) := by gcongr
    _ < 1 := by rw [one_mul]; exact Real.exp_lt_one_iff.2 (by linarith)) hτ


/-- `ũ = x + iL`, `L = log φ`. -/
def uL (x : ℂ) : ℂ := x + Real.log goldenRatio * I

/-- `Ψ(x) = Φ₁(x + iL) − π²/20`. -/
def Psi1 (x : ℂ) : ℂ := V210.Phi (uL x) - π ^ 2 / 20

/-- `a₁(x) = e^{iũ/2}(1 − e^{iũ})^{−1/2}`, `ũ = x + iL`. -/
def a1 (x : ℂ) : ℂ := cexp (I * uL x / 2 - Complex.log (1 - cexp (I * uL x)) / 2)

/-- `A(v, τ) = e^{iũ/2}·e^{log 1/(w; Q)_∞ − Li₂(w)/(2τ)}`, `w = e^{iũ}`. -/
def A1 (v : ℝ) (τ : ℂ) : ℂ :=
  cexp (I * uL v / 2 + V210.logPoch (cexp (I * uL v)) τ - V210.Li2 (cexp (I * uL v)) / (2 * τ))

lemma L_pos : 0 < Real.log goldenRatio := Real.log_pos one_lt_goldenRatio

lemma norm_wL (v : ℝ) : ‖cexp (I * uL v)‖ = Real.exp (-Real.log goldenRatio) := by
  rw [Complex.norm_exp]; congr 1; simp [uL]

lemma norm_wL_lt (v : ℝ) : ‖cexp (I * uL v)‖ < 1 := by
  rw [norm_wL]; exact Real.exp_lt_one_iff.2 (by linarith [L_pos])

/-- The integrand on `ℝ + iL` factors as `e^{π²/(20τ)}·A(v, τ)·e^{Ψ(v)/τ}`. -/
lemma integrand_eq {τ : ℂ} (hτ : 0 < τ.re) (v : ℝ) :
    cexp (I * (v + Real.log goldenRatio * I) / 2) *
        cexp (-(v + Real.log goldenRatio * I) ^ 2 / (2 * τ)) *
        (∏' k : ℕ, (1 - 1 * cexp (I * (v + Real.log goldenRatio * I)) * cexp (-2 * τ) ^ k))⁻¹ =
      cexp (π ^ 2 / (20 * τ)) * (A1 v τ * cexp (Psi1 v / τ)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hp := V210.hasProd_q (norm_wL_lt v) (norm_Q_lt hτ)
  simp only [one_mul]
  change _ * _ * (∏' k : ℕ, (1 - cexp (I * uL v) * cexp (-2 * τ) ^ k))⁻¹ = _
  rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]
  change _ = _ * (_ * cexp ((V210.Phi (uL v) - π ^ 2 / 20) / τ))
  simp only [A1, V210.Phi, ← Complex.exp_add]
  congr 1
  simp only [V210.logPoch, uL]
  field_simp
  ring


/-- `r = e^{−L} = 1/φ`, the radius of `w` on the line. -/
def rL : ℝ := Real.exp (-Real.log goldenRatio)

lemma rL_pos : 0 < rL := Real.exp_pos _

lemma rL_lt_one : rL < 1 := Real.exp_lt_one_iff.2 (by linarith [L_pos])

lemma A1_eq {τ : ℂ} (hτ : τ ∈ Sec) (v : ℝ) :
    A1 v τ = a1 v * cexp (Rrem (cexp (I * uL v)) τ) := by
  rw [A1, logPoch_formula hτ (norm_wL_lt v), a1, ← Complex.exp_add]
  congr 1; ring

lemma one_sub_wL (v : ℝ) : 1 - rL ≤ ‖1 - cexp (I * uL v)‖ := by
  have := norm_sub_norm_le (1 : ℂ) (cexp (I * uL v))
  rw [norm_one, norm_wL] at this; exact this

/-- `|a₁(v)| ≤ (1 − r)^{−1/2}` on the line. -/
lemma norm_a1_le (v : ℝ) : ‖a1 v‖ ≤ Real.exp (-Real.log (1 - rL) / 2) := by
  rw [a1, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (I * uL v / 2).re = -Real.log goldenRatio / 2 := by simp [uL]
  have h2 : (Complex.log (1 - cexp (I * uL v)) / 2).re =
      Real.log ‖1 - cexp (I * uL v)‖ / 2 := by
    simp [Complex.log_re]
  rw [Complex.sub_re, h1, h2]
  have h3 : Real.log (1 - rL) ≤ Real.log ‖1 - cexp (I * uL v)‖ :=
    Real.log_le_log (by linarith [rL_lt_one]) (one_sub_wL v)
  linarith [L_pos]

lemma norm_R_le {τ : ℂ} (hτ : τ ∈ Sec) (v : ℝ) :
    ‖Rrem (cexp (I * uL v)) τ‖ ≤ 16 / (3 * (1 - rL)) * ‖τ‖ := by
  have hr := rL_lt_one
  have hw1 : cexp (I * uL v) ≠ 1 := fun h ↦ by
    have := norm_wL_lt v; rw [h, norm_one] at this; exact lt_irrefl _ this
  refine (norm_Rrem_le hτ (norm_wL_lt v).le hw1).trans ?_
  rw [div_le_iff₀ (by have := one_sub_wL v; nlinarith)]
  have := one_sub_wL v
  have : 16 / (3 * (1 - rL)) * ‖τ‖ * (3 * ‖1 - cexp (I * uL v)‖) ≥
      16 / (3 * (1 - rL)) * ‖τ‖ * (3 * (1 - rL)) := by gcongr
  rw [ge_iff_le, show 16 / (3 * (1 - rL)) * ‖τ‖ * (3 * (1 - rL)) = 16 * ‖τ‖ by
    field_simp] at this
  exact this

lemma norm_R_le_const {τ : ℂ} (hτ : τ ∈ Sec) (ht : τ.re ≤ 2 * Real.log goldenRatio) (v : ℝ) :
    ‖Rrem (cexp (I * uL v)) τ‖ ≤ 16 / 3 :=
  norm_Rrem_le_const hτ (by rw [norm_wL]; exact Real.exp_le_exp.2 (by linarith))

/-- `‖e^R − 1‖ ≤ ‖R‖e^{‖R‖}`. -/
lemma norm_exp_sub_one_le' (w : ℂ) : ‖cexp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  simpa using h

lemma norm_A1_sub_le {τ : ℂ} (hτ : τ ∈ Sec) (ht : τ.re ≤ 2 * Real.log goldenRatio) (v : ℝ) :
    ‖A1 v τ - a1 v‖ ≤ Real.exp (-Real.log (1 - rL) / 2) *
      (16 / (3 * (1 - rL)) * Real.exp (16 / 3)) * ‖τ‖ := by
  rw [A1_eq hτ, show a1 v * cexp (Rrem (cexp (I * uL v)) τ) - a1 v =
    a1 v * (cexp (Rrem (cexp (I * uL v)) τ) - 1) by ring, norm_mul, mul_assoc]
  have hr := rL_lt_one
  gcongr
  · exact norm_a1_le v
  · refine (norm_exp_sub_one_le' _).trans ?_
    calc _ ≤ 16 / (3 * (1 - rL)) * ‖τ‖ * Real.exp (16 / 3) := by
          gcongr
          · exact norm_R_le hτ v
          · exact norm_R_le_const hτ ht v
      _ = _ := by ring

lemma norm_A1_le {τ : ℂ} (hτ : τ ∈ Sec) (ht : τ.re ≤ 2 * Real.log goldenRatio) (v : ℝ) :
    ‖A1 v τ‖ ≤ Real.exp (-Real.log (1 - rL) / 2) * Real.exp (16 / 3) := by
  rw [A1_eq hτ, norm_mul, Complex.norm_exp]
  gcongr
  · exact norm_a1_le v
  · exact (Complex.re_le_norm _).trans (norm_R_le_const hτ ht v)


lemma uL_im (x : ℂ) : (uL x).im = x.im + Real.log goldenRatio := by simp [uL]

lemma ev_uL : ∀ᶠ x in 𝓝 (0 : ℂ), 0 < (uL x).im := by
  have h : Tendsto (fun x : ℂ ↦ (uL x).im) (𝓝 0) (𝓝 (Real.log goldenRatio)) := by
    have : Continuous fun x : ℂ ↦ (uL x).im := by
      simp only [uL_im]; fun_prop
    simpa [uL_im] using this.tendsto 0
  exact h.eventually (lt_mem_nhds L_pos)

lemma hasDerivAt_Psi1 {x : ℂ} (hx : 0 < (uL x).im) : HasDerivAt Psi1 (Phi1' (uL x)) x :=
  ((hasDerivAt_Phi hx).comp_add_const x _).sub_const _

lemma differentiableAt_a1 {x : ℂ} (hx : 0 < (uL x).im) : DifferentiableAt ℂ a1 x := by
  have h1 : DifferentiableAt ℂ (fun x ↦ 1 - cexp (I * uL x)) x := by
    simp only [uL]; fun_prop
  have h2 := (h1.clog (one_sub_mem_slitPlane hx)).div_const 2
  have h3 : DifferentiableAt ℂ (fun x ↦ I * uL x / 2) x := by simp only [uL]; fun_prop
  exact (h3.sub h2).cexp

lemma analyticAt_Psi1 : AnalyticAt ℂ Psi1 0 :=
  analyticAt_iff_eventually_differentiableAt.2
    (ev_uL.mono fun _ hx ↦ (hasDerivAt_Psi1 hx).differentiableAt)

lemma analyticAt_a1 : AnalyticAt ℂ a1 0 :=
  analyticAt_iff_eventually_differentiableAt.2 (ev_uL.mono fun _ hx ↦ differentiableAt_a1 hx)

lemma uL_real_im (v : ℝ) : 0 < (uL v).im := by rw [uL_im]; simpa using L_pos

lemma continuous_Psi1_real : Continuous fun v : ℝ ↦ Psi1 v :=
  continuous_iff_continuousAt.2 fun v ↦
    (hasDerivAt_Psi1 (uL_real_im v)).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma continuous_a1_real : Continuous fun v : ℝ ↦ a1 v :=
  continuous_iff_continuousAt.2 fun v ↦
    (differentiableAt_a1 (uL_real_im v)).continuousAt.comp Complex.continuous_ofReal.continuousAt

lemma Psi1_zero : Psi1 0 = 0 := by
  have h := (lemmaP187_c (s := 0) (by simp)).2.2.2.1
  simp only [Psi1, uL, zero_add]; rw [h]; ring

lemma Psi1_eq : Psi1 = fun x ↦ V210.Phi (x + Real.log goldenRatio * I) - π ^ 2 / 20 := rfl

lemma deriv_Psi1_zero : deriv Psi1 0 = 0 := by
  have h := (lemmaP187_c (s := 0) (by simp)).2.2.2.2.1
  have h' : HasDerivAt V210.Phi 0 (0 + Real.log goldenRatio * I) := by rw [zero_add]; exact h
  rw [Psi1_eq]
  exact ((h'.comp_add_const 0 _).sub_const _).deriv

lemma deriv2_Psi1_zero : deriv (deriv Psi1) 0 = -(1 + goldenRatio / 2) := by
  have h := (lemmaP187_c (s := 0) (by simp)).2.2.2.2.2
  have h' : HasDerivAt Phi1' (-(1 + goldenRatio / 2)) (0 + Real.log goldenRatio * I) := by
    rw [zero_add]; exact h
  have he : deriv Psi1 =ᶠ[𝓝 0] fun x ↦ Phi1' (x + Real.log goldenRatio * I) :=
    ev_uL.mono fun x hx ↦ (hasDerivAt_Psi1 hx).deriv
  rw [he.deriv_eq]
  exact (h'.comp_add_const 0 _).deriv


lemma re_Psi1_div_le {τ : ℂ} (ht : 0 < τ.re) (him : |τ.im| ≤ τ.re) {c v : ℝ}
    (hF : Fc (-(τ.im / τ.re)) v ≤ π ^ 2 / 20 - c * v ^ 2) (hc : 0 ≤ c) :
    (Psi1 v / τ).re ≤ -(c / 2) * v ^ 2 / ‖τ‖ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at ht
  have hn : 0 < ‖τ‖ := norm_pos_iff.2 hτ0
  have hn2 : ‖τ‖ ≤ 2 * τ.re := by
    have := Complex.norm_le_abs_re_add_abs_im τ
    rw [abs_of_pos ht] at this; linarith
  set P := V210.Phi (uL v)
  have hre : (Psi1 v).re = P.re - π ^ 2 / 20 := by
    simp only [Psi1, P, Complex.sub_re]; norm_cast
  have him' : (Psi1 v).im = P.im := by
    simp only [Psi1, P, Complex.sub_im]; norm_cast; simp
  have hF' : τ.re * P.re + τ.im * P.im ≤ τ.re * (π ^ 2 / 20) - c * τ.re * v ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hF ht.le
    simp only [Fc] at h
    change τ.re * (P.re - -(τ.im / τ.re) * P.im) ≤ _ at h
    have e : τ.re * (P.re - -(τ.im / τ.re) * P.im) = τ.re * P.re + τ.im * P.im := by
      field_simp; ring
    linarith
  rw [Complex.div_re, hre, him', Complex.normSq_eq_norm_sq, ← add_div]
  have key : (P.re - π ^ 2 / 20) * τ.re + P.im * τ.im ≤ -(c * τ.re * v ^ 2) := by linarith
  calc _ ≤ -(c * τ.re * v ^ 2) / ‖τ‖ ^ 2 := by gcongr
    _ ≤ -(c / 2) * v ^ 2 / ‖τ‖ := by
      rw [div_le_div_iff₀ (by positivity) hn]
      have : 0 ≤ c * v ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hn2 (mul_nonneg this hn.le)]

lemma sigma_abs {τ : ℂ} (ht : 0 < τ.re) (him : |τ.im| ≤ τ.re) : |-(τ.im / τ.re)| ≤ 1 := by
  rw [abs_neg, abs_div, abs_of_pos ht, div_le_one ht]; exact him

lemma re_Psi1_near {τ : ℂ} (ht : 0 < τ.re) (him : |τ.im| ≤ τ.re) {v : ℝ} (hv : |v| ≤ 1) :
    (Psi1 v / τ).re ≤ -0.07 * v ^ 2 / ‖τ‖ := by
  have h := re_Psi1_div_le ht him ((lemmaP187_c (sigma_abs ht him)).1 v hv) (by norm_num)
  convert h using 3; norm_num

lemma re_Psi1_all {τ : ℂ} (ht : 0 < τ.re) (him : |τ.im| ≤ τ.re) (v : ℝ) :
    (Psi1 v / τ).re ≤ -(1 / 75) * v ^ 2 / ‖τ‖ := by
  have hP := lemmaP187_c (sigma_abs ht him)
  have hF : Fc (-(τ.im / τ.re)) v ≤ π ^ 2 / 20 - 2 / 75 * v ^ 2 := by
    have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rcases le_or_gt |v| 1 with h1 | h1
    · have := hP.1 v h1; nlinarith [sq_nonneg v]
    rcases le_or_gt |v| 3 with h3 | h3
    · have := hP.2.1 v h1.le h3
      have : |v| ^ 2 ≤ 9 := by nlinarith [abs_nonneg v]
      nlinarith
    · have := hP.2.2.1 v h3.le; nlinarith [sq_nonneg v]
  have h := re_Psi1_div_le ht him hF (by norm_num)
  convert h using 3; norm_num


lemma continuousOn_logPoch {τ : ℂ} (hτ : 0 < τ.re) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ContinuousOn (fun w ↦ V210.logPoch w τ) (Metric.closedBall 0 ρ) := by
  have hQ := norm_Q_lt hτ
  set Q := cexp (-2 * τ)
  have hb : ∀ m : ℕ, 1 - ‖Q‖ ≤ ‖1 - Q ^ (m + 1)‖ := fun m ↦ by
    have h1 := norm_sub_norm_le (1 : ℂ) (Q ^ (m + 1))
    rw [norm_one, norm_pow] at h1
    have : ‖Q‖ ^ (m + 1) ≤ ‖Q‖ := pow_le_of_le_one (norm_nonneg _) hQ.le (by omega)
    linarith
  refine continuousOn_tsum (u := fun m ↦ ρ ^ (m + 1) / (1 - ‖Q‖))
    (fun m ↦ by fun_prop) ?_ (fun m w hw ↦ ?_)
  · exact ((summable_geometric_of_lt_one hρ0 hρ).mul_left ρ).div_const (1 - ‖Q‖) |>.congr
      fun m ↦ by ring
  · rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [norm_div, norm_mul, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(m : ℂ) + 1‖ := by
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos m
    have h2 : 0 < 1 - ‖Q‖ := by linarith
    calc ‖w‖ ^ (m + 1) / (‖(m : ℂ) + 1‖ * ‖1 - Q ^ (m + 1)‖)
        ≤ ρ ^ (m + 1) / (1 * (1 - ‖Q‖)) := by gcongr; exact hb m
      _ = _ := by rw [one_mul]

lemma continuous_A1 {τ : ℂ} (hτ : 0 < τ.re) : Continuous fun v : ℝ ↦ A1 v τ := by
  have hw : Continuous fun v : ℝ ↦ cexp (I * uL v) := by simp only [uL]; fun_prop
  have h1 : Continuous fun v : ℝ ↦ V210.logPoch (cexp (I * uL v)) τ :=
    (continuousOn_logPoch hτ rL_pos.le rL_lt_one).comp_continuous hw fun v ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, norm_wL]; rfl
  have h2 : Continuous fun v : ℝ ↦ V210.Li2 (cexp (I * uL v)) :=
    continuous_iff_continuousAt.2 fun v ↦
      (hasDerivAt_Li2_exp (uL_real_im v)).continuousAt.comp (x := v) (f := fun v : ℝ ↦ uL v)
        (by simp only [uL]; fun_prop : Continuous fun v : ℝ ↦ uL v).continuousAt
  have h3 : Continuous fun v : ℝ ↦ I * uL v / 2 := by simp only [uL]; fun_prop
  exact ((h3.add h1).sub (h2.div_const _)).cexp


lemma rL_eq : rL = goldenRatio⁻¹ := by
  rw [rL, Real.exp_neg, Real.exp_log goldenRatio_pos]

lemma one_sub_rL : 1 - rL = (goldenRatio ^ 2)⁻¹ := by
  rw [rL_eq]
  have h0 := goldenRatio_pos.ne'
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

lemma a1_zero : a1 0 = ((Real.exp (Real.log goldenRatio / 2) : ℝ) : ℂ) := by
  have hw : cexp (I * uL 0) = ((rL : ℝ) : ℂ) := by
    rw [rL, Complex.ofReal_exp]; congr 1; simp only [uL]; push_cast; ring_nf; rw [I_sq]; ring
  have hl : Complex.log (1 - cexp (I * uL 0)) = ((-(2 * Real.log goldenRatio) : ℝ) : ℂ) := by
    rw [hw, show (1 : ℂ) - (rL : ℂ) = ((1 - rL : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by rw [one_sub_rL]; positivity), one_sub_rL, Real.log_inv,
      Real.log_pow]
    push_cast; ring
  rw [a1, hl, Complex.ofReal_exp]
  congr 1
  simp only [uL]; push_cast; ring_nf; rw [I_sq]; ring

lemma gold_ratio_const : goldenRatio / (1 + goldenRatio / 2) = 2 / √5 := by
  have h5 : (0 : ℝ) < √5 := by positivity
  have hs : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [goldenRatio, div_eq_div_iff (by positivity) h5.ne']
  nlinarith

/-- `(2πτ)^{−1/2}·(2πτ/β)^{1/2}·a₁(0) = (2/√5)^{1/2}` for `β = 1 + φ/2`. -/
lemma main_const {z : ℂ} (hz : z ≠ 0) :
    z ^ (-(1 / 2 : ℂ)) * (z / (1 + (goldenRatio : ℂ) / 2)) ^ (1 / 2 : ℂ) * a1 0 =
      ((√(2 / √5) : ℝ) : ℂ) := by
  set b : ℝ := 1 + goldenRatio / 2 with hb
  have hb0 : 0 < b := by positivity
  have hzb : z / (1 + (goldenRatio : ℂ) / 2) = ((b⁻¹ : ℝ) : ℂ) * z := by
    rw [hb]; push_cast; field_simp
  have hzb0 : ((b⁻¹ : ℝ) : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast (inv_pos.2 hb0).ne') hz
  rw [hzb, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hzb0,
    Complex.log_ofReal_mul (inv_pos.2 hb0) hz, a1_zero, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  have e : Complex.log z * -(1 / 2) + (((Real.log b⁻¹ : ℝ) : ℂ) + Complex.log z) * (1 / 2) +
      ((Real.log goldenRatio / 2 : ℝ) : ℂ) =
      (((Real.log (goldenRatio / b)) / 2 : ℝ) : ℂ) := by
    rw [Real.log_div goldenRatio_pos.ne' hb0.ne', Real.log_inv]; push_cast; ring
  rw [e, ← Complex.ofReal_exp, ← gold_ratio_const, Real.sqrt_eq_rpow,
    Real.rpow_def_of_pos (by positivity)]
  congr 2; ring


/-- The part of a Gaussian-dominated integral outside `[−1, 1]`. -/
lemma tail_abstract {h : ℝ → ℂ} {B c T : ℝ} (hc : 0 < c) (hT : 0 < T) (hT1 : T ≤ 1)
    (hcont : Continuous h) (hb : ∀ v, ‖h v‖ ≤ B * Real.exp (-(c * v ^ 2) / T)) :
    Integrable h ∧ ‖(∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v‖ ≤
      B * (8 / c ^ 2) * √(2 * π / c) * (T * √T) := by
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hgi : Integrable fun v : ℝ ↦ B * Real.exp (-(c / T) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul B
  have hi : Integrable h := hgi.mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun v ↦ (hb v).trans_eq (by congr 2; ring))
  refine ⟨hi, ?_⟩
  set e0 := Real.exp (-(c / (2 * T)))
  have hg2 : Integrable fun v : ℝ ↦ B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have hsplit : (∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v = ∫ v in (Icc (-1 : ℝ) 1)ᶜ, h v := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl measurableSet_Icc hi]
    ring
  rw [hsplit]
  have hpt : ∀ v ∈ (Icc (-1 : ℝ) 1)ᶜ, ‖h v‖ ≤ B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) := by
    intro v hv
    have hv1 : 1 ≤ v ^ 2 := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h <;> nlinarith
    refine (hb v).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_le_iff₀ hT]
    have : -(c / (2 * T)) * T = -(c / 2) := by field_simp
    have : -(c / (2 * T)) * v ^ 2 * T = -(c / 2) * v ^ 2 := by field_simp
    nlinarith
  calc ‖∫ v in (Icc (-1 : ℝ) 1)ᶜ, h v‖
      ≤ ∫ v in (Icc (-1 : ℝ) 1)ᶜ, B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        norm_integral_le_of_norm_le hg2.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Icc.compl hpt)
    _ ≤ ∫ v, B * e0 * Real.exp (-(c / (2 * T)) * v ^ 2) :=
        setIntegral_le_integral hg2 (ae_of_all _ fun _ ↦ by positivity)
    _ = B * e0 * √(2 * π / c * T) := by
        rw [integral_const_mul, integral_gaussian]; congr 2; field_simp
    _ ≤ B * (8 / c ^ 2 * T ^ 2) * (√(2 * π / c) * √T) := by
        rw [Real.sqrt_mul (by positivity)]
        gcongr
        set x := c / (2 * T)
        have hx0 : 0 < x := by positivity
        have h2 : x ^ 2 ≤ 2 * Real.exp x := by
          have := Real.pow_div_factorial_le_exp _ hx0.le 2
          simp only [Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one] at this
          linarith
        have he : e0 * Real.exp x = 1 := by
          rw [← Real.exp_add]; simp [x]
        have hx : x ^ 2 * (8 / c ^ 2 * T ^ 2) = 2 := by simp only [x]; field_simp; ring
        have h3 : x ^ 2 * e0 ≤ 2 := by
          have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(c / (2 * T)))).le
          nlinarith
        have hx2 : 0 < x ^ 2 := by positivity
        nlinarith
    _ ≤ B * (8 / c ^ 2) * √(2 * π / c) * (T * √T) := by
        have : T ^ 2 ≤ T := by nlinarith
        have : 0 ≤ B * (8 / c ^ 2) * √(2 * π / c) * √T := by positivity
        nlinarith


lemma L_ge : 1 / 4 ≤ Real.log goldenRatio := by
  have h := Real.one_sub_inv_le_log_of_pos goldenRatio_pos
  have hg := gold_bounds.1
  have : goldenRatio⁻¹ ≤ 1 / 1.618 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hg
  linarith [show (1 : ℝ) / 1.618 ≤ 0.75 by norm_num]

lemma norm_cpow_neg_half (z : ℂ) : ‖z ^ (-(1 / 2 : ℂ))‖ = (√‖z‖)⁻¹ := by
  rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
    Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]


/-- **Lemma P189 (c)** of v189.

[formalises: v189 Lemma P189 (c)]

Scope: `t₀ = 1/2`; for `τ = t(1 + iσ)` with `0 < t ≤ 1/2` and `|σ| ≤ 1`,
`g₁(τ) = e^{π²/(20τ)}·((2/√5)^{1/2} + ε)` with `|ε| ≤ Ct`, `g₁ = gc 1` the series of
Lemma P184. The proof follows the text with two changes: the formula of Lemma P184 is proved
directly on the line `ℝ + iL` (`gc_eq_integral_line`, the Gaussian integral on a shifted line,
in place of the contour shift), and Lemma P188 is applied on `|v| ≤ 1` instead of `|v| ≤ 0.2`
(it needs analyticity only at `0`); the rest of the line is bounded with Lemma P187 (c). -/
theorem lemmaP189_c : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ 1 → ∃ ε : ℂ, ‖ε‖ ≤ C * t ∧
    gc 1 (t * (1 + σ * I)) =
      cexp (π ^ 2 / (20 * (t * (1 + σ * I)))) * (((√(2 / √5) : ℝ) : ℂ) + ε) := by
  set T1 : Set ℂ := {τ | 0 < τ.re ∧ |τ.im| ≤ τ.re ∧ τ.re ≤ 1 / 2}
  set BA := Real.exp (-Real.log (1 - rL) / 2) * Real.exp (16 / 3)
  set Ka := Real.exp (-Real.log (1 - rL) / 2) * (16 / (3 * (1 - rL)) * Real.exp (16 / 3))
  have hSec : ∀ τ ∈ T1, τ ∈ Sec := fun τ h ↦ ⟨h.1, h.2.1.trans
    (le_mul_of_one_le_left h.1.le (Real.one_le_sqrt.2 (by norm_num)))⟩
  have hre2 : ∀ τ ∈ T1, τ.re ≤ 2 * Real.log goldenRatio := fun τ h ↦ by
    linarith [h.2.2, L_ge]
  have hne : ∀ τ ∈ T1, τ ≠ 0 := fun τ h h0 ↦ by
    have := h.1; rw [h0, Complex.zero_re] at this; exact lt_irrefl _ this
  obtain ⟨C1, hC1⟩ := laplace_bound (Ψ := Psi1) (a := a1) (A := A1)
    (β := 1 + (goldenRatio : ℂ) / 2) (δ := 1) (κ := 0.07) (K := Ka) (T := T1) one_pos
    (by norm_num) continuous_Psi1_real.continuousOn continuous_a1_real.continuousOn
    analyticAt_Psi1 analyticAt_a1 Psi1_zero deriv_Psi1_zero deriv2_Psi1_zero hne
    (fun τ h v hv ↦ re_Psi1_near h.1 h.2.1 hv) (fun τ h ↦ (continuous_A1 h.1).continuousOn)
    (fun τ h v _ ↦ norm_A1_sub_le (hSec τ h) (hre2 τ h) v)
  set s0 : ℝ := √(2 / √5)
  set Ct := BA * (8 / (1 / 75) ^ 2) * √(2 * π / (1 / 75))
  set K0 := Real.exp 1 / 8 * s0 + Real.exp 1 * (|C1| + Ct) / √(2 * π)
  refine ⟨2 * K0, fun t σ ht ht2 hσ ↦ ?_⟩
  set τ : ℂ := t * (1 + σ * I) with hτdef
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hτT : τ ∈ T1 := by
    refine ⟨by rw [hre]; exact ht, ?_, by rw [hre]; exact ht2⟩
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith [abs_nonneg σ]
  have hτ0 := hne τ hτT
  set T := ‖τ‖ with hTdef
  have hTpos : 0 < T := norm_pos_iff.2 hτ0
  have hT2 : T ≤ 2 * t := by
    have := Complex.norm_le_abs_re_add_abs_im τ
    rw [hre, him, abs_mul, abs_of_pos ht] at this; nlinarith [abs_nonneg σ]
  have hT1 : T ≤ 1 := by linarith
  obtain ⟨-, hL⟩ := hC1 τ hτT hT1
  rw [← hTdef] at hL
  set h : ℝ → ℂ := fun v ↦ A1 v τ * cexp (Psi1 v / τ) with hh
  have hcont : Continuous h :=
    (continuous_A1 hτT.1).mul (continuous_Psi1_real.div_const τ).cexp
  have hb : ∀ v, ‖h v‖ ≤ BA * Real.exp (-((1 / 75) * v ^ 2) / T) := fun v ↦ by
    rw [hh, norm_mul, Complex.norm_exp]
    gcongr
    · exact norm_A1_le (hSec τ hτT) (hre2 τ hτT) v
    · rw [show -((1 / 75) * v ^ 2) / T = -(1 / 75) * v ^ 2 / T by ring]
      exact re_Psi1_all hτT.1 hτT.2.1 v
  obtain ⟨-, htail⟩ := tail_abstract (by norm_num) hTpos hT1 hcont hb
  have hg : gc 1 τ = (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) *
      (cexp (π ^ 2 / (20 * τ)) * ∫ v, h v) := by
    rw [gc_eq_integral_line (by simp) hτT.1 L_pos,
      integral_congr_ae (ae_of_all _ fun v ↦ integrand_eq hτT.1 v), integral_const_mul]
  set P := (2 * π * τ / (1 + (goldenRatio : ℂ) / 2)) ^ (1 / 2 : ℂ)
  set err := (∫ v, h v) - P * a1 0 with herrdef
  have herr : ‖err‖ ≤ (|C1| + Ct) * (T * √T) := by
    have e : err = ((∫ v, h v) - ∫ v in (-1 : ℝ)..1, h v) +
        ((∫ v in (-1 : ℝ)..1, h v) - P * a1 0) := by rw [herrdef]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : C1 * (T * √T) ≤ |C1| * (T * √T) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have hCt : BA * (8 / (1 / 75) ^ 2) * √(2 * π / (1 / 75)) * (T * √T) = Ct * (T * √T) := rfl
    rw [hCt] at htail
    linarith
  have hz : (2 * π * τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) hτ0
  have hm := main_const hz
  refine ⟨(cexp (τ / 8) - 1) * s0 + (2 * π * τ) ^ (-(1 / 2 : ℂ)) * cexp (τ / 8) * err, ?_, ?_⟩
  · have h1 : ‖cexp (τ / 8) - 1‖ ≤ T * (Real.exp 1 / 8) := by
      refine (norm_exp_sub_one_le' _).trans ?_
      rw [norm_div, Complex.norm_ofNat]
      have : Real.exp (T / 8) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
      calc T / 8 * Real.exp (T / 8) ≤ T / 8 * Real.exp 1 := by gcongr
        _ = _ := by ring
    have h2 : ‖cexp (τ / 8)‖ ≤ Real.exp 1 := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.2
      rw [Complex.div_ofNat_re, hre]; linarith
    have h3 : ‖(2 * π * τ) ^ (-(1 / 2 : ℂ))‖ = (√(2 * π) * √T)⁻¹ := by
      rw [norm_cpow_neg_half, norm_mul, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, ← Real.sqrt_mul (by positivity)]
    have hs0 : ‖((s0 : ℝ) : ℂ)‖ = s0 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsT : 0 < √T := Real.sqrt_pos.2 hTpos
    have hpi : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
    have hK0 : 0 ≤ K0 := by positivity
    calc _ ≤ ‖cexp (τ / 8) - 1‖ * s0 + (√(2 * π) * √T)⁻¹ * Real.exp 1 * ‖err‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, hs0, h3]
          gcongr
      _ ≤ T * (Real.exp 1 / 8) * s0 + (√(2 * π) * √T)⁻¹ * Real.exp 1 *
            ((|C1| + Ct) * (T * √T)) := by gcongr
      _ = T * K0 := by simp only [K0]; field_simp
      _ ≤ 2 * K0 * t := by nlinarith
  · rw [hg, show ∫ v, h v = err + P * a1 0 by rw [herrdef]; ring]
    linear_combination (cexp (π ^ 2 / (20 * τ)) * cexp (τ / 8)) * hm

end MockTheta.V189
