module

public import MockTheta.MinusModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-!
# v212: an explicit Morse map at the saddle `û₀ = π/3`

With `f(û₀ + h) = A₁ − Φ̂(û₀ + h) = −Ψ(h)` (`psiF`), `f″(û₀ + h) = ½ + 1/(2(1 − e^{i(π/3+h)}))`
(`F2`) and `f(û₀ + h) = h²Q(h)`, `Q(h) = ∫₀¹(1 − s)f″(û₀ + sh)ds`. The identity
`|f″(û₀ + y) − f″(û₀)| = |sin(y/2)|/(2|sin(π/6 + y/2)|)` gives, for `|h| ≤ 0.7`,
`|2Q(h)/f″(û₀) − 1| ≤ 0.2283` and `|Q′(h)| ≤ 0.81`. The coordinate `𝗌` with
`f(û₀ + h) = 𝗌²/2` is then inverted on `|𝗌| < 0.57` by the fixed point of
`h ↦ 𝗌·c⁻¹(2Q(h)/c²)^{−1/2}` on `|h| ≤ 0.7`, `c² = f″(û₀)`. This replaces the
computer-assisted Lemma P248 of v212 for the purposes of the explicit Theorem 225: the disc is
smaller than there (`|𝗌|²/2 < 0.162` against `0.30`), which is enough at `q = −1`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.V211

/-! ### Trigonometric bounds -/

lemma normSq_sin (x v : ℝ) :
    ‖Complex.sin (x + v * I)‖ ^ 2 = Real.sin x ^ 2 + Real.sinh v ^ 2 := by
  rw [Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    sub_zero, zero_mul, add_zero, mul_one, zero_add]
  have h := Real.cosh_sq v
  have h2 := Real.sin_sq_add_cos_sq x
  nlinarith [h, h2]

lemma sinh_le_mul_cosh {v : ℝ} (hv : 0 ≤ v) : Real.sinh v ≤ v * Real.cosh v := by
  have hd : ∀ x, HasDerivAt (fun x ↦ x * Real.cosh x - Real.sinh x) (x * Real.sinh x) x := by
    intro x
    have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert this using 1
    · rfl
    · simp only [id]; ring
  have hm : MonotoneOn (fun x ↦ x * Real.cosh x - Real.sinh x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ ↦ (hd x).continuousAt.continuousWithinAt
    · exact fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) hv hv
  simp at this
  linarith

/-- `|sin a| ≤ |a|·cosh ρ` for `|a| ≤ ρ`. -/
lemma norm_sin_le {a : ℂ} {ρ : ℝ} (ha : ‖a‖ ≤ ρ) : ‖Complex.sin a‖ ≤ ‖a‖ * Real.cosh ρ := by
  have e : a = (a.re : ℂ) + a.im * I := (re_add_im a).symm
  have hc1 : 1 ≤ Real.cosh ρ := Real.one_le_cosh ρ
  have hv : |a.im| ≤ ρ := (abs_im_le_norm a).trans ha
  have hsh : Real.sinh a.im ^ 2 ≤ a.im ^ 2 * Real.cosh ρ ^ 2 := by
    rw [← sq_abs (Real.sinh _), Real.abs_sinh, ← sq_abs a.im, ← mul_pow]
    refine pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (abs_nonneg _)) ?_ 2
    refine (sinh_le_mul_cosh (abs_nonneg _)).trans ?_
    have hcc : Real.cosh |a.im| ≤ Real.cosh ρ :=
      Real.cosh_le_cosh.2 (by rw [abs_abs]; exact hv.trans (le_abs_self ρ))
    exact mul_le_mul_of_nonneg_left hcc (abs_nonneg _)
  have hs : Real.sin a.re ^ 2 ≤ a.re ^ 2 := Real.sin_sq_le_sq
  have hn : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h2 : ‖Complex.sin a‖ ^ 2 ≤ (‖a‖ * Real.cosh ρ) ^ 2 := by
    rw [e, normSq_sin, ← e, mul_pow, hn]
    have : a.re ^ 2 ≤ a.re ^ 2 * Real.cosh ρ ^ 2 := le_mul_of_one_le_right (sq_nonneg _)
      (one_le_pow₀ hc1)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- `sin θ ≥ 3θ/π` on `[0, π/6]`. -/
lemma sin_ge_lin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 6) : 3 * θ / π ≤ Real.sin θ := by
  have hπ := Real.pi_pos
  have hc := strictConcaveOn_sin_Icc.concaveOn
  set t := θ / (π / 6)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have hm0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, hπ.le⟩
  have hm1 : π / 6 ∈ Icc 0 π := ⟨by positivity, by linarith⟩
  have := hc.2 hm1 hm0 ht0 (by linarith : 0 ≤ 1 - t) (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, Real.sin_pi_div_six] at this
  have e : t * (π / 6) = θ := by simp only [t]; field_simp
  rw [e] at this
  have e2 : t * (1 / 2) = 3 * θ / π := by simp only [t]; field_simp; ring
  linarith

/-- `|sin(π/6 + a)| ≥ ½ − 3|a|/π` for `|a| ≤ π/6`. -/
lemma norm_sin_ge {a : ℂ} (ha : ‖a‖ ≤ π / 6) :
    1 / 2 - 3 * ‖a‖ / π ≤ ‖Complex.sin ((π / 6 : ℝ) + a)‖ := by
  have hπ := Real.pi_pos
  have hre : |a.re| ≤ ‖a‖ := abs_re_le_norm a
  have e : ((π / 6 : ℝ) : ℂ) + a = ((π / 6 + a.re : ℝ) : ℂ) + a.im * I := by
    conv_lhs => rw [← re_add_im a]
    push_cast; ring
  have hθ0 : 0 ≤ π / 6 - ‖a‖ := by linarith
  have hlo : 3 * (π / 6 - ‖a‖) / π ≤ Real.sin (π / 6 + a.re) := by
    refine (sin_ge_lin hθ0 (by linarith [norm_nonneg a])).trans ?_
    refine Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) ?_ (by linarith [(abs_le.1 hre).1])
    linarith [(abs_le.1 hre).2]
  have hl : 3 * (π / 6 - ‖a‖) / π = 1 / 2 - 3 * ‖a‖ / π := by field_simp; ring
  rw [hl] at hlo
  have hsq : Real.sin (π / 6 + a.re) ^ 2 ≤ ‖Complex.sin ((π / 6 : ℝ) + a)‖ ^ 2 := by
    rw [e, normSq_sin]; nlinarith [sq_nonneg (Real.sinh a.im)]
  have h0 : 0 ≤ 1 / 2 - 3 * ‖a‖ / π := by
    rw [sub_nonneg, div_le_iff₀ hπ]; linarith
  have h2 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h2
  exact hlo.trans ((le_abs_self _).trans h2)


/-! ### `f`, `f′`, `f″` near `û₀` -/

/-- `f(û₀ + h) = A₁ − Φ̂(û₀ + h) = −Ψ(h)`. -/
def psiF (h : ℂ) : ℂ := -V189.PsiA h

/-- `f′(û₀ + h)`. -/
def psi1 (h : ℂ) : ℂ := -V189.PhiI' (((-(π / 6) : ℝ) : ℂ) + h)

/-- `f″(û₀ + h) = ½ + 1/(2(1 − e^{i(û₀ + h)}))`. -/
def F2 (h : ℂ) : ℂ := 1 / 2 + 1 / (2 * (1 - cexp (I * (w0 + h))))

lemma exp_im_eq (h : ℂ) :
    (cexp (I * (w0 + h))).im = Real.exp (-h.im) * Real.sin (π / 3 + h.re) := by
  rw [Complex.exp_im]
  simp [w0]

lemma slit_of_norm {h : ℂ} (hh : ‖h‖ < 1) : 1 - cexp (I * (w0 + h)) ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (Or.inr ?_)
  rw [sub_im, one_im, zero_sub, exp_im_eq, neg_ne_zero]
  have hr : |h.re| < 1 := (abs_re_le_norm h).trans_lt hh
  have h3 : 1 < π / 3 := by linarith [Real.pi_gt_three, Real.pi_gt_d2]
  refine (mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)).ne'
  · linarith [(abs_lt.1 hr).1]
  · linarith [(abs_lt.1 hr).2, Real.pi_gt_three]

lemma one_sub_ne {h : ℂ} (hh : ‖h‖ < 1) : 1 - cexp (I * (w0 + h)) ≠ 0 :=
  slitPlane_ne_zero (slit_of_norm hh)

lemma hasDerivAt_psiF {h : ℂ} (hh : ‖h‖ < 1) : HasDerivAt psiF (psi1 h) h := by
  have h0 : V189.zA h ∈ V189.Uslit := by
    change 1 - V189.zA h ∈ slitPlane; rw [zA_eq]; exact slit_of_norm hh
  exact (V189.hasDerivAt_PsiA h0).neg

lemma hasDerivAt_psi1 {h : ℂ} (hh : ‖h‖ < 1) : HasDerivAt psi1 (F2 h) h := by
  have hz : I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + h)) = cexp (I * (w0 + h)) := zA_eq h
  have hu : 1 - I * cexp (I * (((-(π / 6) : ℝ) : ℂ) + h)) ∈ slitPlane := by
    rw [hz]; exact slit_of_norm hh
  have h1 := ((V189.hasDerivAt_PhiI' hu).comp_const_add _ h).neg
  refine h1.congr_deriv ?_
  rw [hz]
  have := one_sub_ne hh
  simp only [F2]
  field_simp
  ring

lemma psiF_zero : psiF 0 = 0 := by simp [psiF, V189.PsiA_zero]

lemma psi1_zero : psi1 0 = 0 := by
  have h1 := (hasDerivAt_psiF (h := 0) (by simp)).deriv
  have h2 : deriv psiF 0 = -deriv V189.PsiA 0 := deriv.neg
  rw [h2, V189.deriv_PsiA_zero, neg_zero] at h1
  exact h1.symm

lemma continuousOn_F2 : ContinuousOn F2 (ball 0 1) := fun h hh ↦ by
  have hh' : ‖h‖ < 1 := mem_ball_zero_iff.1 hh
  have := one_sub_ne hh'
  exact (continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul
    (continuousAt_const.sub (by fun_prop))) (by simpa using this))).continuousWithinAt

lemma smul_mem {h : ℂ} (hh : ‖h‖ < 1) {s : ℝ} (hs : s ∈ [[(0 : ℝ), 1]]) :
    ‖(s : ℂ) * h‖ < 1 := by
  rw [uIcc_of_le zero_le_one] at hs
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  calc s * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hs.2
    _ < 1 := by rw [one_mul]; exact hh

lemma continuousOn_F2_seg {h : ℂ} (hh : ‖h‖ < 1) :
    ContinuousOn (fun s : ℝ ↦ F2 ((s : ℂ) * h)) [[(0 : ℝ), 1]] :=
  continuousOn_F2.comp (by fun_prop) fun s hs ↦ mem_ball_zero_iff.2 (smul_mem hh hs)

/-- `f′(û₀ + h) = h∫₀¹f″(û₀ + sh)ds`. -/
lemma taylor1 {h : ℂ} (hh : ‖h‖ < 1) :
    psi1 h = h * ∫ s in (0 : ℝ)..1, F2 ((s : ℂ) * h) := by
  have hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt (fun s : ℝ ↦ psi1 ((s : ℂ) * h))
      (F2 ((s : ℂ) * h) * h) s := fun s hs ↦ by
    have := (hasDerivAt_psi1 (smul_mem hh hs)).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).mul_const h)
    simpa using this.comp_ofReal
  have hi : IntervalIntegrable (fun s : ℝ ↦ F2 ((s : ℂ) * h) * h) volume 0 1 :=
    ((continuousOn_F2_seg hh).mul continuousOn_const).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_mul_const] at this
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, psi1_zero, sub_zero] at this
  rw [← this, mul_comm]

/-- `f(û₀ + h) = h²∫₀¹(1 − s)f″(û₀ + sh)ds`. -/
lemma taylor0 {h : ℂ} (hh : ‖h‖ < 1) :
    psiF h = h ^ 2 * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * F2 ((s : ℂ) * h) := by
  have hd : ∀ s ∈ [[(0 : ℝ), 1]], HasDerivAt
      (fun s : ℝ ↦ psiF ((s : ℂ) * h) + (1 - (s : ℂ)) * h * psi1 ((s : ℂ) * h))
      ((1 - (s : ℂ)) * F2 ((s : ℂ) * h) * h ^ 2) s := fun s hs ↦ by
    have hm := smul_mem hh hs
    have h1 := ((hasDerivAt_psiF hm).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).mul_const h))
    have h2 := ((hasDerivAt_psi1 hm).comp (s : ℂ) ((hasDerivAt_id (s : ℂ)).mul_const h))
    have h3 := ((((hasDerivAt_id (s : ℂ)).const_sub 1).mul_const h).mul h2)
    have h4 := (h1.add h3).comp_ofReal
    refine h4.congr_deriv ?_
    simp only [Function.comp_apply, id]; ring
  have hi : IntervalIntegrable (fun s : ℝ ↦ (1 - (s : ℂ)) * F2 ((s : ℂ) * h) * h ^ 2)
      volume 0 1 :=
    (((by fun_prop : Continuous fun s : ℝ ↦ 1 - (s : ℂ)).continuousOn.mul
      (continuousOn_F2_seg hh)).mul continuousOn_const).intervalIntegrable
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_mul_const] at this
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, sub_self, zero_mul, psiF_zero,
    psi1_zero, mul_zero, add_zero, sub_zero] at this
  rw [← this, mul_comm]


/-! ### `Q(h) = f(û₀ + h)/h²` -/

/-- `Q = f(û₀ + h)/h²`, holomorphic on `|h| < 1`. -/
def Qf : ℂ → ℂ := dslope (dslope psiF 0) 0

lemma differentiableOn_psiF : DifferentiableOn ℂ psiF (ball 0 1) := fun _ hh ↦
  (hasDerivAt_psiF (mem_ball_zero_iff.1 hh)).differentiableAt.differentiableWithinAt

lemma differentiableOn_Qf : DifferentiableOn ℂ Qf (ball 0 1) :=
  (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2
    ((differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 differentiableOn_psiF)

lemma Qf_eq {h : ℂ} (h0 : h ≠ 0) : Qf h = psiF h / h ^ 2 := by
  have hd : deriv psiF 0 = 0 := by
    rw [(hasDerivAt_psiF (h := 0) (by simp)).deriv, psi1_zero]
  rw [Qf, dslope_of_ne _ h0, slope_def_field, dslope_same, hd, dslope_of_ne _ h0,
    slope_def_field, psiF_zero]
  field_simp
  ring

lemma psiF_eq (h : ℂ) : psiF h = h ^ 2 * Qf h := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp [psiF_zero]
  · rw [Qf_eq h0]; field_simp

lemma Qf_int {h : ℂ} (hh : ‖h‖ < 1) (h0 : h ≠ 0) :
    Qf h = ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * F2 ((s : ℂ) * h) := by
  rw [Qf_eq h0, taylor0 hh]; field_simp

lemma intervalIntegrable_F2 {h : ℂ} (hh : ‖h‖ < 1) {g : ℝ → ℂ} (hg : Continuous g) :
    IntervalIntegrable (fun s : ℝ ↦ g s * F2 ((s : ℂ) * h)) volume 0 1 :=
  (hg.continuousOn.mul (continuousOn_F2_seg hh)).intervalIntegrable

/-- `Q′(h) = (1/h)∫₀¹(2s − 1)f″(û₀ + sh)ds`. -/
lemma deriv_Qf {h : ℂ} (hh : ‖h‖ < 1) (h0 : h ≠ 0) :
    deriv Qf h = 1 / h * ∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * F2 ((s : ℂ) * h) := by
  have hev : Qf =ᶠ[𝓝 h] fun x ↦ psiF x / x ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds h0] with x hx
    exact Qf_eq hx
  have hd : HasDerivAt (fun x ↦ psiF x / x ^ 2)
      ((psi1 h * h ^ 2 - psiF h * (2 * h)) / (h ^ 2) ^ 2) h := by
    have hp : HasDerivAt (fun x : ℂ ↦ x ^ 2) (2 * h) h := by simpa using hasDerivAt_pow 2 h
    exact (hasDerivAt_psiF hh).div hp (pow_ne_zero 2 h0)
  rw [hev.deriv_eq, hd.deriv, taylor1 hh, taylor0 hh]
  have i1 := intervalIntegrable_F2 hh (g := fun _ ↦ (1 : ℂ)) continuous_const
  have i2 := intervalIntegrable_F2 hh (g := fun s ↦ 1 - (s : ℂ)) (by fun_prop)
  have e : (∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * F2 ((s : ℂ) * h)) =
      (∫ s in (0 : ℝ)..1, F2 ((s : ℂ) * h)) -
        2 * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * F2 ((s : ℂ) * h) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (by simpa using i1) (i2.const_mul 2)]
    congr 1; funext s; ring
  rw [e]
  field_simp


/-! ### `f″(û₀ + y) − f″(û₀)` -/

/-- `e^{iπ/6} = (√3 + i)/2`. -/
def P6 : ℂ := ((√3 : ℝ) + I) / 2

lemma exp_pi_six : cexp (I * ((π / 6 : ℝ) : ℂ)) = P6 := by
  rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_six,
    Real.sin_pi_div_six, P6]
  push_cast; ring

lemma sqrt3_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma P6_ne : P6 ≠ 0 := by
  rw [← exp_pi_six]; exact Complex.exp_ne_zero _

lemma P6_rel : P6 = I * (1 - P6 ^ 2) := by
  rw [P6]; linear_combination (I / 4) * sqrt3_sq + ((√3 : ℝ) / 2 + I / 4 : ℂ) * I_sq

lemma one_sub_P6 : 1 - P6 ^ 2 = -I * P6 := by
  have h := P6_rel
  linear_combination I * h + (1 - P6 ^ 2) * I_sq

lemma exp_w0_add (y : ℂ) :
    cexp (I * (w0 + y)) = P6 ^ 2 * cexp (I * (y / 2)) ^ 2 := by
  rw [← exp_pi_six, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, w0]
  congr 1; push_cast; ring

lemma sin_eq_exp (a : ℂ) : Complex.sin a = ((cexp (I * a))⁻¹ - cexp (I * a)) * I / 2 := by
  rw [Complex.sin, ← Complex.exp_neg]; congr 3 <;> ring_nf

/-- `f″(û₀ + y) − f″(û₀) = −(i/2)·sin(y/2)/sin(π/6 + y/2)`. -/
lemma F2_sub {y : ℂ} (hy : ‖y‖ < 1) :
    F2 y - F2 0 = -(I / 2) * Complex.sin (y / 2) / Complex.sin ((π / 6 : ℝ) + y / 2) := by
  have h1 := one_sub_ne hy
  have hs : Complex.sin ((π / 6 : ℝ) + y / 2) =
      ((P6 * cexp (I * (y / 2)))⁻¹ - P6 * cexp (I * (y / 2))) * I / 2 := by
    rw [sin_eq_exp]; simp only [mul_add, Complex.exp_add, exp_pi_six]
  have hs' := sin_eq_exp (y / 2)
  rw [exp_w0_add] at h1
  rw [F2, F2, exp_w0_add, exp_w0_add, hs, hs']
  simp only [zero_div, mul_zero, Complex.exp_zero, one_pow, mul_one]
  rw [one_sub_P6]
  have hX : cexp (I * (y / 2)) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (I * (y / 2)) = X at *
  have hP0 := P6_ne
  have e1 : 1 - P6 ^ 2 * X ^ 2 = (P6 * X) * ((P6 * X)⁻¹ - P6 * X) := by
    field_simp
  have hs0 : (P6 * X)⁻¹ - P6 * X ≠ 0 := by
    intro h; rw [h, mul_zero] at e1; exact h1 e1
  have hs1 : 1 - P6 ^ 2 * X ^ 2 ≠ 0 := h1
  field_simp
  linear_combination one_sub_P6 + (P6 ^ 2 - P6 ^ 2 * X ^ 2) * I_sq


/-- `|f″(û₀ + y) − f″(û₀)| ≤ (|y|/2)·cosh(ρ/2)/(1 − 3|y|/π)` for `|y| ≤ ρ ≤ 0.72`. -/
lemma norm_F2_sub_le {y : ℂ} {ρ : ℝ} (hy : ‖y‖ ≤ ρ) (hρ : ρ ≤ 0.72) :
    ‖F2 y - F2 0‖ ≤ ‖y‖ / 2 * Real.cosh (ρ / 2) / (1 - 3 * ‖y‖ / π) := by
  have hπ := Real.pi_gt_d4
  have hπ0 := Real.pi_pos
  have hy1 : ‖y‖ < 1 := by linarith
  have hy2 : ‖y / 2‖ = ‖y‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hs := norm_sin_le (a := y / 2) (ρ := ρ / 2) (by rw [hy2]; linarith)
  have hs' := norm_sin_ge (a := y / 2) (by rw [hy2]; rw [le_div_iff₀ (by norm_num)]; nlinarith)
  rw [hy2] at hs hs'
  have hd : 0 < 1 - 3 * ‖y‖ / π := by
    rw [sub_pos, div_lt_one hπ0]; nlinarith [norm_nonneg y]
  have hd' : 1 / 2 - 3 * (‖y‖ / 2) / π = (1 - 3 * ‖y‖ / π) / 2 := by ring
  rw [hd'] at hs'
  have hS0 : 0 < ‖Complex.sin ((π / 6 : ℝ) + y / 2)‖ := lt_of_lt_of_le (by positivity) hs'
  rw [F2_sub hy1, norm_div, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
  rw [div_le_div_iff₀ hS0 hd]
  have hC : 0 ≤ ‖y‖ / 2 * Real.cosh (ρ / 2) := by positivity
  calc 1 / 2 * ‖Complex.sin (y / 2)‖ * (1 - 3 * ‖y‖ / π)
      ≤ 1 / 2 * (‖y‖ / 2 * Real.cosh (ρ / 2)) * (1 - 3 * ‖y‖ / π) := by gcongr
    _ = ‖y‖ / 2 * Real.cosh (ρ / 2) * ((1 - 3 * ‖y‖ / π) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' hC

/-- `f″(û₀) = (3 + i√3)/4`. -/
lemma F2_zero : F2 0 = (3 + (√3 : ℝ) * I) / 4 := by
  rw [F2, exp_w0_add]
  simp only [zero_div, mul_zero, Complex.exp_zero, one_pow, mul_one]
  rw [one_sub_P6, P6]
  have h3 := sqrt3_sq
  have hne : ((√3 : ℝ) : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  field_simp
  linear_combination (-2 - 2 * ((√3 : ℝ) : ℂ) ^ 2 - 2 * ((√3 : ℝ) : ℂ) * I) * I_sq + 2 * h3

/-- `Re c = ((2√3 + 3)/8)^{1/2}`. -/
def ca : ℝ := √((2 * √3 + 3) / 8)

/-- `Im c = ((2√3 − 3)/8)^{1/2}`. -/
def cb : ℝ := √((2 * √3 - 3) / 8)

/-- `c`, with `c² = f″(û₀)`. -/
def cc : ℂ := ⟨ca, cb⟩

lemma sqrt3_bounds : 1.7320508 ≤ √3 ∧ √3 ≤ 1.7320509 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma ca_sq : ca ^ 2 = (2 * √3 + 3) / 8 := Real.sq_sqrt (by positivity)

lemma cb_sq : cb ^ 2 = (2 * √3 - 3) / 8 :=
  Real.sq_sqrt (by have := sqrt3_bounds.1; linarith)

lemma cacb : ca * cb = √3 / 8 := by
  rw [ca, cb, ← Real.sqrt_mul (by positivity)]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [show (2 * √3 + 3) / 8 * ((2 * √3 - 3) / 8) = (√3 / 8) ^ 2 by nlinarith,
    Real.sqrt_sq (by positivity)]

lemma cc_sq : cc ^ 2 = F2 0 := by
  rw [F2_zero]
  apply Complex.ext <;> simp [cc, sq, mul_re, mul_im]
  · nlinarith [ca_sq, cb_sq]
  · nlinarith [cacb]

lemma normSq_cc : ‖cc‖ ^ 2 = √3 / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [cc]
  nlinarith [ca_sq, cb_sq]

lemma norm_F2_zero : ‖F2 0‖ = √3 / 2 := by
  rw [← cc_sq, norm_pow, normSq_cc]

lemma cc_ne : cc ≠ 0 := by
  intro h; have := normSq_cc; rw [h, norm_zero] at this
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num); nlinarith


/-! ### The integral bounds -/

/-- `b̄ = 0.6685 ≥ 3·0.7/π`. -/
def bb : ℝ := 0.6685

lemma bb_ge : 3 * 0.7 / π ≤ bb := by
  rw [div_le_iff₀ Real.pi_pos, bb]; linarith [Real.pi_gt_d4]

lemma cosh_le : Real.cosh (0.7 / 2) ≤ 1.0632 := by
  refine (Real.cosh_le_exp_half_sq _).trans ?_
  have h := Real.exp_bound' (x := (0.7 / 2) ^ 2 / 2) (by norm_num) (by norm_num) (n := 3)
    (by norm_num)
  refine h.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma geom_le {x : ℝ} (hxb : x ≤ bb) :
    1 / (1 - x) ≤ ∑ k ∈ Finset.range 6, x ^ k + x ^ 6 / (1 - bb) := by
  have hb : bb < 1 := by norm_num [bb]
  have h1 : 0 < 1 - x := by linarith
  have e : 1 / (1 - x) = ∑ k ∈ Finset.range 6, x ^ k + x ^ 6 / (1 - x) := by
    field_simp; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [e]; gcongr

/-- The polynomial majorant of `(1 − s)s/(1 − b̄s)`. -/
def pJ (s : ℝ) : ℝ := ∑ k ∈ Finset.range 6, bb ^ k * (s ^ (k + 1) - s ^ (k + 2)) +
  bb ^ 6 / (1 - bb) * (s ^ 7 - s ^ 8)

lemma pJ_ge {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) * s / (1 - bb * s) ≤ pJ s := by
  have hbb : 0 ≤ bb := by norm_num [bb]
  have hb1 : bb ≤ 1 := by norm_num [bb]
  have hxb : bb * s ≤ bb := mul_le_of_le_one_right hbb hs.2
  have h := geom_le hxb
  have hc : 0 ≤ (1 - s) * s := mul_nonneg (by linarith [hs.2]) hs.1
  have e : pJ s = (1 - s) * s * (∑ k ∈ Finset.range 6, (bb * s) ^ k + (bb * s) ^ 6 / (1 - bb)) := by
    simp only [pJ, Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [e, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left h hc

lemma integral_pow_sub (k : ℕ) :
    ∫ s in (0 : ℝ)..1, (s ^ (k + 1) - s ^ (k + 2)) = 1 / (k + 2) - 1 / (k + 3) := by
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_pow, integral_pow]
  push_cast; ring

lemma continuous_pJ : Continuous pJ := by unfold pJ; fun_prop

lemma integral_pJ : ∫ s in (0 : ℝ)..1, pJ s ≤ 0.26556 := by
  have e : ∫ s in (0 : ℝ)..1, pJ s = ∑ k ∈ Finset.range 6, bb ^ k * (1 / (k + 2) - 1 / (k + 3)) +
      bb ^ 6 / (1 - bb) * (1 / 8 - 1 / 9) := by
    unfold pJ
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_finsetSum
      (fun k _ ↦ by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_pow_sub]
    · have := integral_pow_sub 6; norm_num at this ⊢
  rw [e]
  norm_num [Finset.sum_range_succ, bb]


lemma bound_at_zero {g : ℂ → ℝ} (hg : ContinuousAt g 0) {c : ℝ}
    (h : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 0.7 → g x ≤ c) : g 0 ≤ c := by
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  have hb : ball (0 : ℂ) 0.7 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (by norm_num)
  filter_upwards [inter_mem_nhdsWithin {0}ᶜ hb] with x hx
  exact h x hx.1 (mem_ball_zero_iff.1 hx.2).le

lemma continuousAt_Qf : ContinuousAt Qf 0 :=
  (differentiableOn_Qf.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt

lemma continuousAt_deriv_Qf : ContinuousAt (deriv Qf) 0 :=
  ((differentiableOn_Qf.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt
    (ball_mem_nhds 0 one_pos))

lemma integral_one_sub : ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (Complex.continuous_ofReal.intervalIntegrable 0 1), intervalIntegral.integral_ofReal,
    integral_id]
  simp; norm_num

lemma integral_two_mul_sub : ∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) = 0 := by
  rw [intervalIntegral.integral_sub
    ((Complex.continuous_ofReal.const_mul 2).intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_id]
  simp

/-- The pointwise bound on `[0, 1]`: `|f″(û₀ + sh) − f″(û₀)| ≤ 0.35·1.0632·s/(1 − b̄s)`. -/
lemma F2_seg_le {h : ℂ} (hh : ‖h‖ ≤ 0.7) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖F2 ((s : ℂ) * h) - F2 0‖ ≤ 0.35 * 1.0632 * (s / (1 - bb * s)) := by
  have hπ := Real.pi_pos
  have hsh : ‖(s : ℂ) * h‖ = s * ‖h‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hy : ‖(s : ℂ) * h‖ ≤ 0.7 * s := by
    rw [hsh]; nlinarith [hs.1, norm_nonneg h]
  have h1 := norm_F2_sub_le (ρ := 0.7) (hy.trans (by nlinarith [hs.2])) (by norm_num)
  have hbb := bb_ge
  have hd1 : 3 * ‖(s : ℂ) * h‖ / π ≤ bb * s := by
    calc 3 * ‖(s : ℂ) * h‖ / π ≤ 3 * (0.7 * s) / π := by gcongr
      _ = 3 * 0.7 / π * s := by ring
      _ ≤ bb * s := mul_le_mul_of_nonneg_right hbb hs.1
  have hd2 : 0 < 1 - bb * s := by
    have h1 : bb * s ≤ bb := mul_le_of_le_one_right (by norm_num [bb]) hs.2
    have h2 : bb < 1 := by norm_num [bb]
    linarith
  refine h1.trans ?_
  have hn : ‖(s : ℂ) * h‖ / 2 * Real.cosh (0.7 / 2) ≤ 0.7 * s / 2 * 1.0632 :=
    mul_le_mul (by linarith) cosh_le (Real.cosh_pos _).le (by linarith [hs.1])
  have hdd : 1 - bb * s ≤ 1 - 3 * ‖(s : ℂ) * h‖ / π := by linarith
  calc ‖(s : ℂ) * h‖ / 2 * Real.cosh (0.7 / 2) / (1 - 3 * ‖(s : ℂ) * h‖ / π)
      ≤ 0.7 * s / 2 * 1.0632 / (1 - bb * s) :=
        div_le_div₀ (by linarith [hs.1]) hn hd2 hdd
    _ = 0.35 * 1.0632 * (s / (1 - bb * s)) := by ring

/-- `|2Q(h)/f″(û₀) − 1| ≤ 0.2283` for `|h| ≤ 0.7`. -/
lemma norm_two_Qf_sub {h : ℂ} (hh : ‖h‖ ≤ 0.7) : ‖2 * Qf h / F2 0 - 1‖ ≤ 0.2283 := by
  have hc0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
  have hs3 := sqrt3_bounds
  have key : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 0.7 → ‖2 * Qf x / F2 0 - 1‖ ≤ 0.2283 := by
    intro x hx0 hx
    have hx1 : ‖x‖ < 1 := by linarith
    have hi1 := intervalIntegrable_F2 hx1 (g := fun s ↦ 1 - (s : ℂ)) (by fun_prop)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (1 - (s : ℂ)) * F2 0) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (1 - (s : ℂ)) * F2 0).intervalIntegrable _ _
    have e : 2 * Qf x / F2 0 - 1 =
        2 / F2 0 * ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0) := by
      have e2 : ∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0) =
          Qf x - F2 0 / 2 := by
        have ef : (fun s : ℝ ↦ (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0)) =
            fun s : ℝ ↦ (1 - (s : ℂ)) * F2 ((s : ℂ) * x) - (1 - (s : ℂ)) * F2 0 := by
          funext s; ring
        rw [ef, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_mul_const,
          integral_one_sub, Qf_int hx1 hx0]
        ring
      rw [e2]; field_simp
    have hb : ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0)‖ ≤
        ∫ s in (0 : ℝ)..1, 0.35 * 1.0632 * pJ s := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((continuous_pJ.const_mul _).intervalIntegrable _ _)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have h1s : ‖(1 - (s : ℂ))‖ = 1 - s := by
        rw [show (1 - (s : ℂ)) = ((1 - s : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hs.2])]
      rw [norm_mul, h1s]
      have hd2 : 0 < 1 - bb * s := by
        have h1 : bb * s ≤ bb := mul_le_of_le_one_right (by norm_num [bb]) hs.2
        have h2 : bb < 1 := by norm_num [bb]
        linarith
      calc (1 - s) * ‖F2 ((s : ℂ) * x) - F2 0‖ ≤ (1 - s) * (0.35 * 1.0632 * (s / (1 - bb * s))) :=
            mul_le_mul_of_nonneg_left (F2_seg_le hx hs') (by linarith [hs.2])
        _ = 0.35 * 1.0632 * ((1 - s) * s / (1 - bb * s)) := by ring
        _ ≤ 0.35 * 1.0632 * pJ s := by gcongr; exact pJ_ge hs'
    rw [intervalIntegral.integral_const_mul] at hb
    rw [e, norm_mul, norm_div, Complex.norm_ofNat, norm_F2_zero]
    have hJ := integral_pJ
    have hJ0 : 0 ≤ ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0)‖ := norm_nonneg _
    calc 2 / (√3 / 2) * ‖∫ s in (0 : ℝ)..1, (1 - (s : ℂ)) * (F2 ((s : ℂ) * x) - F2 0)‖
        ≤ 2 / (√3 / 2) * (0.35 * 1.0632 * 0.26556) := by
          gcongr; exact hb.trans (by gcongr)
      _ ≤ 0.2283 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rcases eq_or_ne h 0 with rfl | h0
  · exact bound_at_zero (g := fun x ↦ ‖2 * Qf x / F2 0 - 1‖)
      (((continuousAt_const.mul continuousAt_Qf).div_const _).sub_const _).norm key
  · exact key h h0 hh


/-- `|Q′(h)| ≤ 0.81` for `|h| ≤ 0.7`. -/
lemma norm_deriv_Qf_le {h : ℂ} (hh : ‖h‖ ≤ 0.7) : ‖deriv Qf h‖ ≤ 0.81 := by
  have key : ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 0.7 → ‖deriv Qf x‖ ≤ 0.81 := by
    intro x hx0 hx
    have hx1 : ‖x‖ < 1 := by linarith
    have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hi1 := intervalIntegrable_F2 hx1 (g := fun s ↦ 2 * (s : ℂ) - 1) (by fun_prop)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 0) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 0).intervalIntegrable _ _
    have e : deriv Qf x =
        1 / x * ∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0) := by
      have ef : (fun s : ℝ ↦ (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)) =
          fun s : ℝ ↦ (2 * (s : ℂ) - 1) * F2 ((s : ℂ) * x) - (2 * (s : ℂ) - 1) * F2 0 := by
        funext s; ring
      rw [deriv_Qf hx1 hx0, ef, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_mul_const, integral_two_mul_sub, zero_mul, sub_zero]
    have hb : ‖∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)‖ ≤
        ∫ s in (0 : ℝ)..1, ‖x‖ * (1.0632 / (2 * (1 - bb))) * s := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        ((by fun_prop : Continuous fun s : ℝ ↦
          ‖x‖ * (1.0632 / (2 * (1 - bb))) * s).intervalIntegrable _ _)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have h2s : ‖(2 * (s : ℂ) - 1)‖ ≤ 1 := by
        rw [show (2 * (s : ℂ) - 1) = ((2 * s - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hs.1, hs.2]
      have hsh : ‖(s : ℂ) * x‖ = s * ‖x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.1]
      have hy : ‖(s : ℂ) * x‖ ≤ 0.7 := by rw [hsh]; nlinarith [hs.2, norm_nonneg x]
      have h1 := norm_F2_sub_le (ρ := 0.7) hy (by norm_num)
      have hbb := bb_ge
      have hb1 : bb < 1 := by norm_num [bb]
      have hd1 : 3 * ‖(s : ℂ) * x‖ / π ≤ bb := by
        calc 3 * ‖(s : ℂ) * x‖ / π ≤ 3 * 0.7 / π := by gcongr
          _ ≤ bb := hbb
      have hn : ‖(s : ℂ) * x‖ / 2 * Real.cosh (0.7 / 2) ≤ s * ‖x‖ / 2 * 1.0632 := by
        have : 0 ≤ s * ‖x‖ / 2 := by have := mul_nonneg hs'.1 (norm_nonneg x); linarith
        rw [hsh]; exact mul_le_mul le_rfl cosh_le (Real.cosh_pos _).le this
      have hF : ‖F2 ((s : ℂ) * x) - F2 0‖ ≤ s * ‖x‖ / 2 * 1.0632 / (1 - bb) :=
        h1.trans (div_le_div₀ (by have := mul_nonneg hs'.1 (norm_nonneg x); linarith) hn
          (by linarith) (by linarith))
      rw [norm_mul]
      calc ‖(2 * (s : ℂ) - 1)‖ * ‖F2 ((s : ℂ) * x) - F2 0‖
          ≤ 1 * (s * ‖x‖ / 2 * 1.0632 / (1 - bb)) :=
            mul_le_mul h2s hF (norm_nonneg _) zero_le_one
        _ = ‖x‖ * (1.0632 / (2 * (1 - bb))) * s := by
            have : (1 - bb) ≠ 0 := by norm_num [bb]
            field_simp
    rw [intervalIntegral.integral_const_mul, integral_id] at hb
    rw [e, norm_mul, norm_div, norm_one]
    calc 1 / ‖x‖ * ‖∫ s in (0 : ℝ)..1, (2 * (s : ℂ) - 1) * (F2 ((s : ℂ) * x) - F2 0)‖
        ≤ 1 / ‖x‖ * (‖x‖ * (1.0632 / (2 * (1 - bb))) * ((1 ^ 2 - 0 ^ 2) / 2)) := by gcongr
      _ = 1.0632 / (4 * (1 - bb)) := by field_simp; ring
      _ ≤ 0.81 := by norm_num [bb]
  rcases eq_or_ne h 0 with rfl | h0
  · exact bound_at_zero (g := fun x ↦ ‖deriv Qf x‖) continuousAt_deriv_Qf.norm key
  · exact key h h0 hh


/-! ### A fixed point depending holomorphically on a parameter -/

/-- The iterates `h₀ = 0`, `h_{n+1}(z) = z·φ(h_n(z))`. -/
def fpIt (φ : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 0
  | n + 1 => fun z ↦ z * φ (fpIt φ n z)

/-- The hypotheses: `φ` holomorphic near `|h| ≤ r`, `R·|φ| ≤ r` and `R·Lip(φ) ≤ k < 1`. -/
structure FPData (φ : ℂ → ℂ) (r R L k : ℝ) : Prop where
  hr : 0 ≤ r
  hR : 0 < R
  hk0 : 0 ≤ k
  hk1 : k < 1
  hL0 : 0 ≤ L
  diff : ∀ x ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ φ x
  bound : ∀ x ∈ closedBall (0 : ℂ) r, R * ‖φ x‖ ≤ r
  lip : ∀ x ∈ closedBall (0 : ℂ) r, ∀ y ∈ closedBall (0 : ℂ) r, ‖φ x - φ y‖ ≤ L * ‖x - y‖
  hRL : R * L ≤ k

namespace FPData

variable {φ : ℂ → ℂ} {r R L k : ℝ} (H : FPData φ r R L k)
include H

lemma mem (n : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    fpIt φ n z ∈ closedBall (0 : ℂ) r := by
  rw [mem_closedBall_zero_iff] at hz ⊢
  induction n with
  | zero => simpa [fpIt] using H.hr
  | succ n ih =>
    change ‖z * φ (fpIt φ n z)‖ ≤ r
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
      (H.bound _ (mem_closedBall_zero_iff.2 ih))

lemma step (n : ℕ) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖fpIt φ (n + 1) z - fpIt φ n z‖ ≤ k ^ n * r := by
  induction n with
  | zero =>
    change ‖z * φ 0 - 0‖ ≤ k ^ 0 * r
    rw [sub_zero, pow_zero, one_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.1 hz) (norm_nonneg _)).trans
      (H.bound 0 (mem_closedBall_self H.hr))
  | succ n ih =>
    change ‖z * φ (fpIt φ (n + 1) z) - z * φ (fpIt φ n z)‖ ≤ k ^ (n + 1) * r
    rw [← mul_sub, norm_mul]
    have h1 := H.lip _ (H.mem (n + 1) hz) _ (H.mem n hz)
    have hz' := mem_closedBall_zero_iff.1 hz
    calc ‖z‖ * ‖φ (fpIt φ (n + 1) z) - φ (fpIt φ n z)‖
        ≤ R * (L * (k ^ n * r)) := mul_le_mul hz' (h1.trans
          (mul_le_mul_of_nonneg_left ih H.hL0)) (norm_nonneg _) H.hR.le
      _ = (R * L) * (k ^ n * r) := by ring
      _ ≤ k * (k ^ n * r) := mul_le_mul_of_nonneg_right H.hRL
          (mul_nonneg (pow_nonneg H.hk0 n) H.hr)
      _ = k ^ (n + 1) * r := by ring

/-- The limit `h(z)`. -/
def fpL (φ : ℂ → ℂ) (z : ℂ) : ℂ := ∑' n, (fpIt φ (n + 1) z - fpIt φ n z)

omit H in
lemma fpIt_eq_sum (n : ℕ) (z : ℂ) :
    fpIt φ n z = ∑ j ∈ Finset.range n, (fpIt φ (j + 1) z - fpIt φ j z) := by
  rw [Finset.sum_range_sub (fun j ↦ fpIt φ j z)]; simp [fpIt]

lemma tendstoUniformlyOn :
    TendstoUniformlyOn (fpIt φ) (fpL φ) atTop (closedBall (0 : ℂ) R) := by
  have hsum : Summable fun n ↦ k ^ n * r :=
    (summable_geometric_of_lt_one H.hk0 H.hk1).mul_right r
  have hT := tendstoUniformlyOn_tsum_nat hsum (f := fun n z ↦ fpIt φ (n + 1) z - fpIt φ n z)
    (s := closedBall (0 : ℂ) R) (fun n z hz ↦ H.step n hz)
  rw [Metric.tendstoUniformlyOn_iff] at hT ⊢
  intro δ hδ
  filter_upwards [hT δ hδ] with n hn z hz
  have := hn z hz
  rw [dist_eq_norm] at this ⊢
  rw [fpIt_eq_sum, fpL]
  simpa using this

lemma differentiableOn_fpIt (n : ℕ) : DifferentiableOn ℂ (fpIt φ n) (ball (0 : ℂ) R) := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    intro z hz
    have hz' := ball_subset_closedBall hz
    have hv := ih.differentiableAt (isOpen_ball.mem_nhds hz)
    have hq := (H.diff _ (H.mem n hz')).comp z hv
    exact (differentiableAt_id.mul hq).differentiableWithinAt

lemma differentiableOn_fpL : DifferentiableOn ℂ (fpL φ) (ball (0 : ℂ) R) :=
  (H.tendstoUniformlyOn.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall H.differentiableOn_fpIt) isOpen_ball

lemma tendsto_fpIt {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    Tendsto (fun n ↦ fpIt φ n z) atTop (𝓝 (fpL φ z)) :=
  H.tendstoUniformlyOn.tendsto_at hz

lemma fpL_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : fpL φ z ∈ closedBall (0 : ℂ) r :=
  isClosed_closedBall.mem_of_tendsto (H.tendsto_fpIt hz) (Eventually.of_forall fun n ↦ H.mem n hz)

lemma fixed {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : z * φ (fpL φ z) = fpL φ z := by
  have hc : ContinuousAt (fun x ↦ z * φ x) (fpL φ z) :=
    continuousAt_const.mul (H.diff _ (H.fpL_mem hz)).continuousAt
  have t1 : Tendsto (fun n ↦ z * φ (fpIt φ n z)) atTop (𝓝 (z * φ (fpL φ z))) :=
    hc.tendsto.comp (H.tendsto_fpIt hz)
  have t2 : Tendsto (fun n ↦ fpIt φ (n + 1) z) atTop (𝓝 (fpL φ z)) :=
    (H.tendsto_fpIt hz).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique t1 t2

lemma unique {z x : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (hx : x ∈ closedBall (0 : ℂ) r)
    (hfx : z * φ x = x) : x = fpL φ z := by
  have h1 := H.fixed hz
  have hm := H.fpL_mem hz
  have e : ‖x - fpL φ z‖ ≤ k * ‖x - fpL φ z‖ := by
    calc ‖x - fpL φ z‖ = ‖z * (φ x - φ (fpL φ z))‖ := by
          rw [mul_sub, hfx, h1]
      _ ≤ R * (L * ‖x - fpL φ z‖) := by
          rw [norm_mul]
          exact mul_le_mul (mem_closedBall_zero_iff.1 hz) (H.lip _ hx _ hm) (norm_nonneg _)
            H.hR.le
      _ = (R * L) * ‖x - fpL φ z‖ := by ring
      _ ≤ k * ‖x - fpL φ z‖ := mul_le_mul_of_nonneg_right H.hRL (norm_nonneg _)
  have : ‖x - fpL φ z‖ = 0 := by
    have h0 := norm_nonneg (x - fpL φ z)
    nlinarith [H.hk1]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end FPData


/-! ### The map `φ(h) = c⁻¹(2Q(h)/c²)^{−1/2}` -/

/-- `w(h) = 2Q(h)/f″(û₀)`. -/
def wQ (h : ℂ) : ℂ := 2 * Qf h / F2 0

/-- `φ(h) = c⁻¹·w(h)^{−1/2}`. -/
def phiM (h : ℂ) : ℂ := cc⁻¹ * wQ h ^ (-(1 / 2 : ℂ))

/-- `m = 1 − 0.2283`. -/
def mW : ℝ := 0.7717

lemma wQ_re {h : ℂ} (hh : ‖h‖ ≤ 0.7) : mW ≤ (wQ h).re := by
  have h1 := norm_two_Qf_sub hh
  have h2 := abs_re_le_norm (wQ h - 1)
  rw [sub_re, one_re] at h2
  rw [wQ] at h2 ⊢
  unfold mW; linarith [(abs_le.1 (h2.trans h1)).1]

lemma wQ_norm {h : ℂ} (hh : ‖h‖ ≤ 0.7) : mW ≤ ‖wQ h‖ := (wQ_re hh).trans (re_le_norm _)

lemma wQ_slit {h : ℂ} (hh : ‖h‖ ≤ 0.7) : wQ h ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (by norm_num [mW]) (wQ_re hh)))

lemma hasDerivAt_wQ {h : ℂ} (hh : ‖h‖ ≤ 0.7) :
    HasDerivAt wQ (2 * deriv Qf h / F2 0) h := by
  have hd := (differentiableOn_Qf.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (by linarith : ‖h‖ < 1)))).hasDerivAt
  exact (hd.const_mul 2).div_const _

lemma norm_cpow_neg_half (w : ℂ) : ‖w ^ (-(1 / 2 : ℂ))‖ = (√‖w‖)⁻¹ := by
  have e : (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
  rw [e, norm_cpow_real, Real.rpow_neg (norm_nonneg _), Real.sqrt_eq_rpow]

lemma norm_cpow_neg_three_half {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ (-(1 / 2 : ℂ) - 1)‖ = (‖w‖ * √‖w‖)⁻¹ := by
  have e : (-(1 / 2 : ℂ) - 1) = ((-(3 / 2)) : ℝ) := by push_cast; ring
  have hp : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [e, norm_cpow_real, Real.rpow_neg hp.le, Real.sqrt_eq_rpow,
    show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp, Real.rpow_one]

lemma norm_cc : ‖cc‖ = √(√3 / 2) := by
  rw [← normSq_cc, Real.sqrt_sq (norm_nonneg _)]

lemma norm_phiM_le {h : ℂ} (hh : ‖h‖ ≤ 0.7) : ‖phiM h‖ ≤ (√(√3 / 2 * mW))⁻¹ := by
  rw [phiM, norm_mul, norm_inv, norm_cpow_neg_half, norm_cc, ← mul_inv,
    ← Real.sqrt_mul (by positivity)]
  have hm : 0 < mW := by norm_num [mW]
  gcongr
  exact wQ_norm hh

lemma hasDerivAt_phiM {h : ℂ} (hh : ‖h‖ ≤ 0.7) :
    HasDerivAt phiM (cc⁻¹ * (-(1 / 2 : ℂ) * wQ h ^ (-(1 / 2 : ℂ) - 1) *
      (2 * deriv Qf h / F2 0))) h :=
  ((hasDerivAt_wQ hh).cpow_const (wQ_slit hh)).const_mul _

/-- The Lipschitz constant of `φ` on `|h| ≤ 0.7`. -/
def LM : ℝ := 0.81 / (√3 / 2) * (√(√3 / 2) * (mW * √mW))⁻¹

lemma norm_deriv_phiM_le {h : ℂ} (hh : ‖h‖ ≤ 0.7) :
    ‖cc⁻¹ * (-(1 / 2 : ℂ) * wQ h ^ (-(1 / 2 : ℂ) - 1) * (2 * deriv Qf h / F2 0))‖ ≤ LM := by
  have hw0 : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slit hh)
  have hm : 0 < mW := by norm_num [mW]
  have hwn := wQ_norm hh
  simp only [norm_mul, norm_inv, norm_neg, norm_div, norm_one, Complex.norm_ofNat, norm_F2_zero,
    norm_cc, norm_cpow_neg_three_half hw0]
  have hQ := norm_deriv_Qf_le hh
  have h3 : (‖wQ h‖ * √‖wQ h‖)⁻¹ ≤ (mW * √mW)⁻¹ := by
    gcongr
  rw [LM]
  have hs : 0 < √(√3 / 2) := Real.sqrt_pos.2 (by positivity)
  calc (√(√3 / 2))⁻¹ * (1 / 2 * (‖wQ h‖ * √‖wQ h‖)⁻¹ * (2 * ‖deriv Qf h‖ / (√3 / 2)))
      = ‖deriv Qf h‖ / (√3 / 2) * ((√(√3 / 2))⁻¹ * (‖wQ h‖ * √‖wQ h‖)⁻¹) := by ring
    _ ≤ 0.81 / (√3 / 2) * ((√(√3 / 2))⁻¹ * (mW * √mW)⁻¹) := by gcongr
    _ = 0.81 / (√3 / 2) * (√(√3 / 2) * (mW * √mW))⁻¹ := by simp only [mul_inv]


lemma phiM_lip {x y : ℂ} (hx : x ∈ closedBall (0 : ℂ) 0.7) (hy : y ∈ closedBall (0 : ℂ) 0.7) :
    ‖phiM x - phiM y‖ ≤ LM * ‖x - y‖ := by
  have := (convex_closedBall (0 : ℂ) 0.7).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phiM) (fun z hz ↦ (hasDerivAt_phiM (mem_closedBall_zero_iff.1 hz)).hasDerivWithinAt)
    (fun z hz ↦ norm_deriv_phiM_le (mem_closedBall_zero_iff.1 hz)) hy hx
  exact this

lemma sqrt_bounds : 0.9306 ≤ √(√3 / 2) ∧ 0.8784 ≤ √mW := by
  have hs := sqrt3_bounds
  constructor
  · exact Real.le_sqrt_of_sq_le (by nlinarith)
  · exact Real.le_sqrt_of_sq_le (by norm_num [mW])

lemma LM_le : LM ≤ 1.4828 := by
  have hs := sqrt3_bounds
  obtain ⟨h1, h2⟩ := sqrt_bounds
  unfold LM
  unfold mW at h2 ⊢
  generalize √(√3 / 2) = a at h1 ⊢
  generalize √(0.7717 : ℝ) = b at h2 ⊢
  generalize √3 = t at hs ⊢
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have ht : 0 < t := by linarith
  rw [div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  have hq : 0.9306 * (0.7717 * 0.8784) ≤ a * (0.7717 * b) := by gcongr
  nlinarith

lemma fpData : FPData phiM 0.7 0.57 LM 0.85 where
  hr := by norm_num
  hR := by norm_num
  hk0 := by norm_num
  hk1 := by norm_num
  hL0 := (norm_nonneg _).trans (norm_deriv_phiM_le (h := 0) (by norm_num))
  diff x hx := (hasDerivAt_phiM (mem_closedBall_zero_iff.1 hx)).differentiableAt
  bound x hx := by
    have h1 := norm_phiM_le (mem_closedBall_zero_iff.1 hx)
    have hs := sqrt3_bounds
    have h2 : 0.8175 ≤ √(√3 / 2 * mW) := Real.le_sqrt_of_sq_le (by norm_num [mW]; nlinarith)
    have h3 : (√(√3 / 2 * mW))⁻¹ ≤ 0.8175⁻¹ := by gcongr
    nlinarith [norm_nonneg (phiM x)]
  lip x hx y hy := phiM_lip hx hy
  hRL := by nlinarith [LM_le]


/-! ### The explicit saddle data -/

lemma ball_sub_GdW : closedBall w0 0.72 ⊆ GdW := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm] at hw
  have hπ := Real.pi_gt_d2
  have hπ4 := Real.pi_lt_d2
  have e : w = w0 + (w - w0) := by ring
  refine ⟨e ▸ slit_of_norm (by linarith), ?_⟩
  have hw0 : ‖w0‖ = π / 3 := norm_w0
  have h1 : ‖w‖ ≤ π / 3 + 0.72 := by
    calc ‖w‖ = ‖w0 + (w - w0)‖ := by rw [← e]
      _ ≤ ‖w0‖ + ‖w - w0‖ := norm_add_le _ _
      _ ≤ π / 3 + 0.72 := by rw [hw0]; linarith
  have h2 : π / 3 - 0.72 ≤ ‖w‖ := by
    have := norm_sub_norm_le w0 (w0 - w)
    rw [sub_sub_cancel, hw0, norm_sub_rev] at this
    linarith
  rw [V210.infDist_S2pi (by linarith)]
  nlinarith

lemma re_cpow_half_nonneg (w : ℂ) : 0 ≤ (w ^ (1 / 2 : ℂ)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [zero_cpow (by norm_num)]; simp
  rw [cpow_def_of_ne_zero hw, Complex.exp_re]
  refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
  have : (Complex.log w * (1 / 2)).im = arg w / 2 := by
    rw [mul_im, log_im]; norm_num; ring
  rw [this]
  constructor <;> linarith [neg_pi_lt_arg w, arg_le_pi w]

lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]; exact_mod_cast Complex.cpow_nat_inv_pow w two_ne_zero

/-- A square root `u` of `w` with `|w − 1| ≤ 0.2283` and `Re u ≥ 0` has `|u − 1| ≤ 0.1216`. -/
lemma norm_sqrt_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ 0.2283) :
    ‖w ^ (1 / 2 : ℂ) - 1‖ ≤ 0.1216 := by
  set u := w ^ (1 / 2 : ℂ)
  have hre := re_cpow_half_nonneg w
  have hsq : u ^ 2 = w := cpow_half_sq w
  have e : w - 1 = (u - 1) * (u + 1) := by rw [← hsq]; ring
  have hn : ‖u - 1‖ * ‖u + 1‖ ≤ 0.2283 := by rw [← norm_mul, ← e]; exact hw
  have h1 : 1 ≤ ‖u + 1‖ := by
    have := re_le_norm (u + 1)
    rw [add_re, one_re] at this; linarith
  have h2 : 2 - ‖u - 1‖ ≤ ‖u + 1‖ := by
    have := norm_sub_le (u + 1) (u - 1)
    rw [show u + 1 - (u - 1) = (2 : ℂ) by ring, Complex.norm_ofNat] at this
    linarith
  have h0 := norm_nonneg (u - 1)
  have h3 : ‖u - 1‖ ≤ 0.2283 := by nlinarith
  nlinarith

lemma cc_bounds : 0.8988 ≤ ca ∧ 0.2408 ≤ cb ∧ cb ≤ 0.241 ∧ ‖cc‖ ≤ 0.9307 := by
  have hs := sqrt3_bounds
  have hca := ca_sq
  have hcb := cb_sq
  have ha0 : 0 ≤ ca := Real.sqrt_nonneg _
  have hb0 : 0 ≤ cb := Real.sqrt_nonneg _
  have hc := normSq_cc
  have hc0 := norm_nonneg cc
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The bounds on `c·u` for `|u − 1| ≤ 0.1216`. -/
lemma cc_mul_bounds {u : ℂ} (hu : ‖u - 1‖ ≤ 0.1216) :
    0.785 ≤ (cc * u).re ∧ 0.127 ≤ (cc * u).im ∧ (cc * u).im ≤ 0.355 ∧ ‖cc * u‖ ≤ 1.044 := by
  obtain ⟨ha, hb, hb', hc⟩ := cc_bounds
  have e : cc * u = cc + cc * (u - 1) := by ring
  have hn : ‖cc * (u - 1)‖ ≤ 0.9307 * 0.1216 := by
    rw [norm_mul]; exact mul_le_mul hc hu (norm_nonneg _) (by norm_num)
  have hr := abs_re_le_norm (cc * (u - 1))
  have hi := abs_im_le_norm (cc * (u - 1))
  have hre : (cc * u).re = ca + (cc * (u - 1)).re := by rw [e, add_re]; rfl
  have him : (cc * u).im = cb + (cc * (u - 1)).im := by rw [e, add_im]; rfl
  have hnorm : ‖cc * u‖ ≤ ‖cc‖ + ‖cc * (u - 1)‖ := by rw [e]; exact norm_add_le _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre]; linarith [(abs_le.1 hr).1]
  · rw [him]; linarith [(abs_le.1 hi).1]
  · rw [him]; linarith [(abs_le.1 hi).2]
  · linarith

/-- `𝗌(x) = x·c·(2Q(x)/c²)^{1/2}`, the point with `û(𝗌(x)) = û₀ + x`. -/
def spX (x : ℝ) : ℂ := (x : ℂ) * (cc * wQ x ^ (1 / 2 : ℂ))

lemma spX_bounds {x : ℝ} (hx : |x| ≤ 0.7) :
    0.785 ≤ (cc * wQ x ^ (1 / 2 : ℂ)).re ∧ 0.127 ≤ (cc * wQ x ^ (1 / 2 : ℂ)).im ∧
      (cc * wQ x ^ (1 / 2 : ℂ)).im ≤ 0.355 ∧ ‖cc * wQ x ^ (1 / 2 : ℂ)‖ ≤ 1.044 := by
  have hx' : ‖(x : ℂ)‖ ≤ 0.7 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  exact cc_mul_bounds (norm_sqrt_sub_one (norm_two_Qf_sub hx'))

lemma spX_fixed {x : ℝ} (hx : |x| ≤ 0.7) : spX x * phiM x = x := by
  have hx' : ‖(x : ℂ)‖ ≤ 0.7 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hw0 : wQ x ≠ 0 := slitPlane_ne_zero (wQ_slit hx')
  have hu : wQ x ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h; apply hw0; rw [← cpow_half_sq (wQ x), h]; ring
  rw [spX, phiM, cpow_neg]
  field_simp [cc_ne, hu]

lemma norm_spX {x : ℝ} (hx : |x| ≤ 0.7) : ‖spX x‖ ≤ |x| * 1.044 := by
  rw [spX, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (spX_bounds hx).2.2.2 (abs_nonneg x)

lemma fpL_spX {x : ℝ} (hx : |x| ≤ 0.5) : FPData.fpL phiM (spX x) = x := by
  have hx7 : |x| ≤ 0.7 := by linarith
  have hz : spX x ∈ closedBall (0 : ℂ) 0.57 := by
    rw [mem_closedBall_zero_iff]; have := norm_spX hx7; nlinarith [abs_nonneg x]
  have hm : (x : ℂ) ∈ closedBall (0 : ℂ) 0.7 := by
    rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (fpData.unique hz hm (spX_fixed hx7)).symm

/-- The Morse identity: `Φ̂(û₀ + h(𝗌)) = A₁ − 𝗌²/2`. -/
lemma phiW_fpL {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 0.57) :
    PhiW (w0 + FPData.fpL phiM z) = A1 - z ^ 2 / 2 := by
  have hm := fpData.fpL_mem hz
  have hfix := fpData.fixed hz
  generalize FPData.fpL phiM z = h at hm hfix ⊢
  have hh : ‖h‖ ≤ 0.7 := mem_closedBall_zero_iff.1 hm
  have hw0 : wQ h ≠ 0 := slitPlane_ne_zero (wQ_slit hh)
  have hsq := cpow_half_sq (wQ h)
  rw [phiM, cpow_neg] at hfix
  generalize wQ h ^ (1 / 2 : ℂ) = u at hsq hfix
  have hu : u ≠ 0 := by rintro rfl; apply hw0; rw [← hsq]; ring
  have hc0 : F2 0 ≠ 0 := by rw [← cc_sq]; exact pow_ne_zero 2 cc_ne
  have hP : PhiW (w0 + h) = A1 - psiF h := by
    rw [psiF, PsiA_eq]; ring
  have hQ : Qf h = wQ h * F2 0 / 2 := by rw [wQ]; field_simp
  have key : h ^ 2 * wQ h = z ^ 2 / F2 0 := by
    rw [← hsq, ← hfix, ← cc_sq]; field_simp
  rw [hP, psiF_eq, hQ, show h ^ 2 * (wQ h * F2 0 / 2) = h ^ 2 * wQ h * F2 0 / 2 by ring, key]
  field_simp


lemma spX_re_im (x : ℝ) : (spX x).re = x * (cc * wQ x ^ (1 / 2 : ℂ)).re ∧
    (spX x).im = x * (cc * wQ x ^ (1 / 2 : ℂ)).im := by
  rw [spX]; exact ⟨re_ofReal_mul _ _, im_ofReal_mul _ _⟩

/-- **The explicit saddle data**: `R = 0.57`, `ρ₁ = 0.72`, `d = 0.35`,
`𝗌^± = ±0.35·c·(2Q(±0.35)/c²)^{1/2}`. -/
def saddleX : SaddleData where
  uh s := w0 + FPData.fpL phiM s
  R := 0.57
  ρ1 := 0.72
  d := 0.35
  sp := spX 0.35
  sm := spX (-0.35)
  hR := by norm_num
  hR1 := by norm_num
  hρ1 := by norm_num
  hball := ball_sub_GdW
  diff := (differentiableOn_const _).add fpData.differentiableOn_fpL
  maps s hs := by
    have := fpData.fpL_mem (ball_subset_closedBall hs)
    rw [mem_closedBall_zero_iff] at this
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  phi s hs := phiW_fpL (ball_subset_closedBall hs)
  hd := by norm_num
  hdρ := by norm_num
  sp_norm := (norm_spX (by norm_num [abs_of_pos])).trans_lt (by norm_num [abs_of_pos])
  sm_norm := (norm_spX (by norm_num [abs_of_neg])).trans_lt (by norm_num [abs_of_neg])
  sp_eq := by
    rw [fpL_spX (by norm_num [abs_of_pos])]
  sm_eq := by
    rw [fpL_spX (by norm_num [abs_of_neg])]; push_cast; ring
  sp_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := 0.35) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1]; nlinarith
  sp_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := 0.35) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).2]; nlinarith
  sp_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := 0.35) (by norm_num [abs_of_pos])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith
  sm_re := by
    obtain ⟨h1, -, -, -⟩ := spX_bounds (x := -0.35) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1]; nlinarith
  sm_im := by
    obtain ⟨-, h2, -, -⟩ := spX_bounds (x := -0.35) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).2]; nlinarith
  sm_cone := by
    obtain ⟨h1, h2, h3, -⟩ := spX_bounds (x := -0.35) (by norm_num [abs_of_neg])
    rw [(spX_re_im _).1, (spX_re_im _).2]; nlinarith

lemma saddleX_sp_re : 0.27475 ≤ saddleX.sp.re := by
  obtain ⟨h1, -, -, -⟩ := spX_bounds (x := 0.35) (by norm_num [abs_of_pos])
  change 0.27475 ≤ (spX 0.35).re
  rw [(spX_re_im _).1]; nlinarith

lemma saddleX_sm_re : saddleX.sm.re ≤ -0.27475 := by
  obtain ⟨h1, -, -, -⟩ := spX_bounds (x := -0.35) (by norm_num [abs_of_neg])
  change (spX (-0.35)).re ≤ -0.27475
  rw [(spX_re_im _).1]; nlinarith

end MockTheta.V211
