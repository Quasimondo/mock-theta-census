module

public import QSeries.Borel.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Vertical line integrals `∫ e^{t(a+iy)} G(a+iy) dy` of functions with `|w|⁻²` decay

For `G` holomorphic on the half-plane `Re w > b ≥ 0` with `‖G(w)‖ ≤ C/‖w‖²` there
(`LineDecay G b C`), and `lineInt G t a = ∫_ℝ e^{t(a+iy)} G(a+iy) dy` (`t : ℝ`, `a > b`):

* `LineDecay.integrable_line`, `LineDecay.norm_lineInt_le`: the integral converges absolutely
  and `‖lineInt G t a‖ ≤ e^{ta}·C·π/a`;
* `LineDecay.lineInt_eq`: **the integral does not depend on the line**: `lineInt G t a =
  lineInt G t a'` for `a, a' > b` (Cauchy's theorem on rectangles, the horizontal sides being
  `O(1/Y²)`);
* `LineDecay.lineInt_eq_zero`: for `t ≤ 0` the integral vanishes (move the line to `+∞`);
* `LineDecay.hasDerivAt_lineInt`: if also `w ↦ wG(w)` has `|w|⁻²` decay, then
  `d/dt lineInt G t a = lineInt (w ↦ wG(w)) t a` (differentiation under the integral sign).

Auxiliary: `integral_inv_sq_add`: `∫_ℝ (a² + y²)⁻¹ dy = π/a` for `a > 0`.
-/

@[expose] public section

open Complex Set Filter MeasureTheory Topology
open scoped Real Interval

noncomputable section

namespace QSeries.Borel

/-- The vertical line integral `∫_ℝ e^{t(a+iy)} G(a+iy) dy`. -/
def lineInt (G : ℂ → ℂ) (t a : ℝ) : ℂ :=
  ∫ y : ℝ, cexp (t * (a + y * I)) * G (a + y * I)

/-- `G` is holomorphic on `Re w > b` and `‖G w‖ ≤ C/‖w‖²` there. -/
structure LineDecay (G : ℂ → ℂ) (b C : ℝ) : Prop where
  diff : DifferentiableOn ℂ G {w : ℂ | b < w.re}
  bound : ∀ w : ℂ, b < w.re → ‖G w‖ ≤ C / ‖w‖ ^ 2

lemma norm_sq_line (a y : ℝ) : ‖(a : ℂ) + y * I‖ ^ 2 = a ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

lemma norm_exp_line (t a y : ℝ) : ‖cexp (t * (a + y * I))‖ = Real.exp (t * a) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma integrable_inv_sq_add {a : ℝ} (ha : a ≠ 0) :
    Integrable fun y : ℝ => (a ^ 2 + y ^ 2)⁻¹ := by
  have h := (integrable_inv_one_add_sq.comp_div ha).const_mul (a ^ 2)⁻¹
  refine h.congr (Eventually.of_forall fun y => ?_)
  have : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp

lemma integral_inv_sq_add {a : ℝ} (ha : 0 < a) : ∫ y : ℝ, (a ^ 2 + y ^ 2)⁻¹ = π / a := by
  have e : ∀ y : ℝ, (a ^ 2 + y ^ 2)⁻¹ = (a ^ 2)⁻¹ * (1 + (y / a) ^ 2)⁻¹ := by
    intro y; field_simp
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun y => (1 + y ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, abs_of_pos ha, smul_eq_mul]
  field_simp

lemma integrable_of_le_inv_sq {h : ℝ → ℂ} {a M : ℝ} (ha : a ≠ 0)
    (hm : AEStronglyMeasurable h) (hb : ∀ y, ‖h y‖ ≤ M * (a ^ 2 + y ^ 2)⁻¹) : Integrable h :=
  ((integrable_inv_sq_add ha).const_mul M).mono' hm (Eventually.of_forall hb)

lemma norm_integral_le_inv_sq {h : ℝ → ℂ} {a M : ℝ} (ha : 0 < a)
    (hb : ∀ y, ‖h y‖ ≤ M * (a ^ 2 + y ^ 2)⁻¹) : ‖∫ y, h y‖ ≤ M * π / a := by
  calc ‖∫ y, h y‖ ≤ ∫ y, M * (a ^ 2 + y ^ 2)⁻¹ :=
        norm_integral_le_of_norm_le ((integrable_inv_sq_add ha.ne').const_mul M)
          (Eventually.of_forall hb)
    _ = M * π / a := by rw [integral_const_mul, integral_inv_sq_add ha]; ring

namespace LineDecay

variable {G : ℂ → ℂ} {b C : ℝ}

lemma C_nonneg (hG : LineDecay G b C) : 0 ≤ C := by
  have hb1 : b < |b| + 1 := by have := le_abs_self b; linarith
  have h := hG.bound ((|b| + 1 : ℝ) : ℂ) (by simpa using hb1)
  have hp : 0 < ‖((|b| + 1 : ℝ) : ℂ)‖ ^ 2 := by
    have : ((|b| + 1 : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith [abs_nonneg b]
    positivity
  have := (norm_nonneg _).trans h
  rwa [le_div_iff₀ hp, zero_mul] at this

lemma continuous_line (hG : LineDecay G b C) {a : ℝ} (ha : b < a) :
    Continuous fun y : ℝ => G (a + y * I) :=
  hG.diff.continuousOn.comp_continuous (by fun_prop) (fun y => by simpa using ha)

lemma bound_line (hG : LineDecay G b C) {a : ℝ} (_hb : 0 ≤ b) (ha : b < a) (y : ℝ) :
    ‖G (a + y * I)‖ ≤ C * (a ^ 2 + y ^ 2)⁻¹ := by
  have h := hG.bound (a + y * I) (by simpa using ha)
  rwa [norm_sq_line, div_eq_mul_inv] at h

lemma bound_integrand (hG : LineDecay G b C) {a : ℝ} (hb : 0 ≤ b) (ha : b < a) (t y : ℝ) :
    ‖cexp (t * (a + y * I)) * G (a + y * I)‖ ≤ (Real.exp (t * a) * C) * (a ^ 2 + y ^ 2)⁻¹ := by
  rw [norm_mul, norm_exp_line, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hG.bound_line hb ha y) (Real.exp_pos _).le

lemma integrable_line (hG : LineDecay G b C) {a : ℝ} (hb : 0 ≤ b) (ha : b < a) (t : ℝ) :
    Integrable fun y : ℝ => cexp (t * (a + y * I)) * G (a + y * I) :=
  integrable_of_le_inv_sq (by linarith : a ≠ 0)
    ((by fun_prop : Continuous fun y : ℝ => cexp (t * (a + y * I))).mul
      (hG.continuous_line ha)).aestronglyMeasurable
    (hG.bound_integrand hb ha t)

lemma norm_lineInt_le (hG : LineDecay G b C) {a : ℝ} (hb : 0 ≤ b) (ha : b < a) (t : ℝ) :
    ‖lineInt G t a‖ ≤ Real.exp (t * a) * C * π / a :=
  norm_integral_le_inv_sq (by linarith) (hG.bound_integrand hb ha t)

lemma exp_le_of_mem_uIcc {t a a' x : ℝ} (hx : x ∈ [[a, a']]) :
    Real.exp (t * x) ≤ Real.exp (t * a) + Real.exp (t * a') := by
  have h : t * x ≤ t * a ∨ t * x ≤ t * a' := by
    rcases mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases le_total 0 t with ht | ht
      · right; exact mul_le_mul_of_nonneg_left h2 ht
      · left; exact mul_le_mul_of_nonpos_left h1 ht
    · rcases le_total 0 t with ht | ht
      · left; exact mul_le_mul_of_nonneg_left h2 ht
      · right; exact mul_le_mul_of_nonpos_left h1 ht
  rcases h with h | h
  · have := Real.exp_le_exp.2 h; have := Real.exp_pos (t * a'); linarith
  · have := Real.exp_le_exp.2 h; have := Real.exp_pos (t * a); linarith

/-- Horizontal sides of the rectangle are `O(1/Y²)`. -/
lemma norm_horizontal_le (hG : LineDecay G b C) {a a' : ℝ} (ha : b < a) (ha' : b < a')
    (t Y : ℝ) (hY : 0 < |Y|) :
    ‖∫ x in a..a', cexp (t * (x + Y * I)) * G (x + Y * I)‖ ≤
      (Real.exp (t * a) + Real.exp (t * a')) * C / Y ^ 2 * |a' - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' : x ∈ [[a, a']] := uIoc_subset_uIcc hx
  have hbx : b < x := by
    rcases mem_uIcc.1 hx' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  rw [norm_mul]
  have e1 : ‖cexp (t * (x + Y * I))‖ = Real.exp (t * x) := by
    rw [Complex.norm_exp]; congr 1; simp
  rw [e1]
  have h2 : ‖G (x + Y * I)‖ ≤ C / Y ^ 2 := by
    refine (hG.bound _ (by simpa using hbx)).trans ?_
    have hC := hG.C_nonneg
    have hle : Y ^ 2 ≤ ‖(x : ℂ) + Y * I‖ ^ 2 := by rw [norm_sq_line]; nlinarith
    have := abs_pos.1 hY
    exact div_le_div_of_nonneg_left hC (by positivity) hle
  rw [mul_div_assoc]
  exact mul_le_mul (exp_le_of_mem_uIcc hx') h2 (norm_nonneg _) (by positivity)

/-- **The line integral does not depend on the line.** -/
theorem lineInt_eq (hG : LineDecay G b C) (hb : 0 ≤ b) (t : ℝ) {a a' : ℝ} (ha : b < a)
    (ha' : b < a') : lineInt G t a = lineInt G t a' := by
  set f : ℂ → ℂ := fun w => cexp (t * w) * G w with hf
  have hfd : DifferentiableOn ℂ f {w : ℂ | b < w.re} :=
    ((differentiable_id.const_mul (t : ℂ)).cexp.differentiableOn).mul hG.diff
  have hrect : ∀ Y : ℝ,
      (∫ x : ℝ in a..a', f (x + ((-Y : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a..a', f (x + ((id Y : ℝ) : ℂ) * I)) +
        I • (∫ y : ℝ in (-Y)..Y, f (a' + y * I)) - I • (∫ y : ℝ in (-Y)..Y, f (a + y * I)) = 0 := by
    intro Y
    have := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -Y⟩ ⟨a', Y⟩ ?_
    · simpa using this
    refine hfd.mono ?_
    intro w hw
    rcases hw with ⟨hw1, _⟩
    simp only [mem_preimage] at hw1
    change b < w.re
    rcases mem_uIcc.1 hw1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  -- limits
  have hV : ∀ c : ℝ, b < c → Tendsto (fun Y : ℝ => ∫ y : ℝ in (-Y)..Y, f (c + y * I)) atTop
      (𝓝 (lineInt G t c)) := fun c hc =>
    intervalIntegral_tendsto_integral (hG.integrable_line hb hc t) tendsto_neg_atTop_atBot
      tendsto_id
  have hH : ∀ g : ℝ → ℝ, (∀ Y, |g Y| = |Y|) →
      Tendsto (fun Y : ℝ => ∫ x : ℝ in a..a', f (x + ((g Y : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro g hg
    have hsq : ∀ Y : ℝ, (g Y) ^ 2 = Y ^ 2 := by
      intro Y; rw [← sq_abs, hg Y, sq_abs]
    have hlim : Tendsto (fun Y : ℝ => (Real.exp (t * a) + Real.exp (t * a')) * C / Y ^ 2 *
        |a' - a|) atTop (𝓝 0) := by
      have : Tendsto (fun Y : ℝ => Y ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have h2 := (tendsto_const_nhds (x := (Real.exp (t * a) + Real.exp (t * a')) * C)).div_atTop
        this
      simpa using h2.mul_const |a' - a|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have := hG.norm_horizontal_le ha ha' t (g Y) (by rw [hg Y]; exact abs_pos.2 hY.ne')
    rwa [hsq] at this
  have htot := (((hH (fun Y => -Y) (fun Y => abs_neg Y)).sub (hH id (fun Y => rfl))).add
    ((hV a' ha').const_smul I)).sub ((hV a ha).const_smul I)
  have h0 := (tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℝ))).congr
    fun Y => (hrect Y).symm
  have := tendsto_nhds_unique htot h0
  simp only [sub_zero, zero_add, smul_eq_mul] at this
  have h2 : I * (lineInt G t a' - lineInt G t a) = 0 := by rw [mul_sub]; exact this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h I_ne_zero
  · exact (sub_eq_zero.1 h).symm

/-- For `t ≤ 0` the line integral vanishes. -/
theorem lineInt_eq_zero (hG : LineDecay G b C) (hb : 0 ≤ b) {t : ℝ} (ht : t ≤ 0) {a : ℝ}
    (ha : b < a) : lineInt G t a = 0 := by
  have hC := hG.C_nonneg
  have hle : ∀ a' : ℝ, a ≤ a' → ‖lineInt G t a‖ ≤ C * π / a' := by
    intro a' haa
    have ha' : b < a' := by linarith
    rw [hG.lineInt_eq hb t ha ha']
    refine (hG.norm_lineInt_le hb ha' t).trans ?_
    have hp : 0 < a' := by linarith
    have : Real.exp (t * a') ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht hp.le)
    rw [div_le_div_iff_of_pos_right hp]
    have : 0 ≤ C * π := by positivity
    nlinarith
  have hlim : Tendsto (fun a' : ℝ => C * π / a') atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have : ‖lineInt G t a‖ ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop a).mono fun a' h => hle a' h)
  exact norm_le_zero_iff.1 this

/-- **Differentiation under the integral sign in `t`.** -/
theorem hasDerivAt_lineInt (hG : LineDecay G b C) {C' : ℝ}
    (hG' : LineDecay (fun w => w * G w) b C') (hb : 0 ≤ b) {a : ℝ} (ha : b < a) (t : ℝ) :
    HasDerivAt (fun t : ℝ => lineInt G t a) (lineInt (fun w => w * G w) t a) t := by
  have hapos : 0 < a := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (x : ℝ) (y : ℝ) => cexp (x * (a + y * I)) * G (a + y * I))
    (F' := fun (x : ℝ) (y : ℝ) => cexp (x * (a + y * I)) * ((a + y * I) * G (a + y * I)))
    (x₀ := t) (s := Metric.ball t 1)
    (bound := fun y => (Real.exp ((|t| + 1) * a) * C') * (a ^ 2 + y ^ 2)⁻¹)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun x => (hG.integrable_line hb ha x).aestronglyMeasurable)
    (hG.integrable_line hb ha t)
    (hG'.integrable_line hb ha t).aestronglyMeasurable ?_
    ((integrable_inv_sq_add hapos.ne').const_mul _) ?_
  · exact key.2
  · refine Eventually.of_forall fun y x hx => ?_
    refine (hG'.bound_integrand hb ha x y).trans ?_
    have hC' := hG'.C_nonneg
    gcongr
    have : |x - t| < 1 := by simpa [Real.dist_eq] using hx
    have : x ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub x t
      have := le_abs_self x
      linarith
    nlinarith
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => cexp (x * (a + y * I)))
        (cexp (x * (a + y * I)) * (1 * (a + y * I))) x :=
      ((hasDerivAt_id x).ofReal_comp.mul_const _).cexp
    have := h1.mul_const (G (a + y * I))
    convert this using 1
    ring

end LineDecay

end QSeries.Borel
