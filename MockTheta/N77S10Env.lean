module

public import MockTheta.Clausen
public import MockTheta.N77DP102iii
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# v281 Theorem 320 (1): the envelope `g(a) ≤ a²/2 + I₁(a) − a²/8 − (ln 2/2)a`

Notation of v281 §2: `V(w) = −w²/4 − Li₂(−e^w)` (`n77_s10_V`), `w₊ = 2πi/3`,
`I₂(x) = π²/12 − Re V(−x + w₊)` (`n77_s10_I2`; v118: `I₂(x) = ∫₀ˣ ½ ln(2 cosh u − 1) du`),
`I₁(a) = ∫₀ᵃ ln(1 + e^{−u}) du = Li₂(−e^{−a}) + π²/12` (`n77_s10_I1`),
`g(a) = sup_{x ≥ 0} (ax/2 − I₂(x))` (`n77_s10_g`), and
`K(a) = a²/2 + I₁(a) − a²/8 − (ln 2/2)a` (`n77_s10_K`).

* `n77_s10_I2_zero`, `n77_s10_I2_deriv`: `I₂(0) = 0` and `I₂′(x) = ½ ln(eˣ − 1 + e^{−x})`
  (`= ½ ln(2 cosh x − 1)`, `n77_s10_al`);
* `n77_s10_main`: `ax/2 − I₂(x) ≤ K(a)` for all `a, x ≥ 0` (the AM–GM step of the proof of
  Theorem 320 (1), along the curve `a = ln(2 cosh x − 1)` of maxima, where it reduces to the
  polynomial inequality `4Y⁵(Y² − Y + 1) ≤ (Y² + 1)⁴`);
* `n77_s10_tail`: `ax/2 − I₂(x) ≤ (a(a + 2)/2 − I₂(a + 2)) − (x − a − 2)/2` for `x ≥ a + 2`;
* `n77_s10_g_le`, `n77_s10_le_g`, `n77_s10_g_nonneg`: `ax/2 − I₂(x) ≤ g(a) ≤ K(a)`, `0 ≤ g(a)`.
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189

/-- `V(w) = −w²/4 − Li₂(−e^w)`. -/
def n77_s10_V (w : ℂ) : ℂ := -(w ^ 2 / 4) - Li2c (-cexp w)

/-- `w₊ = 2πi/3`. -/
def n77_s10_wp : ℂ := 2 * π * I / 3

/-- `I₂(x) = π²/12 − Re V(−x + 2πi/3)`. -/
def n77_s10_I2 (x : ℝ) : ℝ := π ^ 2 / 12 - (n77_s10_V (-(x : ℂ) + n77_s10_wp)).re

/-- `α(x) = ln(eˣ − 1 + e^{−x}) = ln(2 cosh x − 1)`. -/
def n77_s10_al (x : ℝ) : ℝ := Real.log (Real.exp x - 1 + Real.exp (-x))

/-- `I₁(a) = Li₂(−e^{−a}) + π²/12 = ∫₀ᵃ ln(1 + e^{−u}) du`. -/
def n77_s10_I1 (a : ℝ) : ℝ := Li2R (-Real.exp (-a)) + π ^ 2 / 12

/-- `K(a) = 3a²/8 + I₁(a) − (ln 2/2)a`. -/
def n77_s10_K (a : ℝ) : ℝ := 3 / 8 * a ^ 2 + n77_s10_I1 a - Real.log 2 / 2 * a

/-- `g(a) = sup_{x ≥ 0} (ax/2 − I₂(x))`. -/
def n77_s10_g (a : ℝ) : ℝ := ⨆ x : Ici (0 : ℝ), (a * (x : ℝ) / 2 - n77_s10_I2 x)

/-! ### `V` and `I₂` -/

lemma n77_s10_exp_wp : cexp n77_s10_wp = -(1 / 2) + (√3 / 2 : ℝ) * I := by
  have h : n77_s10_wp = ((2 * π / 3 : ℝ) : ℂ) * I := by rw [n77_s10_wp]; push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hc, hs]; push_cast; ring

lemma n77_s10_hasDerivAt_V {w : ℂ} (hw : -cexp w ∈ Uslit) :
    HasDerivAt n77_s10_V (-(w / 2) + Complex.log (1 + cexp w)) w := by
  have h1 := (hasDerivAt_Li2c hw).comp w ((Complex.hasDerivAt_exp w).neg)
  have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 4) (w / 2) w := by
    convert (hasDerivAt_pow 2 w).div_const 4 using 1; ring
  have hz : -cexp w ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero w)
  have h : HasDerivAt n77_s10_V (-(w / 2) - fL (-cexp w) * -cexp w) w := h2.neg.sub h1
  refine h.congr_deriv ?_
  rw [fL_eq hz, div_mul_cancel₀ _ hz]
  ring

lemma n77_s10_mem_Uslit (x : ℝ) : -cexp (-(x : ℂ) + n77_s10_wp) ∈ Uslit := by
  rw [mem_Ud]; right
  rw [Complex.exp_add, n77_s10_exp_wp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  simp only [neg_im, mul_im, ofReal_re, ofReal_im, add_im, neg_re, div_ofNat_im, one_im,
    mul_re, I_re, I_im, add_re, one_re]
  have : 0 < Real.exp (-x) * (√3 / 2) := by positivity
  intro h; nlinarith

/-- `|1 + e^{−x}e^{2πi/3}|² = 1 − e^{−x} + e^{−2x}`. -/
lemma n77_s10_norm_sq (x : ℝ) :
    ‖1 + cexp (-(x : ℂ) + n77_s10_wp)‖ ^ 2 = 1 - Real.exp (-x) + Real.exp (-x) ^ 2 := by
  rw [Complex.exp_add, n77_s10_exp_wp, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, neg_re, div_ofNat_re, I_re, I_im,
    add_im, one_im, mul_im, neg_im, div_ofNat_im]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

lemma n77_s10_al_eq (x : ℝ) :
    n77_s10_al x = x + Real.log (‖1 + cexp (-(x : ℂ) + n77_s10_wp)‖ ^ 2) := by
  rw [n77_s10_norm_sq, n77_s10_al]
  have hp : 0 < 1 - Real.exp (-x) + Real.exp (-x) ^ 2 := by nlinarith [Real.exp_pos (-x)]
  have hx : x + Real.log (1 - Real.exp (-x) + Real.exp (-x) ^ 2) =
      Real.log (Real.exp x * (1 - Real.exp (-x) + Real.exp (-x) ^ 2)) := by
    rw [Real.log_mul (Real.exp_pos x).ne' hp.ne', Real.log_exp]
  rw [hx]
  congr 1
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (1 - Real.exp (-x)) * e

/-- `I₂′(x) = α(x)/2`. -/
lemma n77_s10_I2_deriv (x : ℝ) : HasDerivAt n77_s10_I2 (n77_s10_al x / 2) x := by
  have hV : HasDerivAt (fun z : ℂ ↦ n77_s10_V (-z + n77_s10_wp))
      (-(-((-(x : ℂ) + n77_s10_wp) / 2) + Complex.log (1 + cexp (-(x : ℂ) + n77_s10_wp)))) x := by
    have h := (n77_s10_hasDerivAt_V (n77_s10_mem_Uslit x)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).neg.add_const n77_s10_wp)
    exact h.congr_deriv (by simp)
  have hR : HasDerivAt n77_s10_I2 _ x := (hV.real_of_complex).const_sub (π ^ 2 / 12)
  refine hR.congr_deriv ?_
  rw [n77_s10_al_eq]
  have hn : 0 < ‖1 + cexp (-(x : ℂ) + n77_s10_wp)‖ := by
    have h2 := n77_s10_norm_sq x
    have h3 : (0 : ℝ) < ‖1 + cexp (-(x : ℂ) + n77_s10_wp)‖ ^ 2 := by
      rw [h2]; nlinarith [Real.exp_pos (-x)]
    rcases (norm_nonneg (1 + cexp (-(x : ℂ) + n77_s10_wp))).lt_or_eq with h | h
    · exact h
    · rw [← h] at h3; simp at h3
  simp only [neg_add_rev, neg_neg, add_re, neg_re, div_ofNat_re, ofReal_re, Complex.log_re]
  rw [Real.log_pow, n77_s10_wp]
  simp
  ring

lemma n77_s10_V_wp : (n77_s10_V n77_s10_wp).re = π ^ 2 / 12 := by
  have h : -cexp n77_s10_wp = cexp (((-(π / 3) : ℝ) : ℂ) * I) := by
    rw [n77_s10_exp_wp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hn : ‖cexp (((-(π / 3) : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 : cexp (((-(π / 3) : ℝ) : ℂ) * I) ≠ 1 := by
    rw [← h, n77_s10_exp_wp]
    intro e
    have := congrArg Complex.re e
    simp at this
  rw [n77_s10_V, h, Li2c_eq_Li2 hn.le h1, Li2_exp, Cc2_neg,
    Cc2_eq (by positivity) (by linarith [Real.pi_pos])]
  simp only [n77_s10_wp, sub_re, neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im]
  have : ((2 * π * I / 3 : ℂ) ^ 2 / 4).re = -(π ^ 2 / 9) := by
    have e : (2 * π * I / 3 : ℂ) ^ 2 / 4 = ((-(π ^ 2 / 9) : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [e, ofReal_re]
  rw [this]
  ring

lemma n77_s10_I2_zero : n77_s10_I2 0 = 0 := by
  rw [n77_s10_I2]; simp [n77_s10_V_wp]

/-! ### `α` -/

lemma n77_s10_E_pos (x : ℝ) : 0 < Real.exp x - 1 + Real.exp (-x) := by
  have h := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  nlinarith [Real.exp_pos x, Real.exp_pos (-x)]

lemma n77_s10_E_ge (x : ℝ) : 1 ≤ Real.exp x - 1 + Real.exp (-x) := by
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x, Real.exp_pos (-x), sq_nonneg (Real.exp x - Real.exp (-x))]

lemma n77_s10_al_nonneg (x : ℝ) : 0 ≤ n77_s10_al x := Real.log_nonneg (n77_s10_E_ge x)

lemma n77_s10_al_zero : n77_s10_al 0 = 0 := by simp [n77_s10_al]

lemma n77_s10_al_cont : Continuous n77_s10_al := by
  unfold n77_s10_al
  exact Continuous.log (by fun_prop) fun x ↦ (n77_s10_E_pos x).ne'

lemma n77_s10_al_mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : n77_s10_al u ≤ n77_s10_al v := by
  refine Real.log_le_log (n77_s10_E_pos u) ?_
  have habs : |u| ≤ |v| := by rw [abs_of_nonneg hu, abs_of_nonneg (hu.trans huv)]; exact huv
  have h := Real.cosh_le_cosh.2 habs
  rw [Real.cosh_eq, Real.cosh_eq] at h
  linarith

lemma n77_s10_al_ge {x : ℝ} (hx : 1 ≤ x) : x - Real.log 2 ≤ n77_s10_al x := by
  have he : 2 ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
  have h : Real.exp x / 2 ≤ Real.exp x - 1 + Real.exp (-x) := by
    have := Real.exp_pos (-x); linarith
  have := Real.log_le_log (by positivity) h
  rw [Real.log_div (Real.exp_pos x).ne' (by norm_num), Real.log_exp] at this
  unfold n77_s10_al; linarith

lemma n77_s10_hasDerivAt_al (x : ℝ) :
    HasDerivAt n77_s10_al ((Real.exp x - Real.exp (-x)) / (Real.exp x - 1 + Real.exp (-x))) x := by
  have h : HasDerivAt (fun x ↦ Real.exp x - 1 + Real.exp (-x)) (Real.exp x - Real.exp (-x)) x := by
    have := ((Real.hasDerivAt_exp x).sub_const 1).add ((hasDerivAt_neg' x).exp)
    convert this using 1; ring
  exact h.log (n77_s10_E_pos x).ne'

/-! ### `I₁` and `K` -/

lemma n77_s10_I1_cont : ContinuousOn n77_s10_I1 (Ici 0) := by
  unfold n77_s10_I1
  refine ContinuousOn.add ?_ continuousOn_const
  refine continuousOn_Li2R.comp (by fun_prop) fun a ha ↦ ?_
  have h1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by simp at ha; linarith)
  have h2 := Real.exp_pos (-a)
  constructor <;> linarith

lemma n77_s10_hasDerivAt_I1 {a : ℝ} (ha : 0 < a) :
    HasDerivAt n77_s10_I1 (Real.log (1 + Real.exp (-a))) a :=
  (n77_hasDerivAt_Li2_neg ha).add_const _

lemma n77_s10_I1_zero : n77_s10_I1 0 = 0 := by
  simp [n77_s10_I1, n77_Li2_neg_one]

/-- `K′(a) = 3a/4 + ln(1 + e^{−a}) − (ln 2)/2`. -/
def n77_s10_Kd (a : ℝ) : ℝ := 3 / 4 * a + Real.log (1 + Real.exp (-a)) - Real.log 2 / 2

lemma n77_s10_hasDerivAt_K {a : ℝ} (ha : 0 < a) : HasDerivAt n77_s10_K (n77_s10_Kd a) a := by
  have h := (((hasDerivAt_pow 2 a).const_mul (3 / 8)).add (n77_s10_hasDerivAt_I1 ha)).sub
    ((hasDerivAt_id a).const_mul (Real.log 2 / 2))
  convert h using 1
  · ext b; simp [n77_s10_K]
  · simp [n77_s10_Kd]; ring

lemma n77_s10_K_cont : ContinuousOn n77_s10_K (Ici 0) := by
  unfold n77_s10_K
  exact ((continuousOn_const.mul (continuousOn_pow 2)).add n77_s10_I1_cont).sub
    (continuousOn_const.mul continuousOn_id)

/-- `K′` is nondecreasing on `[0, ∞)`: `(1 + e^{−b})/(1 + e^{−c}) ≥ e^{−(b − c)/2}`. -/
lemma n77_s10_Kd_mono {b c : ℝ} (hc : 0 ≤ c) (hcb : c ≤ b) : n77_s10_Kd c ≤ n77_s10_Kd b := by
  unfold n77_s10_Kd
  have hcosh := Real.cosh_le_cosh.2 (show |c / 2| ≤ |b / 2| by
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  rw [Real.cosh_eq, Real.cosh_eq] at hcosh
  -- `(1 + e^{−b})e^{b/2} ≥ (1 + e^{−c})e^{c/2}`
  have e1 : (1 + Real.exp (-b)) * Real.exp (b / 2) = Real.exp (b / 2) + Real.exp (-(b / 2)) := by
    rw [add_mul, one_mul, ← Real.exp_add]; ring_nf
  have e2 : (1 + Real.exp (-c)) * Real.exp (c / 2) = Real.exp (c / 2) + Real.exp (-(c / 2)) := by
    rw [add_mul, one_mul, ← Real.exp_add]; ring_nf
  have h : (1 + Real.exp (-c)) * Real.exp (c / 2) ≤ (1 + Real.exp (-b)) * Real.exp (b / 2) := by
    rw [e1, e2]; linarith
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
    (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at hl
  linarith

/-- The key inequality `x/2 ≤ K′(α(x))`: `4e^{2x}E ≤ (E + 1)⁴` with `E = eˣ − 1 + e^{−x}`. -/
lemma n77_s10_key (x : ℝ) : x / 2 ≤ n77_s10_Kd (n77_s10_al x) := by
  set E := Real.exp x - 1 + Real.exp (-x) with hE
  have hE0 : 0 < E := n77_s10_E_pos x
  have hal : Real.exp (n77_s10_al x) = E := Real.exp_log hE0
  have hl1 : Real.log (1 + Real.exp (-n77_s10_al x)) = Real.log (E + 1) - n77_s10_al x := by
    rw [Real.exp_neg, hal, show 1 + E⁻¹ = (E + 1) / E by field_simp,
      Real.log_div (by linarith) hE0.ne']
    rfl
  unfold n77_s10_Kd
  rw [hl1]
  -- `2x + α + 2 ln 2 ≤ 4 ln(E + 1)`
  set Y := Real.exp x with hY
  have hY0 : 0 < Y := Real.exp_pos x
  have hYi : Real.exp (-x) = Y⁻¹ := Real.exp_neg x
  have hE1 : (E + 1) * Y = Y ^ 2 + 1 := by rw [hE, hYi]; field_simp; ring
  have hEY : E * Y = Y ^ 2 - Y + 1 := by rw [hE, hYi]; field_simp
  have hP : 0 ≤ Y ^ 6 * (Y - 2) ^ 2 + Y ^ 4 * ((2 * Y - 1) ^ 2 + 5) + 4 * Y ^ 2 + 1 := by
    positivity
  have hpoly : 4 * Y ^ 2 * E ≤ (E + 1) ^ 4 := by
    have h4 : 0 < Y ^ 4 := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    have e1 : (E + 1) ^ 4 * Y ^ 4 = (Y ^ 2 + 1) ^ 4 := by rw [← hE1]; ring
    have e2 : 4 * Y ^ 2 * E * Y ^ 4 = 4 * Y ^ 5 * (Y ^ 2 - Y + 1) := by rw [← hEY]; ring
    rw [e1, e2]
    nlinarith [hP]
  have hl := Real.log_le_log (by positivity) hpoly
  rw [Real.log_pow, Real.log_mul (by positivity) hE0.ne', Real.log_mul (by norm_num)
    (by positivity), Real.log_pow, hY, Real.log_exp,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl
  have hα : Real.log E = n77_s10_al x := rfl
  push_cast at hl
  linarith

lemma n77_s10_al_pos {y : ℝ} (hy : 0 < y) : 0 < n77_s10_al y := by
  refine Real.log_pos ?_
  have h := Real.one_lt_cosh.2 hy.ne'
  rw [Real.cosh_eq] at h
  linarith

lemma n77_s10_I2_cont : Continuous n77_s10_I2 :=
  continuous_iff_continuousAt.2 fun x ↦ (n77_s10_I2_deriv x).continuousAt

/-- `H(y) = α(y)y/2 − I₂(y) − K(α(y)) ≤ 0` for `y ≥ 0` (`H(0) = 0`, `H′ = α′·(y/2 − K′(α)) ≤ 0`). -/
lemma n77_s10_H_le {y : ℝ} (hy : 0 ≤ y) :
    n77_s10_al y * y / 2 - n77_s10_I2 y - n77_s10_K (n77_s10_al y) ≤ 0 := by
  set H : ℝ → ℝ := fun y ↦ n77_s10_al y * y / 2 - n77_s10_I2 y - n77_s10_K (n77_s10_al y)
    with hH
  have hcont : ContinuousOn H (Ici 0) := by
    refine ContinuousOn.sub (ContinuousOn.sub
      ((n77_s10_al_cont.mul continuous_id).div_const 2).continuousOn ?_) ?_
    · exact n77_s10_I2_cont.continuousOn
    · exact n77_s10_K_cont.comp n77_s10_al_cont.continuousOn fun y _ ↦ n77_s10_al_nonneg y
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt H
      ((Real.exp y - Real.exp (-y)) / (Real.exp y - 1 + Real.exp (-y)) *
        (y / 2 - n77_s10_Kd (n77_s10_al y))) y := by
    intro y hy
    have h1 := n77_s10_hasDerivAt_al y
    have h2 := ((h1.mul (hasDerivAt_id y)).div_const 2).sub (n77_s10_I2_deriv y)
    have h3 := (n77_s10_hasDerivAt_K (n77_s10_al_pos hy)).comp y h1
    have h4 := h2.sub h3
    refine h4.congr_deriv ?_
    simp only [id]
    ring
  have hanti : AntitoneOn H (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · rw [interior_Ici]; exact fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hd y hy).deriv]
      have hy' : (0 : ℝ) < y := hy
      have hnum : 0 ≤ Real.exp y - Real.exp (-y) := by
        have := Real.exp_le_exp.2 (show -y ≤ y by linarith); linarith
      have hq : 0 ≤ (Real.exp y - Real.exp (-y)) / (Real.exp y - 1 + Real.exp (-y)) :=
        div_nonneg hnum (n77_s10_E_pos y).le
      exact mul_nonpos_of_nonneg_of_nonpos hq (by linarith [n77_s10_key y])
  have h0 : H 0 = 0 := by
    simp only [hH, n77_s10_al_zero, n77_s10_I2_zero, n77_s10_K, n77_s10_I1_zero]; ring
  have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  rw [h0] at this
  exact this

/-- **The envelope inequality**: `ax/2 − I₂(x) ≤ K(a) = a²/2 + I₁(a) − a²/8 − (ln 2/2)a` for
all `a, x ≥ 0`. -/
theorem n77_s10_main {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x / 2 - n77_s10_I2 x ≤ n77_s10_K a := by
  rcases le_or_gt (n77_s10_al x) a with hle | hlt
  · -- `b ↦ bx/2 − K(b)` decreases on `[α(x), a]`
    set F : ℝ → ℝ := fun b ↦ b * x / 2 - n77_s10_K b with hF
    have hal0 := n77_s10_al_nonneg x
    have hanti : AntitoneOn F (Icc (n77_s10_al x) a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact (by fun_prop : Continuous fun b : ℝ ↦ b * x / 2).continuousOn.sub
          (n77_s10_K_cont.mono fun b hb ↦ mem_Ici.2 (hal0.trans hb.1))
      · rw [interior_Icc]
        intro b hb
        exact (((hasDerivAt_id b).mul_const x).div_const 2 |>.sub
          (n77_s10_hasDerivAt_K (lt_of_le_of_lt hal0 hb.1))).differentiableAt
          |>.differentiableWithinAt
      · rw [interior_Icc]
        intro b hb
        have hd : HasDerivAt F (x / 2 - n77_s10_Kd b) b := by
          have := ((hasDerivAt_id b).mul_const x).div_const 2 |>.sub
            (n77_s10_hasDerivAt_K (lt_of_le_of_lt hal0 hb.1))
          refine this.congr_deriv ?_
          ring
        rw [hd.deriv]
        have := n77_s10_Kd_mono hal0 hb.1.le
        have := n77_s10_key x
        linarith
    have h := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    simp only [hF] at h
    have := n77_s10_H_le hx
    linarith
  · -- `α(x′) = a` for some `x′ ∈ [0, x]`, and `u ↦ au/2 − I₂(u)` decreases on `[x′, x]`
    obtain ⟨x', ⟨hx'0, hx'x⟩, hx'⟩ := intermediate_value_Icc hx n77_s10_al_cont.continuousOn
      (show a ∈ Icc (n77_s10_al 0) (n77_s10_al x) by
        rw [n77_s10_al_zero]; exact ⟨ha, hlt.le⟩)
    set φ : ℝ → ℝ := fun u ↦ a * u / 2 - n77_s10_I2 u with hφ
    have hd : ∀ u, HasDerivAt φ (a / 2 - n77_s10_al u / 2) u := fun u ↦ by
      have := (((hasDerivAt_id u).const_mul a).div_const 2).sub (n77_s10_I2_deriv u)
      refine this.congr_deriv ?_
      simp
    have hanti : AntitoneOn φ (Icc x' x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
      · exact continuous_iff_continuousAt.2 (fun u ↦ (hd u).continuousAt) |>.continuousOn
      · exact fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro u hu
        rw [(hd u).deriv]
        have := n77_s10_al_mono hx'0 hu.1.le
        linarith
    have h := hanti ⟨le_rfl, hx'x⟩ ⟨hx'x, le_rfl⟩ hx'x
    simp only [hφ] at h
    have := n77_s10_H_le hx'0
    rw [hx'] at this
    linarith

/-- The tail: `ax/2 − I₂(x) ≤ (a(a + 2)/2 − I₂(a + 2)) − (x − a − 2)/2` for `x ≥ a + 2`. -/
theorem n77_s10_tail {a x : ℝ} (ha : 0 ≤ a) (hx : a + 2 ≤ x) :
    a * x / 2 - n77_s10_I2 x ≤ a * (a + 2) / 2 - n77_s10_I2 (a + 2) - (x - (a + 2)) / 2 := by
  set ψ : ℝ → ℝ := fun u ↦ a * u / 2 - n77_s10_I2 u + (u - (a + 2)) / 2 with hψ
  have hd : ∀ u, HasDerivAt ψ (a / 2 - n77_s10_al u / 2 + 1 / 2) u := fun u ↦ by
    have := ((((hasDerivAt_id u).const_mul a).div_const 2).sub (n77_s10_I2_deriv u)).add
      (((hasDerivAt_id u).sub_const (a + 2)).div_const 2)
    refine this.congr_deriv ?_
    simp
  have hanti : AntitoneOn ψ (Ici (a + 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · exact continuous_iff_continuousAt.2 (fun u ↦ (hd u).continuousAt) |>.continuousOn
    · exact fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro u hu
      rw [(hd u).deriv]
      have hu' : a + 2 < u := hu
      have := n77_s10_al_ge (show 1 ≤ u by linarith)
      have := Real.log_two_lt_d9
      linarith
  have h := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  simp only [hψ] at h
  linarith

lemma n77_s10_bdd {a : ℝ} (ha : 0 ≤ a) :
    BddAbove (range fun x : Ici (0 : ℝ) ↦ a * (x : ℝ) / 2 - n77_s10_I2 x) :=
  ⟨n77_s10_K a, by rintro _ ⟨x, rfl⟩; exact n77_s10_main ha x.2⟩

lemma n77_s10_le_g {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x / 2 - n77_s10_I2 x ≤ n77_s10_g a :=
  le_ciSup (f := fun x : Ici (0 : ℝ) ↦ a * (x : ℝ) / 2 - n77_s10_I2 x) (n77_s10_bdd ha) ⟨x, hx⟩

lemma n77_s10_g_le {a : ℝ} (ha : 0 ≤ a) : n77_s10_g a ≤ n77_s10_K a := by
  have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, le_rfl⟩⟩
  exact ciSup_le fun x ↦ n77_s10_main ha x.2

lemma n77_s10_g_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ n77_s10_g a := by
  have := n77_s10_le_g ha (le_refl 0)
  simpa [n77_s10_I2_zero] using this

/-- `h(a) = g(a) − a²/2 − I₁(a) ≤ −a²/8 − (ln 2/2)a`. -/
lemma n77_s10_h_le {a : ℝ} (ha : 0 ≤ a) :
    n77_s10_g a - a ^ 2 / 2 - n77_s10_I1 a ≤ -(a ^ 2 / 8) - Real.log 2 / 2 * a := by
  have := n77_s10_g_le ha
  unfold n77_s10_K at this
  linarith

end MockTheta.N77
